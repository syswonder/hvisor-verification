#!/usr/bin/env python3
"""Run dispatch contract controls and mutations in a disposable production-source copy.

Put the project's cargo-verus release on PATH and run this file with python3.
"""

from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
GIC = "interrupt"
CPU = "cpu"
VGIC = "device/irqchip/gicv3/vgic.rs"
IRQ = "device/irqchip/gicv3/mod.rs"
ITS = "device/irqchip/gicv3/gits.rs"
HVC = "arch/aarch64/trap_model.rs"

EXIT = "arch/aarch64/exit_dispatch.rs"

# Each replacement is type-correct. Check the failed obligation as well as the exit code.
CASES = [
    ("EL2 abort to EL1 sync", CPU, EXIT, "3 => frame.el2_abort()", "3 => frame.handle_sync()",
     "self.reason() == ExceptionType::EXIT_REASON_EL1_ABORT"),
    ("EL2 fatal handlers crossed", CPU, EXIT, "3 => frame.el2_abort()", "3 => frame.el2_irq()",
     "self.reason() == ExceptionType::EXIT_REASON_EL2_IRQ"),
    ("unknown reason to IRQ", CPU, EXIT, "_ => frame.unknown(reason)", "_ => frame.handle_irq()",
     "self.reason() == ExceptionType::EXIT_REASON_EL1_IRQ"),
    ("EL1 IRQ omitted", CPU, EXIT, "1 => frame.handle_irq()", "1 => frame",
     "self.handler_returned(), self.reason() == entry@"),
    ("EL1 sync omitted", CPU, EXIT, "2 => frame.handle_sync()", "2 => frame",
     "self.handler_returned(), self.reason() == entry@"),
    ("ICFGR width", GIC, VGIC,
     "restrict_bitmask_access(mmio, (reg & 0xff) / 4, 2, false",
     "restrict_bitmask_access(mmio, (reg & 0xff) / 4, if reg == GICD_ICFGR { 1 } else { 2 }, false",
     "gicd_masked_dispatch(*old(mmio), *final(mmio))"),
    ("TYPER high half", GIC, VGIC,
     "vgicv3_redist_typer_verified(mmio, gicr_base, cpu, reg);",
     "vgicv3_redist_typer_verified(mmio, gicr_base, cpu, GICR_TYPER);",
     "old(mmio).address == GICR_TYPER"),
    ("IRQ backend omitted", GIC, IRQ,
     "    crate::device::irqchip::gic_handle_irq()",
     "    Ghost(IrqBatch { acks: Seq::empty(), writes: Seq::empty(), injects: Seq::empty(), dispatches: Seq::empty() })",
     "batch@.complete()"),
    ("HVC argument order", CPU, HVC,
     "hypercall(&mut hc, code, arg0, arg1);",
     "hypercall(&mut hc, code, if code == 1 { arg1 } else { arg0 }, if code == 1 { arg0 } else { arg1 });",
     "crate::hypercall_state::hypercall_postcondition("),
    ("HVC writeback omitted", CPU, HVC,
     "    hvc_write_result(regs, result);", "", "final(regs).usr@ == old(regs).usr@.update(0"),
    ("ITS wrong word", GIC, ITS,
     "write_command_word(address + 8*i, words[i])", "write_command_word(address + 8*i, words[0])",
     "writes[j] == ((address + 8*j) as usize, words[j])"),
    ("ITS wrong CWRITER", GIC, ITS,
     "publish_writer(self.writer);", "publish_writer(self.readr);", "ensures ({"),
    ("ITS missing LPI", GIC, ITS,
     "let Ghost(lpi) = enable_one_lpi((event - 8192) as _);\n            proof {\n                lpi_calls = lpi_calls.push(lpi as u64);\n            }",
     "", "code == ITS_CMD_MAPI ==> r.1@.len() == 1"),
    ("ITS caller without queue preconditions", GIC, ITS,
     "    fn analyze_cmd(&self, value:",
     "    fn submit_with_only_zone_bound(&mut self, zone: usize, writer: usize)\n"
     "        requires zone < MAX_ZONE_NUM,\n"
     "    { if writer != self.creadr_list[zone] { self.insert_cmd(zone, writer); } }\n\n"
     "    fn analyze_cmd(&self, value:",
     "old(self).ready(zone_id, writer)"),
]


def verify(entry, label, expected=None):
    (entry / "src/main.rs").touch()
    proc = subprocess.run(["cargo", "verus", "verify", "--locked"], cwd=entry,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    summaries = re.findall(r"verification results:: (\d+ verified, \d+ errors)", proc.stdout)
    diagnostics = re.findall(r"^error: (?:postcondition not satisfied|precondition not satisfied|invariant not satisfied)[^\n]*\n(?:[^\n]+\n)+", proc.stdout, re.M)
    ok = proc.returncode == 0 if expected is None else (
        proc.returncode != 0 and any(expected in diagnostic for diagnostic in diagnostics))
    if not ok or not summaries:
        raise RuntimeError(f"{label}\n{proc.stdout}")
    print(f"{label}: {summaries[-1]}", flush=True)


def main():
    with tempfile.TemporaryDirectory(prefix="hvisor-dispatch-") as tmp:
        tree = Path(tmp)
        for name in (GIC, CPU):
            entry = tree / name
            shutil.copytree(ROOT / name, entry, ignore=shutil.ignore_patterns("target"))
            verify(entry, f"{name} control")
        for label, name, path, old, new, expected in CASES:
            entry = tree / name
            source = entry / "hvisor-src" / path
            good = source.read_text()
            if good.count(old) != 1:
                raise ValueError(f"{label}: mutation no longer matches {path} uniquely")
            source.write_text(good.replace(old, new))
            verify(entry, label, expected)
            source.write_text(good)


if __name__ == "__main__":
    main()
