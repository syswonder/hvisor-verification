"""Run the pinned Verus release on the hvisor verification modules."""

import argparse
import re
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LOGS = ROOT / "target" / "acceptance"
SUMMARY = re.compile(r"verification results:: (\d+) verified, (\d+) errors?")
NEGATIVE_DIAGNOSTIC = re.compile(
    r"error: precondition not satisfied[^\n]*\n\s*--> src/negative\.rs:[^\n]+\n"
    r"(?:(?!\n\n).)*?mmio_read_result\(value, 8, true\)", re.S
)


def run_check(entry, label, command, expected=None, *, negative=False):
    run = subprocess.run(command, cwd=entry, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True)
    log = LOGS / f"{label}.log"
    log.write_text(run.stdout)
    ok = run.returncode != 0 if negative else run.returncode == 0
    if expected is not None:
        counts = SUMMARY.findall(run.stdout)
        ok = (ok and counts and counts[-1] == (str(expected), str(int(negative)))
              and all(errors == "0" for _, errors in counts[:-1]))
    if negative:
        ok = ok and NEGATIVE_DIAGNOSTIC.search(run.stdout)
    if not ok:
        raise SystemExit(f"{label} failed. See {log}\n{run.stdout[-3500:]}")
    result = "passed" if expected is None else SUMMARY.findall(run.stdout)[-1][0] + " verified"
    if negative:
        result += ", expected MMIO precondition failure detected"
    print(f"{label}: {result} ({log.relative_to(ROOT)})", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", nargs="?", choices=("memory", "cpu", "interrupt"),
                        help="verify one module (default: all three)")
    module = parser.parse_args().module
    version = (ROOT / "VERUS_VERSION").read_text().strip()
    if not shutil.which("verus"):
        raise SystemExit(f"Add the Verus {version} release directory to PATH.")
    output = subprocess.check_output(["verus", "--version"], text=True)
    if not re.search(rf"^\s*Version: {re.escape(version)}\s*$", output, re.M):
        raise SystemExit(f"Expected Verus {version}. Found:\n{output}")

    LOGS.mkdir(parents=True, exist_ok=True)
    if module in (None, "memory"):
        entry = ROOT / "memory"
        run_check(entry, "memory", ["verus", "--triggers-mode", "silent", "src/lib.rs"], 1147)
        run_check(entry, "memory-tests", ["cargo", "test", "--locked"])

    for name, crate, count, negative in (
        ("cpu", "cpu", 165, False), ("cpu-control", "cpu", 166, True),
        ("gic", "interrupt", 182, False),
    ):
        if module in (None, crate):
            entry = ROOT / crate
            # Cargo may reuse the previous build without invoking the verifier.
            (entry / "src/main.rs").touch()
            args = ["cargo", "verus", "verify", "--locked"]
            if negative:
                args.extend(["--features", "negative"])
            run_check(entry, name, args, count, negative=negative)


if __name__ == "__main__":
    main()
