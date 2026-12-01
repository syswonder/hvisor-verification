#!/usr/bin/env python3
"""FP-05-G3：AArch64 GIC 分发的结构性/配置一致性检查。"""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent


def require(text: str, needle: str, label: str) -> None:
    if needle not in text:
        raise ValueError(f"缺少 {label}: {needle}")


def check_exit_boundaries(source: str) -> None:
    returned = "Self { returned: Ghost(true), ..self }"
    bodies = {
        "handle_irq": f"trap::irqchip_handle_irq1(); {returned}",
        "handle_sync": f"trap::arch_handle_trap_el1(self.regs); {returned}",
        "el2_abort": "trap::arch_handle_trap_el2(self.regs)",
        "el2_irq": "trap::irqchip_handle_irq2()",
        "unknown": "trap::arch_dump_exit(reason)",
        "resume": "unsafe { trap::vmreturn(self.regs as *const _ as usize) }",
    }
    for name, body in bodies.items():
        match = re.search(rf"fn {name}\([^{{]*\{{(.*?)\n        \}}", source, re.S)
        if not match or match.group(1).split() != body.split():
            raise ValueError(f"CPU-03-G1 受信边界 {name} 的调用或帧传递已变更")


def main() -> int:
    dispatch = (ROOT / "interrupt/hvisor-src/device/irqchip/mod.rs").read_text()
    kconfig = (ROOT / "interrupt/platform/Kconfig").read_text()
    config_path = ROOT / "interrupt/platform/.config"
    if not config_path.exists():
        print(f"缺少板级配置 {config_path}", file=sys.stderr)
        return 1
    config = config_path.read_text()

    try:
        require(dispatch, "#[cfg(irq_gicv2)]", "GICv2 编译期分支")
        require(dispatch, "#[cfg(irq_gicv3)]", "GICv3 编译期分支")
        require(dispatch, '#[cfg(all(target_arch = "aarch64", irq_gicv3))]\npub use gicv3::gicv3_handle_irq_el1 as gic_handle_irq;', "GICv3 分发入口")
        trap = (ROOT / "cpu/hvisor-src/arch/aarch64/trap.rs").read_text()
        require(trap, "#[cfg(irq_gicv3)]\npub(super) use crate::device::irqchip::gicv3::irqchip_handle_irq1;", "EL1 IRQ 验证入口")
        require(trap, "super::exit_dispatch::arch_handle_exit_verified(regs)\n}", "生产 trap 分发入口")
        exits = (ROOT / "cpu/hvisor-src/arch/aarch64/exit_dispatch.rs").read_text()
        check_exit_boundaries(exits)
        require(kconfig, 'default IRQ_GICV3', "GICv3 默认选择")
        require(kconfig, "optional", "Kconfig choice optional 风险登记")
        require(config, "CONFIG_IRQ_GICV3=y", "当前 GICv3 配置")
        require(config, "# CONFIG_IRQ_GICV2 is not set", "GICv2 禁用配置")
    except ValueError as error:
        print(f"FP-05-G3 检查未通过：{error}", file=sys.stderr)
        return 1

    if "CONFIG_IRQ_GICV2=y" in config:
        print("FP-05-G3 检查未通过：GICv2/GICv3 不能同时启用", file=sys.stderr)
        return 1

    print("FP-05-G3 检查通过：当前仅启用 GICv3，gic_handle_irq 分发到 gicv3_handle_irq_el1")
    print("风险登记：Kconfig choice 为 optional；未来若两项均未选，gic_handle_irq 会静默吞中断")
    return 0


if __name__ == "__main__":
    sys.exit(main())
