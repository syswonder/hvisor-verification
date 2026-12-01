# 中断虚拟化

本模块验证 hvisor 在 AArch64 QEMU virt 上的 GICv3 中断处理。证明覆盖中断分派与注入、虚拟分发器和重分发器的 MMIO 访问，以及 ITS 命令队列处理。

| 目录 | 内容 |
| --- | --- |
| `hvisor-src/device/irqchip/gicv3/` | GICv3 实现及其 Verus 规范和证明 |
| `hvisor-src/verus/` | CPU、zone 上下文和硬件寄存器的规格 |
| `src/` | 验证入口、MMIO 读写的证明用例，以及系统寄存器、内存和 zone 等外部接口的受信契约 |
| `platform/` | 分派检查使用的板级配置 `.config` 和 `Kconfig` |

CPU 模块负责将 AArch64 的 EL1 IRQ 交给 `irqchip_handle_irq1`，该函数进入本模块的 GICv3 中断处理。仓库的分派一致性检查会同时核对 CPU 异常入口、本模块的 `hvisor-src/device/irqchip/mod.rs` 和板级配置。

在仓库根目录运行 `make verify-interrupt` 可验证中断模块，`make check` 可另行核对与 CPU 的分派关系。按根目录 README 配好 Verus 后，也可以在本目录直接验证中断模块。

```sh
cargo verus verify --locked
```
