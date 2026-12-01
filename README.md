# hvisor-verification

hvisor 的内存、CPU 和中断虚拟化验证。三个顶层目录都是独立的 Rust crate，各自包含被验证的代码、验证入口、Cargo 锁文件和 Rust 工具链配置。

| 模块 | 验证范围 | 单独运行 |
| --- | --- | --- |
| [memory/](memory/README.md) | 页帧分配、页表、内存区域、zone 生命周期和隔离模型 | `make verify-memory` |
| [cpu/](cpu/README.md) | AArch64 vCPU 状态、异常分派、PSCI、hypercall 和 zone 的 CPU 配置 | `make verify-cpu` |
| [interrupt/](interrupt/README.md) | GICv3 中断处理、虚拟分发器与重分发器的 MMIO、ITS 命令队列 | `make verify-interrupt` |

## 运行验证

在 x86-64 Linux 上准备 Make、Python 3、Rustup 和供 Rust 链接宿主机测试程序的 `cc`。Verus 发行版使用 `0.2026.06.07.cd03505`，版本记录在 [VERUS_VERSION](VERUS_VERSION)。将同时包含 `verus`、`cargo-verus`、`verus-root` 和 `z3` 的发行目录放在 `PATH` 首位。

```sh
rustup toolchain install 1.95.0
export PATH="/path/to/verus-x86-linux:$PATH"
make verify
```

`make verify` 执行以下检查。首次运行时 Cargo 获取锁定的依赖，缓存齐全后可用 `CARGO_NET_OFFLINE=true make verify` 离线复验。模块验证日志位于 `target/acceptance/`。

| 检查 | 验收结果 |
| --- | --- |
| 内存 | Verus 1147 项通过，0 个错误。`cargo test --locked` 检查页帧分配与回收、页表映射、内存区域及 zone 生命周期 |
| CPU | Verus 165 项通过，0 个错误。另一个负例入口报告 166 项通过，并在预期位置拒绝对 8 字节 MMIO 读结果做符号扩展 |
| 中断 | Verus 182 项通过，0 个错误 |
| 分派一致性（`make check`） | 检查 AArch64 的 CPU 异常入口、GICv3 分派目标与板级配置相符 |
| 分派变异（`make verify-mutations`） | 验证两个原始对照，再逐一确认 14 个错误修改触发预期的契约诊断 |

## 验证边界

**CPU 和中断。** 证明适用于 AArch64 QEMU virt 的 GICv3 配置。两个模块各自的 `hvisor-src/` 存放被验证的实现，`src/` 存放 Verus 入口、验证用例和外部接口模型。EL1 IRQ 从 CPU 异常入口转交给 GICv3，这条跨模块调用路径由根目录的 `make check` 核对。汇编、系统寄存器及硬件 MMIO 由受信接口描述。

**内存。** 本模块在一定的底层假设下，验证内存分配和地址映射等操作。

## 许可证

本仓库及三个模块统一采用 [Mulan PSL v2](LICENSE) 分发。
