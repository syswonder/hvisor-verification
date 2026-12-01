# CPU 虚拟化验证

本模块验证 hvisor v0.6 的 AArch64 vCPU 状态转换、异常分派、PSCI、hypercall 和 zone 的 CPU 配置。可以从仓库根目录运行 `make verify-cpu`，同时检查正例和预期失败的 MMIO 负例。

[src/main.rs](src/main.rs) 是 Verus 入口，直接加载 [hvisor-src/](hvisor-src/) 下的 11 个 hvisor 源文件，并为寄存器访问、异常返回、内存和中断控制器提供建模接口。CPU 证明依赖这些接口的契约。另保留生产异常入口 [trap.rs](hvisor-src/arch/aarch64/trap.rs)，供跨模块检查核对 EL1 IRQ 的调用路径。

在本目录运行 `cargo verus verify --locked` 可单独重验 CPU 正例。启用 `negative` 特性后，Verus 应拒绝 [src/negative.rs](src/negative.rs) 中对 8 字节 MMIO 读取结果进行符号扩展的调用。
