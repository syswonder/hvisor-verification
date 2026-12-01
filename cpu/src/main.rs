#![allow(unused_attributes)]
#![feature(custom_test_frameworks)]
#![no_std]

#[macro_use]
extern crate alloc;

macro_rules! trace { ($($t:tt)*) => {{}} }
macro_rules! debug { ($($t:tt)*) => {{}} }
macro_rules! info { ($($t:tt)*) => {{}} }
macro_rules! warn { ($($t:tt)*) => {{}} }
macro_rules! error { ($($t:tt)*) => {{}} }

pub mod consts {
    use vstd::prelude::*;

    verus! {
        pub const MAX_CPU_NUM: usize = 4;
    }

    pub const PER_CPU_SIZE: usize = 512 * 1024;
    pub const PER_CPU_ARRAY_PTR: *mut usize = 0 as *mut usize;
    pub const INVALID_ADDRESS: usize = usize::MAX;
}

pub mod memory {
    pub mod addr {
        pub type VirtAddr = usize;
    }

    #[derive(Debug)]
    pub struct MemorySet;

    impl MemorySet {
        pub unsafe fn activate(&self) {}
    }
}

pub mod config {
    pub struct HvZoneConfig;
    pub use crate::config_cpu_model::HvConfigMemoryRegion;

    pub fn memory_regions_impl(_config: &HvZoneConfig) -> &[HvConfigMemoryRegion] { unimplemented!() }
    pub fn config_cpu_bitmap_impl(_config: &HvZoneConfig) -> u64 { unimplemented!() }
    pub fn config_cpus_impl(_config: &HvZoneConfig) -> alloc::vec::Vec<u64> { unimplemented!() }
    pub fn config_entry_impl(_config: &HvZoneConfig) -> usize { unimplemented!() }
    pub fn config_dtb_impl(_config: &HvZoneConfig) -> u64 { unimplemented!() }
    pub fn config_is_aarch32_impl(_config: &HvZoneConfig) -> bool { unimplemented!() }
}

pub mod error {
    #[derive(Debug)]
    pub struct HvError;
    impl HvError { pub fn code(&self) -> isize { unimplemented!() } }
    pub type HvResult<T = ()> = core::result::Result<T, HvError>;
}

pub mod zone {
    use alloc::sync::Arc;
    use crate::config::HvZoneConfig;
    use crate::error::{HvError, HvResult};
    use crate::memory::MemorySet;

    #[derive(Debug)]
    pub struct Zone {
        gpm: MemorySet,
    }

    impl Zone {
        pub fn read(&self) -> &Self { self }
        pub fn gpm(&self) -> &MemorySet { &self.gpm }
    }

    pub fn zone_prepare_impl(_config: &HvZoneConfig) -> HvResult<Zone> { unimplemented!() }
    pub fn cpu_zone_is_none_impl(_cpu: usize) -> bool { unimplemented!() }
    pub fn zone_error_ebusy_impl() -> HvError { unimplemented!() }
    pub fn zone_assign_cpu_impl(_zone: &Zone, _guest_cpu: usize, _cpu_id: usize) {}
    pub fn zone_set_cpu_num_impl(_zone: &Zone, _cpu_num: usize) {}
    pub fn zone_complete_impl(_zone: &mut Zone, _config: &HvZoneConfig) -> HvResult { unimplemented!() }
    pub fn cpu_data_write_impl(_zone: &Arc<Zone>, _cpuid: usize, _boot_cpu: bool, _entry_point: usize, _dtb_ipa: usize, _is_aarch32: bool) {}
}

pub mod arch {
    pub mod aarch64 {
        pub mod trap {
            use crate::cpu_model::GeneralRegisters;

            pub fn irqchip_handle_irq1() { unimplemented!() }
            pub fn arch_handle_trap_el1(_: &mut GeneralRegisters) { unimplemented!() }
            pub fn arch_handle_trap_el2(_: &mut GeneralRegisters) -> ! { unimplemented!() }
            pub fn irqchip_handle_irq2() -> ! { unimplemented!() }
            pub fn arch_dump_exit(_: u64) -> ! { unimplemented!() }
            pub unsafe fn vmreturn(_: usize) -> ! { unimplemented!() }

            pub fn hvc_context_impl(_: u64, _: u64, _: u64) -> crate::hypercall::HyperCall<'static> { unimplemented!() }
            pub fn psci_target_cpu_impl(_mpidr: u64) -> u64 { 0 }
            pub fn psci_target_stopped_impl(_cpu: usize) -> bool { true }
            pub fn psci_cpu_on_write_impl(_cpu: usize, _entry: usize) {}
            pub fn psci_affinity_info_impl(_mpidr: u64) -> bool { true }
            pub fn psci_system_off_context_impl() -> (usize, crate::cpu_data::CpuSet) {
                (0, crate::cpu_data::CpuSet { max_cpu_id: 4, bitmap: 0 })
            }
            pub fn psci_system_off_clear_cpu_impl(_cpu_id: usize) {}
            pub fn psci_system_off_current_clear_impl() {}
            pub fn psci_system_off_zone_id_impl() -> usize { 0 }
            pub fn psci_system_off_remove_zone_impl(_zone_id: usize) {}
            pub fn psci_system_off_finish_impl() -> ! { loop {} }
        }

        pub use crate::arch::cpu as cpu;
        pub use crate::cpu_model;
        pub use crate::cpu_state;
        pub use crate::psci_state;
        pub use crate::trap_model;
    }

    pub mod cpu {
        pub use crate::cpu_model::ArchCpu;

        pub fn store_cpu_pointer_to_reg(_pointer: usize) {}
        pub fn this_cpu_id() -> usize { 0 }
        pub fn activate_gpm_impl() {}
        pub fn cpu_on_entry_impl() -> usize { 0 }
        pub fn dtb_ipa_impl() -> usize { 0 }
        pub fn elr_write_impl(_entry: usize) {}
        pub fn spsr_reset_impl() {}
        pub fn guest_regs_clear_impl(_cpu: &ArchCpu) {}
        pub fn guest_x0_set_impl(_cpu: &ArchCpu, _dtb: usize) {}
        pub fn write_sysreg_dispatch(_reg_id: usize, _value: u64) {}
        pub fn vtcr_parange_impl() -> u64 { 2 }
        pub fn vtcr_parange_bits_impl() -> usize { 40 }
        pub fn vtcr_s2_pt_level3_impl() -> bool { false }
        pub fn vtcr_write_impl(_value: u64) {}
        pub fn hcr_write_impl() {}
        pub fn aarch32_override_impl() {}
        pub fn vcpu_state_store_impl(_state: u8) {}
        pub fn parking_setup_impl() {}
        pub fn parking_activate_impl() {}
        pub fn guest_reg_ptr_impl(_cpu: &ArchCpu) -> usize { 1 }
        pub fn vmreturn_impl(_regs_ptr: usize) -> ! { loop {} }
    }
}

use core::sync::atomic::AtomicU32;
pub static ENTERED_CPUS: AtomicU32 = AtomicU32::new(0);

#[path = "../hvisor-src/cpu_data.rs"]
pub mod cpu_data;

#[path = "../hvisor-src/arch/aarch64/exit_dispatch.rs"]
mod exit_dispatch;

#[path = "../hvisor-src/arch/aarch64/trap_model.rs"]
pub mod trap_model;

#[path = "../hvisor-src/hypercall/code.rs"]
pub mod hypercall_code;

pub mod hypercall {
    pub use crate::hypercall_code as code;
    pub use crate::hypercall_code::HyperCallCode;

    pub struct HyperCall<'a> {
        _marker: core::marker::PhantomData<&'a ()>,
    }
    pub type HyperCallResult = Result<usize, crate::error::HvError>;

    pub fn trace_hypercall(_: u64, _: u64, _: u64) {}
    pub fn hv_virtio_init_impl(_hc: &mut HyperCall, _arg0: u64) -> HyperCallResult { unimplemented!() }
    pub fn hv_virtio_inject_irq_impl(_hc: &mut HyperCall) -> HyperCallResult { unimplemented!() }
    pub fn hv_virtio_get_irq_impl(_hc: &mut HyperCall, _arg0: u64) -> HyperCallResult { unimplemented!() }
    pub fn hv_zone_start_impl(_hc: &mut HyperCall, _arg0: u64, _arg1: u64) -> HyperCallResult { unimplemented!() }
    pub fn hv_zone_shutdown_impl(_hc: &mut HyperCall, _arg0: u64) -> HyperCallResult { unimplemented!() }
    pub fn hv_zone_list_impl(_hc: &mut HyperCall, _arg0: u64, _arg1: u64) -> HyperCallResult { unimplemented!() }
    pub fn hv_virtio_deassert_irq_impl(_hc: &mut HyperCall, _arg0: u64, _arg1: u64) -> HyperCallResult { unimplemented!() }
    pub fn hv_ivc_info_impl(_hc: &mut HyperCall, _arg0: u64) -> HyperCallResult { unimplemented!() }
    pub fn hv_zone_config_check_impl(_hc: &mut HyperCall, _arg0: u64) -> HyperCallResult { unimplemented!() }
    pub fn hv_virtio_pci_impl(_hc: &mut HyperCall, _arg0: u64, _arg1: u64) -> HyperCallResult { unimplemented!() }
    pub fn hv_zone_set_boot_mode_impl(_hc: &mut HyperCall, _arg0: u64, _arg1: u64) -> HyperCallResult { unimplemented!() }
    pub fn hv_get_ecam_base_impl(_hc: &mut HyperCall, _arg0: u64) -> HyperCallResult { unimplemented!() }
}

#[path = "../hvisor-src/hypercall_state.rs"]
pub mod hypercall_state;

#[path = "../hvisor-src/arch/aarch64/cpu_model.rs"]
pub mod cpu_model;

#[path = "../hvisor-src/arch/aarch64/cpu_state.rs"]
pub mod cpu_state;

#[path = "../hvisor-src/arch/aarch64/psci_state.rs"]
pub mod psci_state;

#[path = "../hvisor-src/zone_cpu_model.rs"]
pub mod zone_cpu_model;

#[path = "../hvisor-src/zone_cpu_state.rs"]
pub mod zone_cpu_state;

#[path = "../hvisor-src/config_cpu_model.rs"]
pub mod config_cpu_model;

#[cfg(feature = "negative")]
mod negative;

use vstd::prelude::*;

verus! {

proof fn lemma_cpuset_platform_boundary_is_not_bitmap_boundary()
    ensures
        crate::consts::MAX_CPU_NUM < 64,
        cpu_data::cpu_in_set(cpu_data::CpuSet { max_cpu_id: crate::consts::MAX_CPU_NUM, bitmap: 1u64 << crate::consts::MAX_CPU_NUM }, crate::consts::MAX_CPU_NUM),
        !(crate::consts::MAX_CPU_NUM < crate::consts::MAX_CPU_NUM),
{
    assert(cpu_data::cpu_in_set(cpu_data::CpuSet { max_cpu_id: crate::consts::MAX_CPU_NUM, bitmap: 1u64 << crate::consts::MAX_CPU_NUM }, crate::consts::MAX_CPU_NUM)) by(bit_vector);
}

proof fn lemma_cpuset_first_cpu_contract(set: cpu_data::CpuSet)
    requires
        set.max_cpu_id < 64,
    ensures
        forall|first: usize|
            (cpu_data::cpu_in_set(set, first) && forall|id: usize| id < first ==> !cpu_data::cpu_in_set(set, id)) ==>
                first <= set.max_cpu_id,
{
}

}

fn main() {}
