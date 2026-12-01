// Copyright (c) 2025 Syswonder
// hvisor is licensed under Mulan PSL v2.
// You can use this software according to the terms and conditions of the Mulan PSL v2.
// You may obtain a copy of Mulan PSL v2 at:
//     http://license.coscl.org.cn/MulanPSL2
// THIS SOFTWARE IS PROVIDED ON AN "AS IS" BASIS, WITHOUT WARRANTIES OF ANY KIND, EITHER
// EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO NON-INFRINGEMENT, MERCHANTABILITY OR
// FIT FOR A PARTICULAR PURPOSE.
// See the Mulan PSL v2 for more details.
//
// Syswonder Website:
//      https://www.syswonder.org
//
// Authors:
//
use aarch64_cpu::{asm::wfi, registers::*};
use bit_field::BitField;
use core::arch::global_asm;

use super::cpu::GeneralRegisters;
use crate::arch::sysreg::smc_call;
use crate::zone::zone_error;
use crate::{
    arch::{
        cpu::mpidr_to_cpuid,
        sysreg::{read_sysreg, write_sysreg},
    },
    cpu_data::{get_cpu_data, this_cpu_data, this_zone, VcpuState},
    device::irqchip::gic_handle_irq,
    event::{send_event, IPI_EVENT_SHUTDOWN, IPI_EVENT_WAKEUP},
    hypercall::{HyperCall, SGI_IPI_ID},
    memory::{mmio_handle_access, MMIOAccess},
    zone::{is_this_root_zone, remove_zone},
};

global_asm!(
    include_str!("./trap.S"),
    sym arch_handle_exit
);

pub use super::trap_model::{
    ARM_SMCCC_VERSION_1_1, ExceptionType, PSCI_TOS_NOT_PRESENT_MP, PSCI_VERSION_1_1,
    PsciFnId, SMC_TYPE_MASK, SMCccFnId, SmcType,
};

#[allow(unused)]
const ARM_SMCCC_NOT_SUPPORTED: i64 = -1;

extern "C" {
    fn _hyp_trap_vector();
}

pub fn install_trap_vector() {

    VBAR_EL2.set(_hyp_trap_vector as _);
}

#[allow(unused)]
pub enum TrapReturn {
    TrapHandled = 1,
    TrapUnhandled = 0,
    TrapForbidden = -1,
}

pub fn arch_handle_exit(regs: &mut GeneralRegisters) -> ! {
    let mpidr = MPIDR_EL1.get();
    let _cpu_id = mpidr_to_cpuid(mpidr);
    trace!("cpu exit, exit_reson:{:#x?}", regs.exit_reason);
    super::exit_dispatch::arch_handle_exit_verified(regs)
}

#[cfg(irq_gicv3)]
pub(super) use crate::device::irqchip::gicv3::irqchip_handle_irq1;

#[cfg(not(irq_gicv3))]
pub(super) fn irqchip_handle_irq1() {
    trace!("irq from el1");
    gic_handle_irq();
}

pub(super) fn irqchip_handle_irq2() -> ! {
    error!("irq not handle from el2");
    loop {}
}

pub(super) fn arch_handle_trap_el1(regs: &mut GeneralRegisters) {
    let mut _ret = TrapReturn::TrapUnhandled;

    trace!(
        "arch_handle_trap ec={:#x?} elr={:#x?}",
        ESR_EL2.read(ESR_EL2::EC),
        ESR_EL2.read(ESR_EL2::ISS)
    );

    match super::trap_model::el1_dispatch_target_exec(ESR_EL2.read(ESR_EL2::EC)) {
        1 => { handle_hvc(regs); },
        2 => handle_smc(regs),
        3 => handle_sysreg(regs),
        4 => handle_dabt(regs),
        5 => handle_iabt(regs),
        _ => {
            error!(
                "Unsupported Exception EC:{:#x?}!",
                ESR_EL2.read(ESR_EL2::EC)
            );
            error!("esr_el2: iss {:#x?}", ESR_EL2.read(ESR_EL2::ISS));
            loop {}

        }
    }
}

pub(super) fn arch_handle_trap_el2(_regs: &mut GeneralRegisters) -> ! {
    let elr = ELR_EL2.get();
    let esr = ESR_EL2.get();
    let far = FAR_EL2.get();
    match ESR_EL2.read_as_enum(ESR_EL2::EC) {
        Some(ESR_EL2::EC::Value::HVC64) => {
            println!("EL2 Exception: HVC64 call, ELR_EL2: {:#x?}", ELR_EL2.get());
        }
        Some(ESR_EL2::EC::Value::SMC64) => {
            println!("EL2 Exception: SMC64 call, ELR_EL2: {:#x?}", ELR_EL2.get());
        }
        Some(ESR_EL2::EC::Value::DataAbortCurrentEL) => {
            println!(
                "EL2 Exception: Data Abort, ELR_EL2: {:#x?}, ESR_EL2: {:#x?}, FAR_EL2: {:#x?}",
                elr, esr, far
            );
            loop {}
        }
        Some(ESR_EL2::EC::Value::InstrAbortCurrentEL) => {
            println!(
                "EL2 Exception: Instruction Abort, ELR_EL2: {:#x?}, ESR_EL2: {:#x?},FAR_EL2: {:#x?}",
                elr, esr, far
            );
        }
        _ => {
            println!(
                "Unhandled EL2 Exception: EC={:#x?}",
                ESR_EL2.read(ESR_EL2::EC)
            );
        }
    }
    loop {}
}

fn handle_iabt(_regs: &mut GeneralRegisters) {
    let iss = ESR_EL2.read(ESR_EL2::ISS);
    let op = iss >> 6 & 0x1;
    let hpfar = read_sysreg!(HPFAR_EL2);
    let far = read_sysreg!(FAR_EL2);
    let address = (far & 0xfff) | (hpfar << 8);
    error!(
        "Failed to fetch instruction (op={}) at {:#x?}, ELR_EL2={:#x?}!",
        op,
        address,
        ELR_EL2.get()
    );
    loop {}

}

fn hvisor_mem_range() -> (usize, usize) {
    extern "C" {
        fn skernel();
        fn __hv_end();
    }
    (skernel as usize, __hv_end as usize)
}

fn check_fault_in_hvisor_mem(fault_addr: usize) -> bool {
    let (hv_start, hv_end) = hvisor_mem_range();
    if (hv_start..hv_end).contains(&fault_addr) {
        error!(
            "FAULT ADDRESS {:#x} is within hvisor's physical memory range [{:#x}, {:#x})",
            fault_addr, hv_start, hv_end,
        );
        error!(
            "LIKELY CAUSE: the guest device tree (DTB) or memory config \
             includes hvisor's physical address range."
        );
        error!(
            "FIX: ensure the guest's DTB and zone memory_regions exclude \
             the hvisor range [{:#x}, {:#x}).",
            hv_start, hv_end,
        );
        if is_this_root_zone() {
            error!("     For root zone: also check ROOT_ZONE_MEMORY_REGIONS in board.rs.");
        }
        true
    } else {
        false
    }
}

fn handle_dabt(regs: &mut GeneralRegisters) {
    let iss = ESR_EL2.read(ESR_EL2::ISS);
    let decoded = super::trap_model::decode_dabt_iss(iss);
    let is_write = decoded.is_write;
    let srt = decoded.srt;
    let sse = decoded.sse;
    let size = decoded.size;
    let hpfar = read_sysreg!(HPFAR_EL2);
    let far = read_sysreg!(FAR_EL2);
    let address = super::trap_model::dabt_fault_address(far, hpfar);

    let mut mmio_access = MMIOAccess {
        address: address as _,
        size,
        is_write,
        value: super::trap_model::mmio_input_value(regs, is_write, srt) as _,
    };

    trace!("handle_dabt: {:#x?}", mmio_access);

    match mmio_handle_access(&mut mmio_access) {
        Ok(_) => {
            if !is_write {
                let value = super::trap_model::mmio_read_result(mmio_access.value, size, sse);
                super::trap_model::write_guest_register(regs, srt, value as _);
            }
        }
        Err(e) => {
            check_fault_in_hvisor_mem(address as usize);
            error!("mmio_handle_access: {:#x?}", e);
            zone_error();
        }
    }

    arch_skip_instruction(regs);
}

use super::trap_model::{decode_sysreg, is_icc_sgi1r_el1, SysRegEncoding};

fn handle_sysreg(regs: &mut GeneralRegisters) {

    trace!("esr_el2: iss {:#x?}", ESR_EL2.read(ESR_EL2::ISS));

    let esr = ESR_EL2.get();
    let sys = decode_sysreg(esr);

    if is_icc_sgi1r_el1(&sys) {
        trace!("handle sgi el1");
        let rt = sys.rt as usize;
        let val = super::trap_model::sgi_register_value(regs, sys.rt);
        trace!("esr_el2 rt{}: {:#x?}", rt, val);
        let sgi_id: u64 = super::trap_model::sgi_id_from_value(val);
        if !super::trap_model::sgi_should_write(this_cpu_data().vcpu_state.is_running()) {
            trace!("skip send sgi {:#x?}", sgi_id);
        } else {
            trace!("send sgi {:#x?}", sgi_id);
            write_sysreg!(icc_sgi1r_el1, val);
        }
        arch_skip_instruction(regs);
    } else {
        error!("unhandled msr or mrs sys: {:#x?}", sys);
        loop {}
    }
}

use super::trap_model::handle_hvc;

pub fn hvc_context_impl(code: u64, arg0: u64, arg1: u64) -> HyperCall<'static> {

    let cpu_data = this_cpu_data();

    trace!(
        "HVC from CPU{},code:{:#x?},arg0:{:#x?},arg1:{:#x?}",
        cpu_data.id,
        code,
        arg0,
        arg1
    );
    HyperCall::new(cpu_data)
}

fn handle_smc(regs: &mut GeneralRegisters) {
    let (code, arg0, arg1, arg2) = (regs.usr[0], regs.usr[1], regs.usr[2], regs.usr[3]);

    let result = match super::trap_model::smc_dispatch_target_exec(code) {
        1 => handle_arch_smc(regs, code, arg0, arg1, arg2),
        2 => handle_psci_smc(regs, code, arg0, arg1, arg2),
        3 => {
            let ret = smc_call(code, &regs.usr[1..18]);
            super::trap_model::firmware_smc_writeback(regs, ret);
            ret[0]
        }
        _ => {
            warn!("unsupported smc {:#x?}", code);
            0
        }
    };
    regs.usr[0] = result;

    arch_skip_instruction(regs);
}

use super::trap_model::psci_emulate_features_info;

pub fn psci_target_cpu_impl(mpidr: u64) -> u64 {
    mpidr_to_cpuid(mpidr)
}

pub fn psci_target_stopped_impl(cpu: usize) -> bool {
    get_cpu_data(cpu).vcpu_state.is_stopped()
}

pub fn psci_cpu_on_write_impl(cpu: usize, entry: usize) {
    info!("psci: try to wake up cpu {}", cpu);
    let target_data = get_cpu_data(cpu as _);
    let _lock = target_data.ctrl_lock.lock();
    target_data.cpu_on_entry = entry;
    target_data.vcpu_state.store(VcpuState::Ready);
    send_event(cpu as _, SGI_IPI_ID as _, IPI_EVENT_WAKEUP);
    drop(_lock);
}

pub fn psci_affinity_info_impl(mpidr: u64) -> bool {
    get_cpu_data(mpidr as _).vcpu_state.is_online()
}

pub fn psci_system_off_context_impl() -> (usize, crate::cpu_data::CpuSet) {
    (this_cpu_data().id, this_zone().read().cpu_set())
}

pub fn psci_system_off_clear_cpu_impl(cpu_id: usize) {
    let target_cpu = get_cpu_data(cpu_id);
    let _lock = target_cpu.ctrl_lock.lock();
    target_cpu.zone = None;
    send_event(cpu_id, SGI_IPI_ID as _, IPI_EVENT_SHUTDOWN);
}

pub fn psci_system_off_current_clear_impl() {
    this_cpu_data().zone = None;
}

pub fn psci_system_off_zone_id_impl() -> usize {
    this_zone().id()
}

pub fn psci_system_off_remove_zone_impl(zone_id: usize) {
    remove_zone(zone_id);
}

pub fn psci_system_off_finish_impl() -> ! {
    if is_this_root_zone() {
        psci::system_off().unwrap();
    }
    this_cpu_data().arch_cpu.idle()
}

pub use super::psci_state::{psci_affinity_info, psci_emulate_cpu_on, psci_system_off};

fn handle_psci_smc(
    regs: &mut GeneralRegisters,
    code: u64,
    arg0: u64,
    _arg1: u64,
    _arg2: u64,
) -> u64 {
    match code {
        PsciFnId::PSCI_VERSION | PsciFnId::PSCI_MIG_INFO_TYPE => {
            super::trap_model::psci_fixed_result(code).unwrap()
        }
        PsciFnId::PSCI_CPU_SUSPEND_32 | PsciFnId::PSCI_CPU_SUSPEND_64 => {
            wfi();
            gic_handle_irq();
            0
        }
        PsciFnId::PSCI_CPU_OFF_32 | PsciFnId::PSCI_CPU_OFF_64 => {
            todo!();
        }
        PsciFnId::PSCI_AFFINITY_INFO_32 | PsciFnId::PSCI_AFFINITY_INFO_64 => {
            psci_affinity_info(arg0)
        }
        PsciFnId::PSCI_FEATURES => psci_emulate_features_info(regs.usr[1]),
        PsciFnId::PSCI_CPU_ON_32 | PsciFnId::PSCI_CPU_ON_64 => psci_emulate_cpu_on(regs),
        PsciFnId::PSCI_SYSTEM_OFF => {
            psci_system_off()
        }

        _ => {
            warn!("unsupported smc standard service {:#x?}", code);
            0
        }
    }
}

fn handle_arch_smc(
    _regs: &mut GeneralRegisters,
    code: u64,
    _arg0: u64,
    _arg1: u64,
    _arg2: u64,
) -> u64 {
    if code != SMCccFnId::SMCCC_VERSION && code != SMCccFnId::SMCCC_ARCH_FEATURES {
        error!("unsupported ARM smc service");
    }
    super::trap_model::arch_smc_result(code)
}

fn arch_skip_instruction(_regs: &mut GeneralRegisters) {

    let mut pc = ELR_EL2.get();

    pc = super::trap_model::advanced_elr(pc, ESR_EL2.get());
    ELR_EL2.set(pc);
}

pub(super) fn arch_dump_exit(reason: u64) -> ! {

    error!("Unsupported Exit:{:#x?}, elr={:#x?}", reason, ELR_EL2.get());
    loop {}
}

#[naked]
#[no_mangle]
pub unsafe extern "C" fn vmreturn(_gu_regs: usize) -> ! {
    core::arch::asm!(
        "
        /* x0: guest registers */
        mov	sp, x0
        ldp	x1, x0, [sp], #16	/* x1 is the exit_reason */
        ldp	x1, x2, [sp], #16
        ldp	x3, x4, [sp], #16
        ldp	x5, x6, [sp], #16
        ldp	x7, x8, [sp], #16
        ldp	x9, x10, [sp], #16
        ldp	x11, x12, [sp], #16
        ldp	x13, x14, [sp], #16
        ldp	x15, x16, [sp], #16
        ldp	x17, x18, [sp], #16
        ldp	x19, x20, [sp], #16
        ldp	x21, x22, [sp], #16
        ldp	x23, x24, [sp], #16
        ldp	x25, x26, [sp], #16
        ldp	x27, x28, [sp], #16
        ldp	x29, x30, [sp], #16
        /*now el2 sp point to per cpu stack top*/
        eret                            //ret to el2_entry hvc #0 now,depend on ELR_EL2
        
    ",
        options(noreturn),
    )
}
