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
use vstd::prelude::*;

verus! {

#[allow(dead_code)]
#[allow(non_snake_case)]
#[allow(non_upper_case_globals)]
pub mod ExceptionType {
    pub const EXIT_REASON_EL2_ABORT: u64 = 0x0;
    pub const EXIT_REASON_EL2_IRQ: u64 = 0x1;
    pub const EXIT_REASON_EL1_ABORT: u64 = 0x2;
    pub const EXIT_REASON_EL1_IRQ: u64 = 0x3;
    pub const EXIT_REASON_EL1_AARCH32_ABORT: u64 = 0x4;
    pub const EXIT_REASON_EL1_AARCH32_IRQ: u64 = 0x5;
}
pub const SMC_TYPE_MASK: u64 = 0x3F000000;
#[allow(non_snake_case)]
pub mod SmcType {
    pub const ARCH_SC: u64 = 0x0;
    pub const SIP_SC: u64 = 0x02000000;
    pub const STANDARD_SC: u64 = 0x04000000;
    pub const TOS_SC_START: u64 = 0x32000000;
    pub const TOS_SC_END: u64 = 0x3F000000;
}

pub const PSCI_VERSION_1_1: u64 = 0x10001;
pub const PSCI_TOS_NOT_PRESENT_MP: u64 = 2;
pub const ARM_SMCCC_VERSION_1_1: u64 = 0x10001;

#[allow(non_snake_case)]
pub mod PsciFnId {
    pub const PSCI_VERSION: u64 = 0x84000000;
    pub const PSCI_CPU_SUSPEND_32: u64 = 0x84000001;
    pub const PSCI_CPU_OFF_32: u64 = 0x84000002;
    pub const PSCI_CPU_ON_32: u64 = 0x84000003;
    pub const PSCI_AFFINITY_INFO_32: u64 = 0x84000004;
    pub const PSCI_MIG_INFO_TYPE: u64 = 0x84000006;
    pub const PSCI_SYSTEM_OFF: u64 = 0x84000008;
    pub const PSCI_FEATURES: u64 = 0x8400000a;

    pub const PSCI_CPU_SUSPEND_64: u64 = 0xc4000001;
    pub const PSCI_CPU_OFF_64: u64 = 0xc4000002;
    pub const PSCI_CPU_ON_64: u64 = 0xc4000003;
    pub const PSCI_AFFINITY_INFO_64: u64 = 0xc4000004;
}
#[allow(non_snake_case)]
pub mod SMCccFnId {
    pub const SMCCC_VERSION: u64 = 0x80000000;
    pub const SMCCC_ARCH_FEATURES: u64 = 0x80000001;
}

pub open spec fn psci_supported(code: u64) -> bool {
    code == PsciFnId::PSCI_VERSION
        || code == PsciFnId::PSCI_CPU_SUSPEND_32
        || code == PsciFnId::PSCI_CPU_SUSPEND_64
        || code == PsciFnId::PSCI_CPU_OFF_32
        || code == PsciFnId::PSCI_CPU_ON_32
        || code == PsciFnId::PSCI_CPU_ON_64
        || code == PsciFnId::PSCI_AFFINITY_INFO_32
        || code == PsciFnId::PSCI_AFFINITY_INFO_64
        || code == PsciFnId::PSCI_FEATURES
        || code == SMCccFnId::SMCCC_VERSION
}

pub fn psci_supported_exec(code: u64) -> (r: bool)
    ensures
        r == psci_supported(code),
{
    code == PsciFnId::PSCI_VERSION
        || code == PsciFnId::PSCI_CPU_SUSPEND_32
        || code == PsciFnId::PSCI_CPU_SUSPEND_64
        || code == PsciFnId::PSCI_CPU_OFF_32
        || code == PsciFnId::PSCI_CPU_ON_32
        || code == PsciFnId::PSCI_CPU_ON_64
        || code == PsciFnId::PSCI_AFFINITY_INFO_32
        || code == PsciFnId::PSCI_AFFINITY_INFO_64
        || code == PsciFnId::PSCI_FEATURES
        || code == SMCccFnId::SMCCC_VERSION
}

pub fn psci_emulate_features_info(code: u64) -> (r: u64)
    ensures
        r == 0 <==> psci_supported(code),
        psci_supported(code) ==> r == 0,
        !psci_supported(code) ==> r == u64::MAX,
{
    let supported = psci_supported_exec(code);
    if supported {
        assert(psci_supported(code));
        0
    } else {
        assert(!supported);
        assert(!psci_supported(code));
        u64::MAX
    }
}

#[derive(Debug)]
pub struct SysRegEncoding {
    pub is_read: bool,
    pub op0: u8,
    pub op1: u8,
    pub crn: u8,
    pub crm: u8,
    pub op2: u8,
    pub rt: u8,
}

pub fn decode_sysreg(esr: u64) -> (r: SysRegEncoding)
    ensures
        r.is_read == ((esr & 0x1) != 0),
        r.op0 == ((esr >> 20) & 0x3) as u8,
        r.op1 == ((esr >> 14) & 0x7) as u8,
        r.crn == ((esr >> 10) & 0xf) as u8,
        r.crm == ((esr >> 1) & 0xf) as u8,
        r.op2 == ((esr >> 17) & 0x7) as u8,
        r.rt == ((esr >> 5) & 0x1f) as u8,
        r.rt < 32,
{
    assert(((esr >> 5) & 0x1f) < 32) by(bit_vector);
    let rt = ((esr >> 5) & 0x1f) as u8;

    SysRegEncoding {
        is_read: (esr & 0x1) != 0,
        op0: ((esr >> 20) & 0x3) as u8,
        op1: ((esr >> 14) & 0x7) as u8,
        crn: ((esr >> 10) & 0xf) as u8,
        crm: ((esr >> 1) & 0xf) as u8,
        op2: ((esr >> 17) & 0x7) as u8,
        rt,
    }
}

pub open spec fn is_icc_sgi1r_el1_spec(sys: SysRegEncoding) -> bool {
    !sys.is_read && sys.op0 == 3 && sys.op1 == 0 && sys.crn == 12 && sys.crm == 11 && sys.op2 == 5
}

pub fn is_icc_sgi1r_el1(sys: &SysRegEncoding) -> (r: bool)
    ensures
        r == is_icc_sgi1r_el1_spec(*sys),
{
    !sys.is_read &&
        sys.op0 == 3 &&
        sys.op1 == 0 &&
        sys.crn == 12 &&
        sys.crm == 11 &&
        sys.op2 == 5
}

pub open spec fn skip_amount(esr: u64) -> u64 {
    if (esr >> 25) & 0x1 == 0 {
        2
    } else if (esr >> 25) & 0x1 == 1 {
        4
    } else {
        0
    }
}

pub fn arch_skip_amount(esr: u64) -> (r: u64)
    ensures
        r == skip_amount(esr),
        (esr >> 25) & 0x1 == 0 ==> r == 2,
        (esr >> 25) & 0x1 == 1 ==> r == 4,
{
    match (esr >> 25) & 0x1 {
        0 => 2,
        1 => 4,
        _ => 0,
    }
}

pub fn advanced_elr(elr: u64, esr: u64) -> (r: u64)
    requires
        (esr >> 25) & 0x1 <= 1,
        elr + skip_amount(esr) <= u64::MAX,
    ensures
        r == elr + skip_amount(esr),
{
    elr + arch_skip_amount(esr)
}

#[derive(Debug)]
pub struct DabtIss {
    pub is_write: bool,
    pub srt: u64,
    pub sse: bool,
    pub sas: u64,
    pub size: usize,
}

#[verifier::bit_vector]
proof fn lemma_dabt_size(sas: u64)
    requires
        sas <= 3,
    ensures
        sas < 32,
        1usize << sas == 1 || 1usize << sas == 2 || 1usize << sas == 4 || 1usize << sas == 8,
{}

pub fn decode_dabt_iss(iss: u64) -> (r: DabtIss)
    ensures
        r.is_write == ((iss >> 6) & 0x1 != 0),
        r.srt == (iss >> 16) & 0x1f,
        r.sse == ((iss >> 21) & 0x1 != 0),
        r.sas == (iss >> 22) & 0x3,
        r.size == 1usize << r.sas,
        r.srt < 32,
        r.srt != 31 ==> r.srt < 31,
        r.size == 1 || r.size == 2 || r.size == 4 || r.size == 8,
{
    let is_write = (iss >> 6 & 0x1) != 0;
    let srt = iss >> 16 & 0x1f;
    let sse = (iss >> 21 & 0x1) != 0;
    let sas = iss >> 22 & 0x3;
    assert(((iss >> 16) & 0x1f) < 32) by(bit_vector);
    assert(((iss >> 22) & 0x3) <= 3) by(bit_vector);
    proof {
        lemma_dabt_size(sas);
    }
    let size = 1usize << sas;

    DabtIss { is_write, srt, sse, sas, size }
}

pub fn dabt_fault_address(far: u64, hpfar: u64) -> (r: u64)
    requires
        hpfar <= u64::MAX >> 8,
    ensures
        r == (far & 0xfff) | (hpfar << 8),
        hpfar & 0xf == 0 ==> r & 0xfff == far & 0xfff,
{
    assert(hpfar & 0xf == 0 ==> (((far & 0xfff) | (hpfar << 8)) & 0xfff) == far & 0xfff) by(bit_vector);
    (far & 0xfff) | (hpfar << 8)
}

pub assume_specification[crate::arch::aarch64::trap::hvc_context_impl](code: u64, arg0: u64, arg1: u64) -> crate::hypercall::HyperCall<'static>;

pub assume_specification[crate::error::HvError::code](error: &crate::error::HvError) -> (r: isize)
    ensures r == (0int - crate::hypercall_state::hypercall_error_code(error) as int) as isize,
;

pub fn handle_hvc(regs: &mut super::cpu_model::GeneralRegisters) -> (r: Ghost<crate::hypercall::HyperCallResult>)
    requires crate::hypercall_state::hypercall_input_valid(regs.usr[0], regs.usr[1], regs.usr[2]),
    ensures
        crate::hypercall_state::hypercall_postcondition(crate::hypercall_state::previous_hypercall_model(),
            crate::hypercall_state::current_hypercall_model(), old(regs).usr[0], old(regs).usr[1], old(regs).usr[2], &r@),
        final(regs).exit_reason == old(regs).exit_reason,
        final(regs).usr@ == old(regs).usr@.update(0, match r@ {
            Ok(value) => value as u64,
            Err(e) => ((0int - crate::hypercall_state::hypercall_error_code(&e) as int) as isize) as usize as u64,
        }),
{
    let (code, arg0, arg1) = (regs.usr[0], regs.usr[1], regs.usr[2]);
    let mut hc = crate::arch::aarch64::trap::hvc_context_impl(code, arg0, arg1);
    let raw = crate::hypercall_state::hypercall(&mut hc, code, arg0, arg1);
    let ghost witness = raw;
    let result = match raw {
        Ok(ret) => Ok(ret),
        Err(e) => {
            error!("hypercall error: {:#?}", e);
            Err(e.code())
        }
    };
    debug!("HVC result = {:?}", result);
    hvc_write_result(regs, result);
    Ghost(witness)
}

pub fn hvc_write_result(regs: &mut super::cpu_model::GeneralRegisters, result: Result<usize, isize>)
    ensures
        final(regs).exit_reason == old(regs).exit_reason,
        final(regs).usr@ == old(regs).usr@.update(0, match result {
            Ok(value) => value as u64,
            Err(error) => error as usize as u64,
        }),
{
    let value = match result {
        Ok(value) => value,
        Err(error) => error as usize,
    };
    regs.usr[0] = value as u64;
}

pub fn firmware_smc_writeback(regs: &mut super::cpu_model::GeneralRegisters, ret: [u64; 4])
    ensures
        final(regs).exit_reason == old(regs).exit_reason,
        final(regs).usr@ == old(regs).usr@.update(0, ret[0]).update(1, ret[1]).update(2, ret[2]).update(3, ret[3]),
{
    regs.usr[0] = ret[0];
    regs.usr[1] = ret[1];
    regs.usr[2] = ret[2];
    regs.usr[3] = ret[3];
}

pub fn mmio_input_value(regs: &super::cpu_model::GeneralRegisters, is_write: bool, srt: u64) -> (r: u64)
    requires
        srt < 32,
    ensures
        is_write && srt != 31 ==> r == regs.usr[srt as int],
        !is_write || srt == 31 ==> r == 0,
{
    if is_write && srt != 31 {
        regs.usr[srt as usize]
    } else {
        0
    }
}

pub fn mmio_read_result(value: usize, size: usize, sse: bool) -> (r: usize)
    requires
        size == 1 || size == 2 || size == 4,
    ensures
        sse ==> r == ((value << (32 - 8 * size)) as i32) as usize >> (32 - 8 * size),
        !sse ==> r == value,
{
    assert(size <= 4);
    assert(8 * size <= 32) by(nonlinear_arith)
        requires
            size <= 4;
    if sse {
        ((value << (32 - 8 * size)) as i32) as usize >> (32 - 8 * size)
    } else {
        value
    }
}

pub fn write_guest_register(regs: &mut super::cpu_model::GeneralRegisters, srt: u64, value: u64)
    requires
        srt < 32,
    ensures
        final(regs).exit_reason == old(regs).exit_reason,
        srt == 31 ==> final(regs).usr == old(regs).usr,
        srt != 31 ==> final(regs).usr@ == old(regs).usr@.update(srt as int, value),
{
    if srt != 31 {
        regs.usr[srt as usize] = value;
    }
}

pub fn sgi_register_value(regs: &super::cpu_model::GeneralRegisters, rt: u8) -> (r: u64)
    requires
        rt < 32,
    ensures
        rt == 31 ==> r == 0,
        rt != 31 ==> r == regs.usr[rt as int],
{
    if rt == 31 {
        0
    } else {
        regs.usr[rt as usize]
    }
}

pub fn sgi_id_from_value(val: u64) -> (r: u64)
    ensures
        r == (val & (0xfu64 << 24)) >> 24,
        r < 16,
{
    let r = (val & (0xfu64 << 24)) >> 24;
    assert(((val & (0xfu64 << 24)) >> 24) < 16) by(bit_vector);
    r
}

pub fn sgi_should_write(is_running: bool) -> (r: bool)
    ensures
        r == is_running,
{
    is_running
}

pub fn psci_fixed_result(code: u64) -> (r: Option<u64>)
    ensures
        code == PsciFnId::PSCI_VERSION ==> r == Some(PSCI_VERSION_1_1),
        code == PsciFnId::PSCI_MIG_INFO_TYPE ==> r == Some(PSCI_TOS_NOT_PRESENT_MP),
        code != PsciFnId::PSCI_VERSION && code != PsciFnId::PSCI_MIG_INFO_TYPE ==> r.is_none(),
{
    if code == PsciFnId::PSCI_VERSION {
        Some(PSCI_VERSION_1_1)
    } else if code == PsciFnId::PSCI_MIG_INFO_TYPE {
        Some(PSCI_TOS_NOT_PRESENT_MP)
    } else {
        None
    }
}

pub fn arch_smc_result(code: u64) -> (r: u64)
    ensures
        code == SMCccFnId::SMCCC_VERSION ==> r == ARM_SMCCC_VERSION_1_1,
        code == SMCccFnId::SMCCC_ARCH_FEATURES ==> r == u64::MAX,
        code != SMCccFnId::SMCCC_VERSION && code != SMCccFnId::SMCCC_ARCH_FEATURES ==> r == u64::MAX,
{
    if code == SMCccFnId::SMCCC_VERSION {
        ARM_SMCCC_VERSION_1_1
    } else {
        u64::MAX
    }
}

pub const EC_HVC64: u64 = 0x16;
pub const EC_SMC64: u64 = 0x17;
pub const EC_TRAPPED_MSR_MRS: u64 = 0x18;
pub const EC_INSTR_ABORT_LOWER: u64 = 0x20;
pub const EC_DATA_ABORT_LOWER: u64 = 0x24;

pub open spec fn el1_dispatch_target(ec: u64) -> u64 {
    if ec == EC_HVC64 {
        1
    } else if ec == EC_SMC64 {
        2
    } else if ec == EC_TRAPPED_MSR_MRS {
        3
    } else if ec == EC_DATA_ABORT_LOWER {
        4
    } else if ec == EC_INSTR_ABORT_LOWER {
        5
    } else {
        6
    }
}

proof fn lemma_el1_dispatch_complete()
    ensures
        el1_dispatch_target(EC_HVC64) == 1,
        el1_dispatch_target(EC_SMC64) == 2,
        el1_dispatch_target(EC_TRAPPED_MSR_MRS) == 3,
        el1_dispatch_target(EC_DATA_ABORT_LOWER) == 4,
        el1_dispatch_target(EC_INSTR_ABORT_LOWER) == 5,
        forall|ec: u64| el1_dispatch_target(ec) >= 1 && el1_dispatch_target(ec) <= 6,
{}

pub open spec fn valid_exit_reason(reason: u64) -> bool {
    reason <= ExceptionType::EXIT_REASON_EL1_AARCH32_IRQ
}

pub open spec fn exit_dispatch_target(reason: u64) -> u64 {
    if reason == ExceptionType::EXIT_REASON_EL1_IRQ || reason == ExceptionType::EXIT_REASON_EL1_AARCH32_IRQ {
        1
    } else if reason == ExceptionType::EXIT_REASON_EL1_ABORT || reason == ExceptionType::EXIT_REASON_EL1_AARCH32_ABORT {
        2
    } else if reason == ExceptionType::EXIT_REASON_EL2_ABORT {
        3
    } else if reason == ExceptionType::EXIT_REASON_EL2_IRQ {
        4
    } else {
        5
    }
}

proof fn lemma_exit_dispatch_complete()
    ensures
        forall|reason: u64| valid_exit_reason(reason) ==> exit_dispatch_target(reason) >= 1 && exit_dispatch_target(reason) <= 4,
        forall|reason: u64| !valid_exit_reason(reason) ==> exit_dispatch_target(reason) == 5,
        exit_dispatch_target(ExceptionType::EXIT_REASON_EL1_IRQ) == 1,
        exit_dispatch_target(ExceptionType::EXIT_REASON_EL1_AARCH32_IRQ) == 1,
        exit_dispatch_target(ExceptionType::EXIT_REASON_EL1_ABORT) == 2,
        exit_dispatch_target(ExceptionType::EXIT_REASON_EL1_AARCH32_ABORT) == 2,
        exit_dispatch_target(ExceptionType::EXIT_REASON_EL2_ABORT) == 3,
        exit_dispatch_target(ExceptionType::EXIT_REASON_EL2_IRQ) == 4,
{}

pub open spec fn smc_dispatch_target(code: u64) -> u64 {
    let kind = code & SMC_TYPE_MASK;
    if kind == SmcType::ARCH_SC {
        1
    } else if kind == SmcType::STANDARD_SC {
        2
    } else if kind == SmcType::SIP_SC || (SmcType::TOS_SC_START <= kind && kind <= SmcType::TOS_SC_END) {
        3
    } else {
        4
    }
}

proof fn lemma_smc_dispatch_complete()
    ensures
        smc_dispatch_target(SMCccFnId::SMCCC_VERSION) == 1,
        smc_dispatch_target(PsciFnId::PSCI_VERSION) == 2,
        smc_dispatch_target(0x02000000) == 3,
        smc_dispatch_target(0x32000000) == 3,
        smc_dispatch_target(0x3f000000) == 3,
{
    assert((0x80000000u64 & SMC_TYPE_MASK) == SmcType::ARCH_SC) by(bit_vector);
    assert((0x84000000u64 & SMC_TYPE_MASK) == SmcType::STANDARD_SC) by(bit_vector);
    assert((0x02000000u64 & SMC_TYPE_MASK) == SmcType::SIP_SC) by(bit_vector);
    assert((0x32000000u64 & SMC_TYPE_MASK) == SmcType::TOS_SC_START) by(bit_vector);
    assert((0x3f000000u64 & SMC_TYPE_MASK) == SmcType::TOS_SC_END) by(bit_vector);
}

pub fn exit_dispatch_target_exec(reason: u64) -> (r: u64)
    ensures
        r == exit_dispatch_target(reason),
{
    if reason == ExceptionType::EXIT_REASON_EL1_IRQ || reason == ExceptionType::EXIT_REASON_EL1_AARCH32_IRQ {
        1
    } else if reason == ExceptionType::EXIT_REASON_EL1_ABORT || reason == ExceptionType::EXIT_REASON_EL1_AARCH32_ABORT {
        2
    } else if reason == ExceptionType::EXIT_REASON_EL2_ABORT {
        3
    } else if reason == ExceptionType::EXIT_REASON_EL2_IRQ {
        4
    } else {
        5
    }
}

pub fn el1_dispatch_target_exec(ec: u64) -> (r: u64)
    ensures
        r == el1_dispatch_target(ec),
{
    if ec == EC_HVC64 {
        1
    } else if ec == EC_SMC64 {
        2
    } else if ec == EC_TRAPPED_MSR_MRS {
        3
    } else if ec == EC_DATA_ABORT_LOWER {
        4
    } else if ec == EC_INSTR_ABORT_LOWER {
        5
    } else {
        6
    }
}

pub fn smc_dispatch_target_exec(code: u64) -> (r: u64)
    ensures
        r == smc_dispatch_target(code),
{
    let kind = code & SMC_TYPE_MASK;
    if kind == SmcType::ARCH_SC {
        1
    } else if kind == SmcType::STANDARD_SC {
        2
    } else if kind == SmcType::SIP_SC || (SmcType::TOS_SC_START <= kind && kind <= SmcType::TOS_SC_END) {
        3
    } else {
        4
    }
}

}
