// Copyright (c) 2025 Syswonder
// hvisor is licensed under Mulan PSL v2.
// You can use this software according to the terms and conditions of the Mulan PSL v2.
// You may obtain a copy of Mulan PSL v2 at:
//     http://license.coscl.org.cn/MulanPSL2
// THIS SOFTWARE IS PROVIDED ON AN "AS IS" BASIS, WITHOUT WARRANTIES OF ANY KIND, EITHER
// EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO NON-INFRINGEMENT, MERCHANTABILITY OR
// FIT FOR A PARTICULAR PURPOSE.
// See the Mulan PSL v2 for more details.
use vstd::prelude::*;
use super::cpu_model::{ArchCpu, vtcr_value};

verus! {

pub const VCPU_STOPPED: u8 = 0;
pub const VCPU_READY: u8 = 1;
pub const VCPU_RUNNING: u8 = 2;
pub const VCPU_BLOCKED: u8 = 3;

pub struct GuestHwModel {
    pub elr_el2: u64,
    pub spsr_el2: u64,
    pub hcr_el2: u64,
    pub vtcr_el2: u64,
    pub sysregs: Map<usize, u64>,
    pub guest_gprs: Seq<u64>,
    pub exit_reason: u64,
    pub vcpu_state: u8,
    pub gpm_active: bool,
    pub parking_initialized: bool,
    pub parking_active: bool,
    pub guest_reg_ptr: usize,
}

impl GuestHwModel {
    pub open spec fn with_elr(self, value: u64) -> Self {
        Self { elr_el2: value, ..self }
    }

    pub open spec fn with_spsr(self, value: u64) -> Self {
        Self { spsr_el2: value, ..self }
    }

    pub open spec fn with_hcr(self, value: u64) -> Self {
        Self { hcr_el2: value, ..self }
    }

    pub open spec fn with_hcr_spsr_aarch32(self) -> Self {
        Self { hcr_el2: super::cpu_model::hcr_el2_aarch32_value(), spsr_el2: 0x1d3, ..self }
    }

    pub open spec fn with_vtcr(self, value: u64) -> Self {
        Self { vtcr_el2: value, ..self }
    }

    pub open spec fn with_sysreg(self, id: usize, value: u64) -> Self {
        Self { sysregs: self.sysregs.insert(id, value), ..self }
    }

    pub open spec fn with_guest_gprs_cleared(self) -> Self {
        Self { guest_gprs: Seq::new(31, |_i| 0u64), exit_reason: 0, ..self }
    }

    pub open spec fn with_guest_x0(self, dtb: u64) -> Self {
        Self { guest_gprs: self.guest_gprs.update(0, dtb), ..self }
    }

    pub open spec fn with_vcpu_state(self, state: u8) -> Self {
        Self { vcpu_state: state, ..self }
    }

    pub open spec fn with_gpm_active(self) -> Self {
        Self { gpm_active: true, parking_active: false, ..self }
    }

    pub open spec fn with_parking_initialized(self) -> Self {
        Self { parking_initialized: true, ..self }
    }

    pub open spec fn with_parking_active(self) -> Self {
        Self { parking_initialized: true, parking_active: true, gpm_active: false, ..self }
    }

    pub open spec fn with_guest_reg_ptr(self, ptr: usize) -> Self {
        Self { guest_reg_ptr: ptr, ..self }
    }
}

pub uninterp spec fn spec_vtcr_parange() -> u64;
pub uninterp spec fn spec_vtcr_parange_bits() -> usize;
pub uninterp spec fn spec_vtcr_s2_pt_level3() -> bool;
pub uninterp spec fn spec_guest_reg_ptr(cpuid: usize) -> usize;

pub open spec fn sysregs_after_reset(old: Map<usize, u64>) -> Map<usize, u64> {
    old.insert(0, 0).insert(1, 0).insert(2, 0).insert(3, 0).insert(4, 0)
        .insert(5, 0).insert(6, 0).insert(7, 0).insert(8, 0).insert(9, 0)
        .insert(10, 0).insert(11, 0).insert(12, 0).insert(13, 0).insert(14, 0)
        .insert(15, 0).insert(16, 0).insert(17, 0).insert(18, 0).insert(19, 0)
        .insert(20, 0).insert(21, 0).insert(22, 0).insert(23, 0).insert(24, 0)
        .insert(25, 0).insert(26, 0).insert(27, 0).insert(28, 0)
        .insert(29, 0x30D00800)
}

pub open spec fn guest_regs_reset(s: GuestHwModel, dtb: u64) -> bool {
    s.exit_reason == 0 && s.guest_gprs.len() == 31 && s.guest_gprs[0] == dtb
        && forall|i: int| 1 <= i < 31 ==> s.guest_gprs[i] == 0
}

pub open spec fn reset_postcondition(s: GuestHwModel, entry: u64, dtb: u64) -> bool {
    s.elr_el2 == entry && s.spsr_el2 == 0x3c5
        && s.hcr_el2 == super::cpu_model::hcr_el2_aarch64_value()
        && s.vtcr_el2 == super::cpu_model::vtcr_el2_value(
            spec_vtcr_parange(),
            spec_vtcr_parange_bits(),
            spec_vtcr_s2_pt_level3(),
        )
        && guest_regs_reset(s, dtb)
}

pub open spec fn reset_frame(old: GuestHwModel, new: GuestHwModel) -> bool {
    new.vcpu_state == old.vcpu_state
        && new.gpm_active == old.gpm_active
        && new.parking_initialized == old.parking_initialized
        && new.parking_active == old.parking_active
        && new.guest_reg_ptr == old.guest_reg_ptr
}

pub open spec fn run_reset_postcondition(cpu: ArchCpu, s: GuestHwModel, entry: u64, dtb: u64) -> bool {
    s.elr_el2 == entry
        && s.vtcr_el2 == super::cpu_model::vtcr_el2_value(
            spec_vtcr_parange(),
            spec_vtcr_parange_bits(),
            spec_vtcr_s2_pt_level3(),
        )
        && guest_regs_reset(s, dtb)
        && if cpu.is_aarch32 {
            s.hcr_el2 == super::cpu_model::hcr_el2_aarch32_value() && s.spsr_el2 == 0x1d3
        } else {
            s.hcr_el2 == super::cpu_model::hcr_el2_aarch64_value() && s.spsr_el2 == 0x3c5
        }
}

pub open spec fn run_vmreturn_ready(cpu: ArchCpu, s: GuestHwModel, entry: u64, dtb: u64) -> bool {
    run_reset_postcondition(cpu, s, entry, dtb)
        && s.sysregs == sysregs_after_reset(Map::empty())
        && s.vcpu_state == VCPU_RUNNING
        && s.gpm_active && !s.parking_active
        && s.guest_reg_ptr > 0
}

pub open spec fn idle_vmreturn_ready(s: GuestHwModel, dtb: u64) -> bool {
    reset_postcondition(s, 0, dtb)
        && s.sysregs == sysregs_after_reset(Map::empty())
        && s.vcpu_state == VCPU_STOPPED
        && s.parking_initialized && s.parking_active && !s.gpm_active
        && s.guest_reg_ptr > 0
}

#[verifier::external_body]
fn hw_snapshot_axiom() -> (s: Ghost<GuestHwModel>)
    ensures
        s@.vcpu_state <= VCPU_BLOCKED,
        s@.sysregs == Map::empty(),
{
    Ghost(arbitrary())
}

#[verifier::external_body]
fn this_cpu_id_axiom(cpu: &ArchCpu) -> (id: usize)
    ensures
        id == cpu.cpuid,
{
    crate::arch::cpu::this_cpu_id()
}

#[verifier::external_body]
fn activate_gpm_axiom(Ghost(old): Ghost<GuestHwModel>) -> (new: Ghost<GuestHwModel>)
    ensures
        new@ == old.with_gpm_active(),
{
    crate::arch::cpu::activate_gpm_impl();
    Ghost(arbitrary())
}

#[verifier::external_body]
fn cpu_on_entry_axiom() -> (entry: usize) {
    crate::arch::cpu::cpu_on_entry_impl()
}

#[verifier::external_body]
fn dtb_ipa_axiom() -> (dtb: usize) {
    crate::arch::cpu::dtb_ipa_impl()
}

#[verifier::external_body]
fn elr_write_axiom(entry: usize, Ghost(old): Ghost<GuestHwModel>) -> (new: Ghost<GuestHwModel>)
    ensures
        new@ == old.with_elr(entry as u64),
{
    crate::arch::cpu::elr_write_impl(entry);
    Ghost(arbitrary())
}

#[verifier::external_body]
fn spsr_reset_axiom(Ghost(old): Ghost<GuestHwModel>) -> (new: Ghost<GuestHwModel>)
    ensures
        new@ == old.with_spsr(0x3c5),
{
    crate::arch::cpu::spsr_reset_impl();
    Ghost(arbitrary())
}

#[verifier::external_body]
fn guest_regs_clear_axiom(cpu: &ArchCpu, Ghost(old): Ghost<GuestHwModel>) -> (new: Ghost<GuestHwModel>)
    ensures
        new@ == old.with_guest_gprs_cleared(),
{
    crate::arch::cpu::guest_regs_clear_impl(cpu);
    Ghost(arbitrary())
}

#[verifier::external_body]
fn guest_x0_set_axiom(cpu: &ArchCpu, dtb: usize, Ghost(old): Ghost<GuestHwModel>) -> (new: Ghost<GuestHwModel>)
    ensures
        new@ == old.with_guest_x0(dtb as u64),
{
    crate::arch::cpu::guest_x0_set_impl(cpu, dtb);
    Ghost(arbitrary())
}

#[verifier::external_body]
fn write_sysreg_axiom(id: usize, value: u64, Ghost(old): Ghost<GuestHwModel>) -> (new: Ghost<GuestHwModel>)
    requires
        id < 30,
    ensures
        new@ == old.with_sysreg(id, value),
{
    crate::arch::cpu::write_sysreg_dispatch(id, value);
    Ghost(arbitrary())
}

#[verifier::external_body]
fn vtcr_parange_axiom() -> (value: u64)
    ensures
        value == spec_vtcr_parange(),
        value <= 7,
{
    crate::arch::cpu::vtcr_parange_impl()
}

#[verifier::external_body]
fn vtcr_parange_bits_axiom() -> (value: usize)
    ensures
        value == spec_vtcr_parange_bits(),
        1 <= value && value <= 64,
{
    crate::arch::cpu::vtcr_parange_bits_impl()
}

#[verifier::external_body]
fn vtcr_s2_pt_level3_axiom() -> (value: bool)
    ensures
        value == spec_vtcr_s2_pt_level3(),
{
    crate::arch::cpu::vtcr_s2_pt_level3_impl()
}

#[verifier::external_body]
fn vtcr_write_axiom(value: u64, Ghost(old): Ghost<GuestHwModel>) -> (new: Ghost<GuestHwModel>)
    ensures
        new@ == old.with_vtcr(value),
{
    crate::arch::cpu::vtcr_write_impl(value);
    Ghost(arbitrary())
}

#[verifier::external_body]
fn hcr_write_axiom(Ghost(old): Ghost<GuestHwModel>) -> (new: Ghost<GuestHwModel>)
    ensures
        new@ == old.with_hcr(super::cpu_model::hcr_el2_aarch64_value()),
{
    crate::arch::cpu::hcr_write_impl();
    Ghost(arbitrary())
}

#[verifier::external_body]
fn aarch32_override_axiom(Ghost(old): Ghost<GuestHwModel>) -> (new: Ghost<GuestHwModel>)
    ensures
        new@ == old.with_hcr_spsr_aarch32(),
{
    crate::arch::cpu::aarch32_override_impl();
    Ghost(arbitrary())
}

#[verifier::external_body]
fn vcpu_state_store_axiom(state: u8, Ghost(old): Ghost<GuestHwModel>) -> (new: Ghost<GuestHwModel>)
    requires
        state <= VCPU_BLOCKED,
    ensures
        new@ == old.with_vcpu_state(state),
{
    crate::arch::cpu::vcpu_state_store_impl(state);
    Ghost(arbitrary())
}

#[verifier::external_body]
fn parking_setup_axiom(Ghost(old): Ghost<GuestHwModel>) -> (new: Ghost<GuestHwModel>)
    ensures
        new@ == old.with_parking_initialized(),
{
    crate::arch::cpu::parking_setup_impl();
    Ghost(arbitrary())
}

#[verifier::external_body]
fn parking_activate_axiom(Ghost(old): Ghost<GuestHwModel>) -> (new: Ghost<GuestHwModel>)
    requires
        old.parking_initialized,
    ensures
        new@ == old.with_parking_active(),
{
    crate::arch::cpu::parking_activate_impl();
    Ghost(arbitrary())
}

#[verifier::external_body]
fn guest_reg_ptr_axiom(cpu: &ArchCpu, Ghost(old): Ghost<GuestHwModel>) -> (r: (usize, Ghost<GuestHwModel>))
    ensures
        r.0 == spec_guest_reg_ptr(cpu.cpuid),
        r.0 > 0,
        r.1@ == old.with_guest_reg_ptr(spec_guest_reg_ptr(cpu.cpuid)),
{
    let ptr = crate::arch::cpu::guest_reg_ptr_impl(cpu);
    (ptr, Ghost(arbitrary()))
}

#[verifier::external_body]
fn vmreturn_axiom(ptr: usize, cpu: &ArchCpu, entry: u64, dtb: u64, Ghost(s): Ghost<GuestHwModel>) -> !
    requires
        run_vmreturn_ready(*cpu, s, entry, dtb),
        ptr == s.guest_reg_ptr,
{
    crate::arch::cpu::vmreturn_impl(ptr)
}

#[verifier::external_body]
fn parking_vmreturn_axiom(ptr: usize, dtb: u64, Ghost(s): Ghost<GuestHwModel>) -> !
    requires
        idle_vmreturn_ready(s, dtb),
        ptr == s.guest_reg_ptr,
{
    crate::arch::cpu::vmreturn_impl(ptr)
}

fn reset_vm_regs_verified(Ghost(old): Ghost<GuestHwModel>) -> (new: Ghost<GuestHwModel>)
    ensures
        new@ == (GuestHwModel { sysregs: sysregs_after_reset(old.sysregs), ..old }),
{
    let s = write_sysreg_axiom(0, 0, Ghost(old));
    let s = write_sysreg_axiom(1, 0, s);
    let s = write_sysreg_axiom(2, 0, s);
    let s = write_sysreg_axiom(3, 0, s);
    let s = write_sysreg_axiom(4, 0, s);
    let s = write_sysreg_axiom(5, 0, s);
    let s = write_sysreg_axiom(6, 0, s);
    let s = write_sysreg_axiom(7, 0, s);
    let s = write_sysreg_axiom(8, 0, s);
    let s = write_sysreg_axiom(9, 0, s);
    let s = write_sysreg_axiom(10, 0, s);
    let s = write_sysreg_axiom(11, 0, s);
    let s = write_sysreg_axiom(12, 0, s);
    let s = write_sysreg_axiom(13, 0, s);
    let s = write_sysreg_axiom(14, 0, s);
    let s = write_sysreg_axiom(15, 0, s);
    let s = write_sysreg_axiom(16, 0, s);
    let s = write_sysreg_axiom(17, 0, s);
    let s = write_sysreg_axiom(18, 0, s);
    let s = write_sysreg_axiom(19, 0, s);
    let s = write_sysreg_axiom(20, 0, s);
    let s = write_sysreg_axiom(21, 0, s);
    let s = write_sysreg_axiom(22, 0, s);
    let s = write_sysreg_axiom(23, 0, s);
    let s = write_sysreg_axiom(24, 0, s);
    let s = write_sysreg_axiom(25, 0, s);
    let s = write_sysreg_axiom(26, 0, s);
    let s = write_sysreg_axiom(27, 0, s);
    let s = write_sysreg_axiom(28, 0, s);
    write_sysreg_axiom(29, 0x30D00800, s)
}

fn activate_vmm_verified(Ghost(old): Ghost<GuestHwModel>) -> (new: Ghost<GuestHwModel>)
    ensures
        new@ == (GuestHwModel {
            vtcr_el2: super::cpu_model::vtcr_el2_value(
                spec_vtcr_parange(), spec_vtcr_parange_bits(), spec_vtcr_s2_pt_level3(),
            ),
            hcr_el2: super::cpu_model::hcr_el2_aarch64_value(),
            ..old
        }),
{
    let parange = vtcr_parange_axiom();
    let parange_bits = vtcr_parange_bits_axiom();
    let level3 = vtcr_s2_pt_level3_axiom();
    let value = vtcr_value(parange, parange_bits, level3);
    let s = vtcr_write_axiom(value, Ghost(old));
    hcr_write_axiom(s)
}

fn reset_verified(cpu: &ArchCpu, entry: usize, dtb: usize, Ghost(old): Ghost<GuestHwModel>) -> (new: Ghost<GuestHwModel>)
    ensures
        reset_postcondition(new@, entry as u64, dtb as u64),
        new@.sysregs == sysregs_after_reset(old.sysregs),
        reset_frame(old, new@),
{
    let s = elr_write_axiom(entry, Ghost(old));
    let s = spsr_reset_axiom(s);
    let s = guest_regs_clear_axiom(cpu, s);
    let s = guest_x0_set_axiom(cpu, dtb, s);
    let s = reset_vm_regs_verified(s);
    activate_vmm_verified(s)
}

impl ArchCpu {
    pub fn reset(&mut self, entry: usize, dtb: usize) -> (new: Ghost<GuestHwModel>)
        ensures
            reset_postcondition(new@, entry as u64, dtb as u64),
            new@.vcpu_state <= VCPU_BLOCKED,
    {
        debug!(
            "cpu {} reset, entry: {:#x}, dtb: {:#x}",
            self.cpuid, entry, dtb
        );
        let old = hw_snapshot_axiom();
        reset_verified(self, entry, dtb, old)
    }

    pub fn run(&mut self) -> !
        requires
            self.cpuid < 4,
    {
        let current = this_cpu_id_axiom(self);
        assert(current == self.cpuid);
        let old = hw_snapshot_axiom();
        let s = activate_gpm_axiom(old);
        let entry = cpu_on_entry_axiom();
        let dtb = dtb_ipa_axiom();
        let s = reset_verified(self, entry, dtb, s);
        let s = if self.is_aarch32 {
            info!("cpu {} is aarch32", self.cpuid);

            aarch32_override_axiom(s)
        } else {
            s
        };
        let s = vcpu_state_store_axiom(VCPU_RUNNING, s);
        let (ptr, s) = guest_reg_ptr_axiom(self, s);
        assert(run_vmreturn_ready(*self, s@, entry as u64, dtb as u64));
        info!(
            "cpu {} started at {:#x?}",
            self.cpuid,
            entry
        );
        vmreturn_axiom(ptr, self, entry as u64, dtb as u64, s)
    }

    pub fn idle(&mut self) -> !
        requires
            self.cpuid < 4,
    {
        debug!("cpu {} begin to be idle", self.cpuid);
        let current = this_cpu_id_axiom(self);
        assert(current == self.cpuid);
        let old = hw_snapshot_axiom();
        let s = vcpu_state_store_axiom(VCPU_STOPPED, old);
        let s = parking_setup_axiom(s);
        let dtb = dtb_ipa_axiom();
        let s = reset_verified(self, 0, dtb, s);
        let s = parking_activate_axiom(s);
        let (ptr, s) = guest_reg_ptr_axiom(self, s);
        assert(idle_vmreturn_ready(s@, dtb as u64));
        info!("cpu {} start parking", self.cpuid);
        parking_vmreturn_axiom(ptr, dtb as u64, s)
    }
}

}
