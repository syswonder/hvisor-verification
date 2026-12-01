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
use super::cpu_model::GeneralRegisters;
use crate::cpu_data::CpuSet;

verus! {

pub const PSCI_VCPU_STOPPED: u8 = 0;
pub const PSCI_VCPU_READY: u8 = 1;

#[derive(Copy, Clone)]
pub struct PsciEvent {
    pub cpu: usize,
    pub is_wakeup: bool,
}

pub struct PsciModel {
    pub cpu_map: crate::zone_cpu_state::CpuMapModel,
    pub current_zone: usize,
    pub current_cpu: usize,
    pub current_cpuset: CpuSet,
    pub zone_list: Seq<usize>,
    pub events: Seq<PsciEvent>,
}

impl PsciModel {
    pub open spec fn wf(self) -> bool {
        self.cpu_map.wf()
            && self.current_cpu < 4
            && self.current_cpuset.max_cpu_id < 64
            && self.zone_list.contains(self.current_zone)
    }
}

pub uninterp spec fn current_psci_model() -> PsciModel;
pub uninterp spec fn previous_psci_model() -> PsciModel;
pub uninterp spec fn psci_mpidr_to_cpuid(mpidr: u64) -> Option<u64>;

pub open spec fn psci_target_valid(mpidr: u64) -> bool {
    psci_mpidr_to_cpuid(mpidr).is_some() && psci_mpidr_to_cpuid(mpidr).unwrap() < 4
}

pub open spec fn psci_target_in_current_zone(mpidr: u64) -> bool {
    psci_target_valid(mpidr)
        && crate::cpu_data::cpu_in_set(current_psci_model().current_cpuset, psci_mpidr_to_cpuid(mpidr).unwrap() as usize)
}

pub open spec fn psci_cpu_on_postcondition(
    old: PsciModel,
    new: PsciModel,
    cpu: usize,
    entry: usize,
    result: u64,
) -> bool {
    let target = old.cpu_map.per_cpu[cpu];
    if target.vcpu_state == PSCI_VCPU_STOPPED {
        result == 0
            && new.cpu_map.per_cpu == old.cpu_map.per_cpu.insert(cpu, crate::zone_cpu_state::GhostCpuData {
                zone: target.zone,
                boot_cpu: target.boot_cpu,
                cpu_on_entry: entry,
                dtb_ipa: target.dtb_ipa,
                is_aarch32: target.is_aarch32,
                vcpu_state: PSCI_VCPU_READY,
            })
            && new.events == old.events.push(PsciEvent { cpu, is_wakeup: true })
            && new.current_zone == old.current_zone
            && new.current_cpuset == old.current_cpuset
            && new.zone_list == old.zone_list
    } else {
        result == u64::MAX - 3 && new == old
    }
}

#[verifier::external_body]
fn psci_snapshot_axiom() -> (s: Ghost<PsciModel>)
    ensures
        s@ == previous_psci_model(),
        s@.wf(),
{
    Ghost(arbitrary())
}

#[verifier::external_body]
fn psci_store_axiom(Ghost(s): Ghost<PsciModel>)
    ensures
        current_psci_model() == s,
{
}

#[verifier::external_body]
fn psci_target_cpu_axiom(mpidr: u64, Ghost(old): Ghost<PsciModel>) -> (cpu: u64)
    requires
        psci_target_valid(mpidr),
        psci_target_in_current_zone(mpidr),
        old.wf(),
    ensures
        psci_mpidr_to_cpuid(mpidr) == Some(cpu),
        crate::cpu_data::cpu_in_set(old.current_cpuset, cpu as usize),
{
    crate::arch::aarch64::trap::psci_target_cpu_impl(mpidr)
}

#[verifier::external_body]
fn psci_target_stopped_axiom(cpu: usize, Ghost(old): Ghost<PsciModel>) -> (stopped: bool)
    requires
        cpu < 4,
        old.wf(),
    ensures
        stopped == (old.cpu_map.per_cpu[cpu].vcpu_state == PSCI_VCPU_STOPPED),
{
    crate::arch::aarch64::trap::psci_target_stopped_impl(cpu)
}

#[verifier::external_body]
fn psci_cpu_on_write_axiom(cpu: usize, entry: usize, Ghost(old): Ghost<PsciModel>) -> (new: Ghost<PsciModel>)
    requires
        cpu < 4,
        old.wf(),
        old.cpu_map.per_cpu[cpu].vcpu_state == PSCI_VCPU_STOPPED,
    ensures
        psci_cpu_on_postcondition(old, new@, cpu, entry, 0),
        new@.wf(),
{
    crate::arch::aarch64::trap::psci_cpu_on_write_impl(cpu, entry);
    Ghost(arbitrary())
}

#[verifier::external_body]
fn psci_affinity_info_impl(mpidr: u64, Ghost(old): Ghost<PsciModel>) -> (online: bool)
    requires
        mpidr < 4,
        old.wf(),
    ensures
        online == (old.cpu_map.per_cpu[mpidr as usize].vcpu_state != PSCI_VCPU_STOPPED),
{
    !crate::arch::aarch64::trap::psci_affinity_info_impl(mpidr)
}

fn psci_cpu_on_verified(regs: &mut GeneralRegisters, Ghost(model): Ghost<PsciModel>) -> (r: (u64, Ghost<PsciModel>))
    requires
        model.wf(),
        psci_target_valid(regs.usr[1]),
        psci_target_in_current_zone(regs.usr[1]),
    ensures
        psci_cpu_on_postcondition(model, r.1@, psci_mpidr_to_cpuid(old(regs).usr[1]).unwrap() as usize, old(regs).usr[2] as usize, r.0),
{
    let cpu = psci_target_cpu_axiom(regs.usr[1], Ghost(model)) as usize;
    let stopped = psci_target_stopped_axiom(cpu, Ghost(model));
    if stopped {
        let new = psci_cpu_on_write_axiom(cpu, regs.usr[2] as usize, Ghost(model));
        (0, new)
    } else {
        (u64::MAX - 3, Ghost(model))
    }
}

pub fn psci_emulate_cpu_on(regs: &mut GeneralRegisters) -> (r: u64)
    requires
        psci_target_valid(regs.usr[1]),
        psci_target_in_current_zone(regs.usr[1]),
    ensures
        psci_cpu_on_postcondition(
            previous_psci_model(),
            current_psci_model(),
            psci_mpidr_to_cpuid(old(regs).usr[1]).unwrap() as usize,
            old(regs).usr[2] as usize,
            r,
        ),
{
    let old = psci_snapshot_axiom();
    let (result, new) = psci_cpu_on_verified(regs, old);
    psci_store_axiom(new);
    result
}

pub fn psci_affinity_info(mpidr: u64) -> (r: u64)
    requires
        mpidr < 4,
        psci_mpidr_to_cpuid(mpidr) == Some(mpidr),
    ensures
        r == if previous_psci_model().cpu_map.per_cpu[mpidr as usize].vcpu_state == PSCI_VCPU_STOPPED { 1u64 } else { 0u64 },
        current_psci_model() == previous_psci_model(),
{
    let old = psci_snapshot_axiom();
    let online = psci_affinity_info_impl(mpidr, old);
    psci_store_axiom(old);
    (!online) as u64
}

impl PsciModel {
    pub open spec fn with_shutdown(self, cpu: usize) -> Self {
        Self {
            cpu_map: crate::zone_cpu_state::CpuMapModel {
                per_cpu: self.cpu_map.per_cpu.insert(cpu, crate::zone_cpu_state::GhostCpuData {
                    zone: None,
                    ..self.cpu_map.per_cpu[cpu]
                }),
                ..self.cpu_map
            },
            events: self.events.push(PsciEvent { cpu, is_wakeup: false }),
            ..self
        }
    }

    pub open spec fn with_current_zone_cleared(self) -> Self {
        Self {
            cpu_map: crate::zone_cpu_state::CpuMapModel {
                per_cpu: self.cpu_map.per_cpu.insert(self.current_cpu, crate::zone_cpu_state::GhostCpuData {
                    zone: None,
                    ..self.cpu_map.per_cpu[self.current_cpu]
                }),
                ..self.cpu_map
            },
            ..self
        }
    }

    pub open spec fn with_zone_removed(self) -> Self {
        let index = choose|i: int| 0 <= i < self.zone_list.len() && self.zone_list[i] == self.current_zone;
        Self { zone_list: self.zone_list.remove(index), ..self }
    }
}

pub open spec fn system_off_prefix(old: PsciModel, upto: nat) -> PsciModel
    decreases upto
{
    if upto == 0 {
        old
    } else {
        let previous = system_off_prefix(old, (upto - 1) as nat);
        let cpu = (upto - 1) as usize;
        if cpu != old.current_cpu && crate::cpu_data::cpu_in_set(old.current_cpuset, cpu) {
            previous.with_shutdown(cpu)
        } else {
            previous
        }
    }
}

pub open spec fn system_off_postcondition(old: PsciModel, new: PsciModel) -> bool {
    new == system_off_prefix(old, 4).with_current_zone_cleared().with_zone_removed()
}

#[verifier::external_body]
fn system_off_context_axiom(Ghost(old): Ghost<PsciModel>) -> (r: (usize, CpuSet))
    ensures
        r.0 == old.current_cpu,
        r.1 == old.current_cpuset,
{
    crate::arch::aarch64::trap::psci_system_off_context_impl()
}

#[verifier::external_body]
fn system_off_clear_cpu_axiom(cpu: usize, Ghost(old): Ghost<PsciModel>) -> (new: Ghost<PsciModel>)
    requires
        cpu < 4,
        old.wf(),
    ensures
        new@ == old.with_shutdown(cpu),
        new@.wf(),
{
    crate::arch::aarch64::trap::psci_system_off_clear_cpu_impl(cpu);
    Ghost(arbitrary())
}

#[verifier::external_body]
fn system_off_current_clear_axiom(Ghost(old): Ghost<PsciModel>) -> (new: Ghost<PsciModel>)
    ensures
        new@ == old.with_current_zone_cleared(),
        new@.wf(),
{
    crate::arch::aarch64::trap::psci_system_off_current_clear_impl();
    Ghost(arbitrary())
}

#[verifier::external_body]
fn system_off_remove_zone_axiom(Ghost(model): Ghost<PsciModel>) -> (new: Ghost<PsciModel>)
    requires
        model.wf(),
    ensures
        new@ == model.with_zone_removed(),
        new@.wf(),
{
    crate::arch::aarch64::trap::psci_system_off_remove_zone_impl(crate::arch::aarch64::trap::psci_system_off_zone_id_impl());
    Ghost(arbitrary())
}

#[verifier::external_body]
fn system_off_finish_axiom(Ghost(old): Ghost<PsciModel>) -> !
    requires
        system_off_postcondition(previous_psci_model(), old),
{
    crate::arch::aarch64::trap::psci_system_off_finish_impl()
}

fn system_off_verified(Ghost(old): Ghost<PsciModel>) -> (new: Ghost<PsciModel>)
    requires
        old.wf(),
    ensures
        system_off_postcondition(old, new@),
        new@.wf(),
{
    let (current_cpu, current_cpuset) = system_off_context_axiom(Ghost(old));
    let mut new = Ghost(old);
    let mut cpu: usize = 0;
    while cpu < 4
        invariant
            cpu <= 4,
            current_cpu == old.current_cpu,
            current_cpuset == old.current_cpuset,
            new@.wf(),
            new@ == system_off_prefix(old, cpu as nat),
        decreases
            4 - cpu,
    {
        if cpu != current_cpu && current_cpuset.contains_cpu(cpu) {
            let previous = new;
            new = system_off_clear_cpu_axiom(cpu, new);
            assert(new@ == previous@.with_shutdown(cpu));
        }
        cpu += 1;
        assert(new@ == system_off_prefix(old, cpu as nat));
    }
    new = system_off_current_clear_axiom(new);
    system_off_remove_zone_axiom(new)
}

pub fn psci_system_off() -> ! {
    let old = psci_snapshot_axiom();
    let new = system_off_verified(old);
    psci_store_axiom(new);
    system_off_finish_axiom(new)
}

}
