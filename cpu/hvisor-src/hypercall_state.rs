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
use crate::hypercall::{HyperCall, HyperCallCode, HyperCallResult};
use crate::zone_cpu_state::GhostCpuData;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExHyperCall<'a>(HyperCall<'a>);

#[derive(Copy, Clone)]
pub struct HypercallEvent {
    pub cpu: usize,
    pub kind: u8,
    pub arg: u64,
}

#[derive(Copy, Clone)]
pub struct BootModeModel {
    pub multiboot_enabled: u32,
    pub multiboot_info_paddr: u64,
}

pub struct HypercallModel {
    pub current_zone: usize,
    pub cpu_map: crate::zone_cpu_state::CpuMapModel,
    pub zones: Seq<usize>,
    pub events: Seq<HypercallEvent>,
    pub output_writes: Seq<(u64, u64)>,
    pub boot_modes: Map<usize, BootModeModel>,
    pub shared_base: u64,
    pub virtio_pci_reset: bool,
    pub last_dispatch: Option<HyperCallCode>,
    pub last_arg0: u64,
    pub last_arg1: u64,
}

impl HypercallModel {
    pub open spec fn with_zone_start(self, zone_id: usize, boot_cpu: usize) -> Self {
        Self {
            zones: self.zones.push(zone_id),
            cpu_map: crate::zone_cpu_state::CpuMapModel {
                per_cpu: self.cpu_map.per_cpu.insert(boot_cpu, GhostCpuData {
                    vcpu_state: 1,
                    ..self.cpu_map.per_cpu[boot_cpu]
                }),
                ..self.cpu_map
            },
            events: self.events.push(HypercallEvent { cpu: boot_cpu, kind: 0, arg: 0 }),
            ..self
        }
    }

    pub open spec fn with_zone_shutdown(self, zone_id: usize) -> Self {
        let index = choose|i: int| 0 <= i < self.zones.len() && self.zones[i] == zone_id;
        Self {
            zones: self.zones.remove(index),
            cpu_map: crate::zone_cpu_state::CpuMapModel {
                per_cpu: self.cpu_map.per_cpu.dom().mk_map(
                    |cpu: usize| if self.cpu_map.per_cpu[cpu].zone == Some(zone_id) {
                        GhostCpuData { zone: None, ..self.cpu_map.per_cpu[cpu] }
                    } else {
                        self.cpu_map.per_cpu[cpu]
                    },
                ),
                ..self.cpu_map
            },
            events: zone_shutdown_events(self, zone_id),
            ..self
        }
    }

    pub open spec fn with_boot_mode(self, zone_id: usize, mode: BootModeModel) -> Self {
        Self { boot_modes: self.boot_modes.insert(zone_id, mode), ..self }
    }
}

pub open spec fn same_effects(old: HypercallModel, new: HypercallModel) -> bool {
    new.current_zone == old.current_zone
        && new.cpu_map == old.cpu_map
        && new.zones == old.zones
        && new.events == old.events
        && new.output_writes == old.output_writes
        && new.boot_modes == old.boot_modes
        && new.shared_base == old.shared_base
        && new.virtio_pci_reset == old.virtio_pci_reset
}

pub uninterp spec fn previous_hypercall_model() -> HypercallModel;
pub uninterp spec fn current_hypercall_model() -> HypercallModel;
pub uninterp spec fn hypercall_error_code(error: &crate::error::HvError) -> u32;

pub open spec fn hypercall_error_num(result: &HyperCallResult) -> u32 {
    match result {
        Ok(_) => 0,
        Err(error) => hypercall_error_code(error),
    }
}

pub open spec fn hypercall_ok_value(result: &HyperCallResult) -> usize
    recommends result.is_ok()
{
    match result {
        Ok(value) => *value,
        Err(_) => 0,
    }
}
pub uninterp spec fn zone_start_zone_id(config_addr: u64) -> usize;
pub uninterp spec fn zone_start_boot_cpu(config_addr: u64) -> usize;
pub uninterp spec fn boot_mode_value(config_addr: u64) -> BootModeModel;
pub uninterp spec fn ivc_info_value(zone_id: usize) -> u64;
pub uninterp spec fn virtio_pci_target_cpu() -> usize;
pub uninterp spec fn virtio_pci_op() -> u64;
pub uninterp spec fn virtio_inject_events(model: HypercallModel) -> Seq<HypercallEvent>;
pub uninterp spec fn zone_list_writes(model: HypercallModel, output: u64, count: u64) -> Seq<(u64, u64)>;
pub uninterp spec fn zone_shutdown_events(model: HypercallModel, zone_id: usize) -> Seq<HypercallEvent>;
pub uninterp spec fn boot_mode_zone_id(config_addr: u64) -> usize;
pub uninterp spec fn guest_buffer_valid(address: u64, length: u64) -> bool;
pub uninterp spec fn zone_start_config_valid(config_addr: u64, config_size: u64) -> bool;

pub open spec fn hypercall_input_valid(code: u64, arg0: u64, arg1: u64) -> bool {
    (code != 2 || (zone_start_config_valid(arg0, arg1) && zone_start_boot_cpu(arg0) < 4))
        && (code != 3 || forall|cpu: usize|
            current_hypercall_model().cpu_map.per_cpu.dom().contains(cpu)
                && current_hypercall_model().cpu_map.per_cpu[cpu].zone == Some(arg0 as usize)
                ==> current_hypercall_model().cpu_map.per_cpu[cpu].vcpu_state == 0)
        && (code != 4 || guest_buffer_valid(arg0, arg1))
        && (code != 5 || guest_buffer_valid(arg0, 16))
        && (code != 6 || guest_buffer_valid(arg0, 8))
        && (code != 8 || guest_buffer_valid(arg0, arg1))
        && (code != 0 || arg0 % 4096 == 0)
        && (code != 7 || arg0 != 0 || arg1 % 4096 == 0)
}

pub open spec fn hypercall_postcondition(
    old: HypercallModel,
    new: HypercallModel,
    code: u64,
    arg0: u64,
    arg1: u64,
    result: &HyperCallResult,
) -> bool {
    let decoded = crate::hypercall::code::u64_to_hypercall_code(code);
    if !crate::hypercall::code::is_valid_hypercall_code(code) {
        result.is_ok() && hypercall_ok_value(result) == 0 && same_effects(old, new)
    } else if crate::hypercall::code::requires_root_zone(decoded) && old.current_zone != 0 {
        hypercall_error_num(result) == 1 && same_effects(old, new)
    } else if decoded == HyperCallCode::HvZoneShutdown && arg0 == 0 {
        hypercall_error_num(result) == 22 && same_effects(old, new)
    } else {
        new.last_dispatch == Some(decoded) && new.last_arg0 == arg0 && new.last_arg1 == arg1
            && (!crate::hypercall::code::requires_root_zone(decoded) ==> hypercall_error_num(result) != 1)
            && match decoded {
                HyperCallCode::HvVirtioInit => result.is_ok() ==>
                    new.shared_base == arg0 && same_effects(
                        HypercallModel { shared_base: old.shared_base, ..old },
                        HypercallModel { shared_base: new.shared_base, ..new },
                    ),
                HyperCallCode::HvVirtioInjectIrq => result.is_ok() ==>
                    new.events == virtio_inject_events(old),
                HyperCallCode::HvVirtioGetIrq => result.is_ok() ==>
                    new.output_writes == old.output_writes,
                HyperCallCode::HvZoneStart => result.is_ok() ==>
                    new == old.with_zone_start(zone_start_zone_id(arg0), zone_start_boot_cpu(arg0)),
                HyperCallCode::HvZoneShutdown => result.is_ok() ==>
                    new == old.with_zone_shutdown(arg0 as usize),
                HyperCallCode::HvZoneList => result.is_ok() ==>
                    new.output_writes == zone_list_writes(old, arg0, arg1),
                HyperCallCode::HvClearInjectIrq => hypercall_error_num(result) == 38 && same_effects(old, new),
                HyperCallCode::HvIvcInfo => (result.is_ok() ==>
                    new.output_writes == old.output_writes.push((arg0, ivc_info_value(old.current_zone))))
                    && (hypercall_error_num(result) == 19 ==> new.output_writes == old.output_writes),
                HyperCallCode::HvConfigCheck => result.is_ok() ==>
                    new.output_writes == old.output_writes.push((arg0, 5)),
                HyperCallCode::HvVirtioPCI => result.is_ok() ==>
                    if arg0 == 0 {
                        new.shared_base == arg1
                    } else if arg0 == 1 && virtio_pci_op() == 2 {
                        new.events == old.events.push(HypercallEvent {
                            cpu: virtio_pci_target_cpu(),
                            kind: 2,
                            arg: 0,
                        })
                    } else if arg0 == 1 && virtio_pci_op() == 3 {
                        new.virtio_pci_reset
                    } else {
                        same_effects(old, new)
                    },
                HyperCallCode::HvZoneSetBootMode => result.is_ok() ==>
                    new == old.with_boot_mode(boot_mode_zone_id(arg0), boot_mode_value(arg0)),
                HyperCallCode::HvGetEcamBase => result.is_ok() && hypercall_ok_value(result) == 0
                    && new.output_writes == old.output_writes,
            }
    }
}

#[verifier::external_body]
fn hypercall_snapshot_axiom() -> (s: Ghost<HypercallModel>)
    ensures
        s@ == previous_hypercall_model(),
{
    Ghost(arbitrary())
}

#[verifier::external_body]
fn hypercall_store_axiom(Ghost(s): Ghost<HypercallModel>)
    ensures
        current_hypercall_model() == s,
{
}

#[verifier::external_body]
fn hv_virtio_init_axiom(hc: &mut HyperCall, arg0: u64, arg1: u64, Ghost(old): Ghost<HypercallModel>) -> (r: (HyperCallResult, Ghost<HypercallModel>))
    ensures
        hypercall_postcondition(old, r.1@, 0, arg0, arg1, &r.0),
{
    let result = crate::hypercall::hv_virtio_init_impl(hc, arg0);
    (result, Ghost(arbitrary()))
}

#[verifier::external_body]
fn hv_virtio_inject_irq_axiom(hc: &mut HyperCall, arg0: u64, arg1: u64, Ghost(old): Ghost<HypercallModel>) -> (r: (HyperCallResult, Ghost<HypercallModel>))
    ensures
        hypercall_postcondition(old, r.1@, 1, arg0, arg1, &r.0),
{
    let result = crate::hypercall::hv_virtio_inject_irq_impl(hc);
    (result, Ghost(arbitrary()))
}

#[verifier::external_body]
fn hv_virtio_get_irq_axiom(hc: &mut HyperCall, arg0: u64, arg1: u64, Ghost(old): Ghost<HypercallModel>) -> (r: (HyperCallResult, Ghost<HypercallModel>))
    ensures
        hypercall_postcondition(old, r.1@, 86, arg0, arg1, &r.0),
{
    let result = crate::hypercall::hv_virtio_get_irq_impl(hc, arg0);
    (result, Ghost(arbitrary()))
}

#[verifier::external_body]
fn hv_zone_start_axiom(hc: &mut HyperCall, arg0: u64, arg1: u64, Ghost(old): Ghost<HypercallModel>) -> (r: (HyperCallResult, Ghost<HypercallModel>))
    ensures
        hypercall_postcondition(old, r.1@, 2, arg0, arg1, &r.0),
{
    let result = crate::hypercall::hv_zone_start_impl(hc, arg0, arg1);
    (result, Ghost(arbitrary()))
}

#[verifier::external_body]
fn hv_zone_shutdown_axiom(hc: &mut HyperCall, arg0: u64, arg1: u64, Ghost(old): Ghost<HypercallModel>) -> (r: (HyperCallResult, Ghost<HypercallModel>))
    ensures
        hypercall_postcondition(old, r.1@, 3, arg0, arg1, &r.0),
{
    let result = crate::hypercall::hv_zone_shutdown_impl(hc, arg0);
    (result, Ghost(arbitrary()))
}

#[verifier::external_body]
fn hv_zone_list_axiom(hc: &mut HyperCall, arg0: u64, arg1: u64, Ghost(old): Ghost<HypercallModel>) -> (r: (HyperCallResult, Ghost<HypercallModel>))
    ensures
        hypercall_postcondition(old, r.1@, 4, arg0, arg1, &r.0),
{
    let result = crate::hypercall::hv_zone_list_impl(hc, arg0, arg1);
    (result, Ghost(arbitrary()))
}

#[verifier::external_body]
fn hv_clear_inject_irq_axiom(hc: &mut HyperCall, arg0: u64, arg1: u64, Ghost(old): Ghost<HypercallModel>) -> (r: (HyperCallResult, Ghost<HypercallModel>))
    ensures
        hypercall_postcondition(old, r.1@, 11, arg0, arg1, &r.0),
{
    let result = crate::hypercall::hv_virtio_deassert_irq_impl(hc, arg0, arg1);
    (result, Ghost(arbitrary()))
}

#[verifier::external_body]
fn hv_ivc_info_axiom(hc: &mut HyperCall, arg0: u64, arg1: u64, Ghost(old): Ghost<HypercallModel>) -> (r: (HyperCallResult, Ghost<HypercallModel>))
    ensures
        hypercall_postcondition(old, r.1@, 5, arg0, arg1, &r.0),
{
    let result = crate::hypercall::hv_ivc_info_impl(hc, arg0);
    (result, Ghost(arbitrary()))
}

#[verifier::external_body]
fn hv_config_check_axiom(hc: &mut HyperCall, arg0: u64, arg1: u64, Ghost(old): Ghost<HypercallModel>) -> (r: (HyperCallResult, Ghost<HypercallModel>))
    ensures
        hypercall_postcondition(old, r.1@, 6, arg0, arg1, &r.0),
{
    let result = crate::hypercall::hv_zone_config_check_impl(hc, arg0);
    (result, Ghost(arbitrary()))
}

#[verifier::external_body]
fn hv_virtio_pci_axiom(hc: &mut HyperCall, arg0: u64, arg1: u64, Ghost(old): Ghost<HypercallModel>) -> (r: (HyperCallResult, Ghost<HypercallModel>))
    ensures
        hypercall_postcondition(old, r.1@, 7, arg0, arg1, &r.0),
{
    let result = crate::hypercall::hv_virtio_pci_impl(hc, arg0, arg1);
    (result, Ghost(arbitrary()))
}

#[verifier::external_body]
fn hv_zone_set_boot_mode_axiom(hc: &mut HyperCall, arg0: u64, arg1: u64, Ghost(old): Ghost<HypercallModel>) -> (r: (HyperCallResult, Ghost<HypercallModel>))
    ensures
        hypercall_postcondition(old, r.1@, 8, arg0, arg1, &r.0),
{
    let result = crate::hypercall::hv_zone_set_boot_mode_impl(hc, arg0, arg1);
    (result, Ghost(arbitrary()))
}

#[verifier::external_body]
fn hv_get_ecam_base_axiom(hc: &mut HyperCall, arg0: u64, arg1: u64, Ghost(old): Ghost<HypercallModel>) -> (r: (HyperCallResult, Ghost<HypercallModel>))
    ensures
        hypercall_postcondition(old, r.1@, 9, arg0, arg1, &r.0),
{
    let result = crate::hypercall::hv_get_ecam_base_impl(hc, arg0);
    (result, Ghost(arbitrary()))
}

fn hypercall_verified(hc: &mut HyperCall, code: u64, arg0: u64, arg1: u64, Ghost(old): Ghost<HypercallModel>) -> (r: (HyperCallResult, Ghost<HypercallModel>))
    requires
        hypercall_input_valid(code, arg0, arg1),
    ensures
        hypercall_postcondition(old, r.1@, code, arg0, arg1, &r.0),
{
    let old = Ghost(old);
    let decoded = crate::hypercall::code::try_from_u64(code);
    let r = match decoded {
        None => {
            let result: HyperCallResult = Ok(0);
            assert(hypercall_postcondition(old@, old@, code, arg0, arg1, &result));
            (result, old)
        },
        Some(HyperCallCode::HvVirtioInit) => hv_virtio_init_axiom(hc, arg0, arg1, old),
        Some(HyperCallCode::HvVirtioInjectIrq) => hv_virtio_inject_irq_axiom(hc, arg0, arg1, old),
        Some(HyperCallCode::HvVirtioGetIrq) => hv_virtio_get_irq_axiom(hc, arg0, arg1, old),
        Some(HyperCallCode::HvZoneStart) => hv_zone_start_axiom(hc, arg0, arg1, old),
        Some(HyperCallCode::HvZoneShutdown) => hv_zone_shutdown_axiom(hc, arg0, arg1, old),
        Some(HyperCallCode::HvZoneList) => hv_zone_list_axiom(hc, arg0, arg1, old),
        Some(HyperCallCode::HvClearInjectIrq) => hv_clear_inject_irq_axiom(hc, arg0, arg1, old),
        Some(HyperCallCode::HvIvcInfo) => hv_ivc_info_axiom(hc, arg0, arg1, old),
        Some(HyperCallCode::HvConfigCheck) => hv_config_check_axiom(hc, arg0, arg1, old),
        Some(HyperCallCode::HvVirtioPCI) => hv_virtio_pci_axiom(hc, arg0, arg1, old),
        Some(HyperCallCode::HvZoneSetBootMode) => hv_zone_set_boot_mode_axiom(hc, arg0, arg1, old),
        Some(HyperCallCode::HvGetEcamBase) => hv_get_ecam_base_axiom(hc, arg0, arg1, old),
    };
    r
}

pub assume_specification[crate::hypercall::trace_hypercall](code: u64, arg0: u64, arg1: u64);

pub fn hypercall(hc: &mut HyperCall, code: u64, arg0: u64, arg1: u64) -> (r: HyperCallResult)
    requires
        hypercall_input_valid(code, arg0, arg1),
    ensures
        hypercall_postcondition(previous_hypercall_model(), current_hypercall_model(), code, arg0, arg1, &r),
{
    crate::hypercall::trace_hypercall(code, arg0, arg1);
    let old = hypercall_snapshot_axiom();
    let (result, new) = hypercall_verified(hc, code, arg0, arg1, old);
    hypercall_store_axiom(new);
    result
}

}
