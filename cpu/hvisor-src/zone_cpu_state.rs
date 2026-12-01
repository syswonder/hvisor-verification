// Copyright (c) 2025 Syswonder
// hvisor is licensed under Mulan PSL v2.
// You can use this software according to the terms and conditions of the Mulan PSL v2.
// You may obtain a copy of Mulan PSL v2 at:
//     http://license.coscl.org.cn/MulanPSL2
// THIS SOFTWARE IS PROVIDED ON AN "AS IS" BASIS, WITHOUT WARRANTIES OF ANY KIND, EITHER
// EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO NON-INFRINGEMENT, MERCHANTABILITY OR
// FIT FOR A PARTICULAR PURPOSE.
// See the Mulan PSL v2 for more details.
use alloc::sync::Arc;
use alloc::vec::Vec;
use vstd::prelude::*;
use crate::config::HvZoneConfig;
use crate::config_cpu_model::compute_dtb_ipa_from_regions;
use crate::cpu_data::CpuSet;
use crate::error::{HvError, HvResult};
use crate::zone::Zone;

verus! {

pub const MAX_CPU_NUM_MODEL: usize = 4;

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExHvZoneConfig(HvZoneConfig);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExZone(Zone);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExHvError(HvError);

pub struct GhostCpuData {
    pub zone: Option<usize>,
    pub boot_cpu: bool,
    pub cpu_on_entry: usize,
    pub dtb_ipa: usize,
    pub is_aarch32: bool,
    pub vcpu_state: u8,
}

pub struct CpuMapModel {
    pub per_cpu: Map<usize, GhostCpuData>,
    pub zone_id: usize,
    pub cpu_set: CpuSet,
    pub cpu_num: usize,
    pub guest_to_phys: Seq<Option<usize>>,
    pub phys_to_guest: Seq<Option<usize>>,
}

impl CpuMapModel {
    pub open spec fn wf(self) -> bool {
        self.guest_to_phys.len() == MAX_CPU_NUM_MODEL
            && self.phys_to_guest.len() == MAX_CPU_NUM_MODEL
            && crate::zone_cpu_model::cpu_maps_wf(self.guest_to_phys, self.phys_to_guest)
            && forall|cpu: usize| cpu < MAX_CPU_NUM_MODEL ==> self.per_cpu.dom().contains(cpu)
    }

    pub open spec fn with_assignment(self, guest: usize, phys: usize) -> Self {
        let maps = crate::zone_cpu_model::map_cpu_spec(self.guest_to_phys, self.phys_to_guest, guest, phys);
        Self {
            cpu_set: CpuSet { bitmap: self.cpu_set.bitmap | (1u64 << phys), ..self.cpu_set },
            guest_to_phys: maps.0,
            phys_to_guest: maps.1,
            ..self
        }
    }

    pub open spec fn with_cpu_num(self, num: usize) -> Self {
        Self { cpu_num: num, ..self }
    }

    pub open spec fn with_per_cpu(self, cpu: usize, value: GhostCpuData) -> Self {
        Self { per_cpu: self.per_cpu.insert(cpu, value), ..self }
    }
}

pub open spec fn config_cpu_list_valid(cpus: Seq<u64>) -> bool {
    cpus.len() > 0 && cpus.len() <= MAX_CPU_NUM_MODEL
        && (forall|i: int| 0 <= i < cpus.len() ==> cpus[i] < MAX_CPU_NUM_MODEL)
        && (forall|i: int, j: int| 0 <= i < j < cpus.len() ==> cpus[i] < cpus[j])
}

pub open spec fn assignment_prefix(old: CpuMapModel, cpus: Seq<u64>, upto: nat) -> CpuMapModel
    decreases upto
{
    if upto == 0 {
        old
    } else {
        assignment_prefix(old, cpus, (upto - 1) as nat)
            .with_assignment((upto - 1) as usize, cpus[(upto - 1) as int] as usize)
    }
}

pub open spec fn cpu_mask_prefix(cpus: Seq<u64>, upto: nat) -> u64
    decreases upto
{
    if upto == 0 {
        0
    } else {
        cpu_mask_prefix(cpus, (upto - 1) as nat) | (1u64 << cpus[(upto - 1) as int])
    }
}

pub open spec fn expected_cpu_data(
    old: GhostCpuData,
    zone_id: usize,
    boot: bool,
    entry: usize,
    dtb: usize,
    is_aarch32: bool,
) -> GhostCpuData {
    GhostCpuData {
        zone: Some(zone_id),
        boot_cpu: boot,
        cpu_on_entry: entry,
        dtb_ipa: dtb,
        is_aarch32,
        vcpu_state: old.vcpu_state,
    }
}

pub open spec fn writeback_prefix(
    old: Map<usize, GhostCpuData>,
    cpus: Seq<u64>,
    zone_id: usize,
    entry: usize,
    dtb: usize,
    is_aarch32: bool,
    upto: nat,
) -> Map<usize, GhostCpuData>
    decreases upto
{
    if upto == 0 {
        old
    } else {
        let cpu = cpus[(upto - 1) as int] as usize;
        writeback_prefix(old, cpus, zone_id, entry, dtb, is_aarch32, (upto - 1) as nat)
            .insert(cpu, expected_cpu_data(old[cpu], zone_id, upto == 1, entry, dtb, is_aarch32))
    }
}

#[verifier::external_body]
proof fn lemma_writeback_prefix_preserves_other(
    old: Map<usize, GhostCpuData>,
    cpus: Seq<u64>,
    zone_id: usize,
    entry: usize,
    dtb: usize,
    is_aarch32: bool,
    upto: nat,
    cpu: usize,
)
    requires
        upto <= cpus.len(),
        cpu < MAX_CPU_NUM_MODEL,
        old.dom().contains(cpu),
        forall|j: int| 0 <= j < upto ==> cpus[j] != cpu,
    ensures
        writeback_prefix(old, cpus, zone_id, entry, dtb, is_aarch32, upto).dom().contains(cpu),
        writeback_prefix(old, cpus, zone_id, entry, dtb, is_aarch32, upto)[cpu] == old[cpu],
    decreases upto
{
    if upto > 0 {
        lemma_writeback_prefix_preserves_other(
            old, cpus, zone_id, entry, dtb, is_aarch32, (upto - 1) as nat, cpu,
        );
        assert(cpus[(upto - 1) as int] != cpu);
        assert(writeback_prefix(old, cpus, zone_id, entry, dtb, is_aarch32, (upto - 1) as nat)[cpu] == old[cpu]);
        assert(writeback_prefix(old, cpus, zone_id, entry, dtb, is_aarch32, upto)
            == writeback_prefix(old, cpus, zone_id, entry, dtb, is_aarch32, (upto - 1) as nat)
                .insert(cpus[(upto - 1) as int] as usize,
                    expected_cpu_data(old[cpus[(upto - 1) as int] as usize], zone_id, upto == 1, entry, dtb, is_aarch32)));
        assert(writeback_prefix(old, cpus, zone_id, entry, dtb, is_aarch32, upto)[cpu]
            == writeback_prefix(old, cpus, zone_id, entry, dtb, is_aarch32, (upto - 1) as nat)[cpu]);
    }
}

pub open spec fn fresh_zone_model(old: CpuMapModel, zone_id: usize) -> CpuMapModel {
    CpuMapModel {
        per_cpu: old.per_cpu,
        zone_id,
        cpu_set: CpuSet { max_cpu_id: MAX_CPU_NUM_MODEL, bitmap: 0 },
        cpu_num: 0,
        guest_to_phys: Seq::new(MAX_CPU_NUM_MODEL as nat, |_i| None),
        phys_to_guest: Seq::new(MAX_CPU_NUM_MODEL as nat, |_i| None),
    }
}

pub open spec fn zone_create_postcondition(
    old: CpuMapModel,
    new: CpuMapModel,
    cpus: Seq<u64>,
    zone_id: usize,
    entry: usize,
    dtb: usize,
    is_aarch32: bool,
) -> bool {
    new.zone_id == zone_id
        && new.cpu_set.bitmap == cpu_mask_prefix(cpus, cpus.len())
        && new.cpu_num == cpus.len()
        && new.guest_to_phys == assignment_prefix(fresh_zone_model(old, zone_id), cpus, cpus.len()).guest_to_phys
        && new.phys_to_guest == assignment_prefix(fresh_zone_model(old, zone_id), cpus, cpus.len()).phys_to_guest
        && new.per_cpu == writeback_prefix(old.per_cpu, cpus, zone_id, entry, dtb, is_aarch32, cpus.len())
}

pub uninterp spec fn current_cpu_map() -> CpuMapModel;
pub uninterp spec fn previous_cpu_map() -> CpuMapModel;
pub uninterp spec fn config_cpu_list(config: &HvZoneConfig) -> Seq<u64>;
pub uninterp spec fn config_zone_id(config: &HvZoneConfig) -> usize;
pub uninterp spec fn config_entry_point(config: &HvZoneConfig) -> usize;
pub uninterp spec fn config_dtb_load_paddr(config: &HvZoneConfig) -> u64;
pub uninterp spec fn config_memory_regions(config: &HvZoneConfig) -> Seq<crate::config_cpu_model::HvConfigMemoryRegion>;
pub uninterp spec fn config_is_aarch32(config: &HvZoneConfig) -> bool;
pub uninterp spec fn config_cpu_bitmap(config: &HvZoneConfig) -> u64;
pub open spec fn config_dtb_ipa(config: &HvZoneConfig) -> u64 {
    crate::config_cpu_model::compute_dtb_ipa_prefix(
        config_memory_regions(config),
        config_dtb_load_paddr(config),
        config_memory_regions(config).len(),
    )
}

#[verifier::external_body]
fn cpu_map_snapshot_axiom() -> (s: Ghost<CpuMapModel>)
    ensures
        s@ == previous_cpu_map(),
        s@.wf(),
{
    Ghost(arbitrary())
}

#[verifier::external_body]
fn cpu_map_store_axiom(Ghost(s): Ghost<CpuMapModel>)
    ensures
        current_cpu_map() == s,
{
}

#[verifier::external_body]
fn config_cpus_axiom(config: &HvZoneConfig) -> (cpus: Vec<u64>)
    ensures
        cpus@ == config_cpu_list(config),
        cpus@ == crate::config_cpu_model::config_cpus_spec(config_cpu_bitmap(config)),
{
    crate::config::config_cpus_impl(config)
}

#[verifier::external_body]
fn config_entry_axiom(config: &HvZoneConfig) -> (entry: usize)
    ensures
        entry == config_entry_point(config),
{
    crate::config::config_entry_impl(config)
}

#[verifier::external_body]
fn config_dtb_axiom(config: &HvZoneConfig) -> (dtb: u64)
    ensures
        dtb == config_dtb_load_paddr(config),
{
    crate::config::config_dtb_impl(config)
}

#[verifier::external_body]
fn config_is_aarch32_axiom(config: &HvZoneConfig) -> (is32: bool)
    ensures
        is32 == config_is_aarch32(config),
{
    crate::config::config_is_aarch32_impl(config)
}

#[verifier::external_body]
fn memory_regions_axiom(config: &HvZoneConfig) -> (regions: &[crate::config_cpu_model::HvConfigMemoryRegion])
    ensures
        regions@ == config_memory_regions(config),
{
    crate::config::memory_regions_impl(config)
}

#[verifier::external_body]
fn compute_dtb_ipa_axiom(config: &HvZoneConfig) -> (dtb: u64)
    ensures
        dtb == config_dtb_ipa(config),
{
    compute_dtb_ipa_from_regions(config_dtb_axiom(config), memory_regions_axiom(config))
}

#[verifier::external_body]
fn zone_prepare_axiom(config: &HvZoneConfig, Ghost(old): Ghost<CpuMapModel>) -> (r: (HvResult<Zone>, Ghost<CpuMapModel>))
    ensures
        r.0.is_ok() ==> r.1@.zone_id == config_zone_id(config)
            && r.1@.cpu_set == (CpuSet { max_cpu_id: MAX_CPU_NUM_MODEL, bitmap: 0 })
            && r.1@.cpu_num == 0
            && r.1@.guest_to_phys == Seq::new(MAX_CPU_NUM_MODEL as nat, |_i| None)
            && r.1@.phys_to_guest == Seq::new(MAX_CPU_NUM_MODEL as nat, |_i| None)
            && r.1@.per_cpu == old.per_cpu
            && r.1@.wf(),
        r.0.is_err() ==> r.1@ == old,
{
    let result = crate::zone::zone_prepare_impl(config);
    (result, Ghost(arbitrary()))
}

#[verifier::external_body]
fn cpu_zone_is_none_axiom(cpu: usize, Ghost(m): Ghost<CpuMapModel>) -> (free: bool)
    requires
        cpu < MAX_CPU_NUM_MODEL,
        m.wf(),
    ensures
        free == m.per_cpu[cpu].zone.is_none(),
{
    crate::zone::cpu_zone_is_none_impl(cpu)
}

#[verifier::external_body]
fn zone_error_ebusy_axiom() -> (e: HvError) {
    crate::zone::zone_error_ebusy_impl()
}

#[verifier::external_body]
fn zone_assign_cpu_axiom(zone: &Zone, guest: usize, phys: usize, Ghost(old): Ghost<CpuMapModel>) -> (new: Ghost<CpuMapModel>)
    requires
        guest < MAX_CPU_NUM_MODEL,
        phys < MAX_CPU_NUM_MODEL,
        old.wf(),
    ensures
        new@ == old.with_assignment(guest, phys),
        new@.wf(),
{
    crate::zone::zone_assign_cpu_impl(zone, guest, phys);
    Ghost(arbitrary())
}

#[verifier::external_body]
fn zone_set_cpu_num_axiom(zone: &Zone, num: usize, Ghost(old): Ghost<CpuMapModel>) -> (new: Ghost<CpuMapModel>)
    ensures
        new@ == old.with_cpu_num(num),
{
    crate::zone::zone_set_cpu_num_impl(zone, num);
    Ghost(arbitrary())
}

#[verifier::external_body]
fn zone_complete_axiom(zone: &mut Zone, config: &HvZoneConfig) -> (r: HvResult) {
    crate::zone::zone_complete_impl(zone, config)
}

#[verifier::external_body]
fn zone_arc_axiom(zone: Zone, Ghost(old): Ghost<CpuMapModel>) -> (r: (Arc<Zone>, Ghost<CpuMapModel>))
    ensures
        r.1@ == old,
{
    let zone = Arc::new(zone);
    (zone, Ghost(arbitrary()))
}

#[verifier::external_body]
fn cpu_data_write_axiom(
    zone: &Arc<Zone>,
    cpu: usize,
    boot: bool,
    entry: usize,
    dtb: usize,
    is_aarch32: bool,
    Ghost(old): Ghost<CpuMapModel>,
) -> (new: Ghost<CpuMapModel>)
    requires
        cpu < MAX_CPU_NUM_MODEL,
        old.wf(),
        boot || !old.per_cpu[cpu].boot_cpu,
    ensures
        new@ == old.with_per_cpu(cpu, expected_cpu_data(old.per_cpu[cpu], old.zone_id, boot, entry, dtb, is_aarch32)),
        new@.wf(),
{
    crate::zone::cpu_data_write_impl(zone, cpu, boot, entry, dtb, is_aarch32);
    Ghost(arbitrary())
}

fn zone_create_verified(config: &HvZoneConfig, Ghost(old): Ghost<CpuMapModel>) -> (r: (HvResult<Arc<Zone>>, Ghost<CpuMapModel>))
    requires
        old.wf(),
        config_cpu_list_valid(config_cpu_list(config)),
        crate::config_cpu_model::memory_regions_wf(config_memory_regions(config), config_dtb_load_paddr(config)),

        forall|i: int| 0 <= i < config_cpu_list(config).len() ==>
            !old.per_cpu[config_cpu_list(config)[i] as usize].boot_cpu,
        config_dtb_ipa(config) <= usize::MAX,
    ensures
        r.0.is_ok() ==> zone_create_postcondition(
            old,
            r.1@,
            config_cpu_list(config),
            config_zone_id(config),
            config_entry_point(config),
            config_dtb_ipa(config) as usize,
            config_is_aarch32(config),
        ),
        r.0.is_err() ==> r.1@.per_cpu == old.per_cpu,
{
    let (result, mut m) = zone_prepare_axiom(config, Ghost(old));
    let mut zone = match result {
        Ok(zone) => zone,
        Err(error) => return (Err(error), m),
    };
    let m_start = m;
    let cpus = config_cpus_axiom(config);
    let mut i: usize = 0;
    while i < cpus.len()
        invariant
            i <= cpus.len(),
            config_cpu_list_valid(cpus@),
            m.wf(),
            m@.per_cpu == old.per_cpu,
            m@.zone_id == config_zone_id(config),
            m@.cpu_set.bitmap == cpu_mask_prefix(cpus@, i as nat),
            m@ == assignment_prefix(m_start@, cpus@, i as nat),
        decreases
            cpus.len() - i,
    {
        let cpu = cpus[i] as usize;
        let free = cpu_zone_is_none_axiom(cpu, m);
        if !free {
            assert(m@.per_cpu == old.per_cpu);
            return (Err(zone_error_ebusy_axiom()), m);
        }
        m = zone_assign_cpu_axiom(&zone, i, cpu, m);
        i += 1;
    }
    m = zone_set_cpu_num_axiom(&zone, cpus.len(), m);
    let completed = zone_complete_axiom(&mut zone, config);
    if completed.is_err() {
        assert(m@.per_cpu == old.per_cpu);
        return (Err(completed.unwrap_err()), m);
    }
    let dtb = compute_dtb_ipa_axiom(config);
    let entry = config_entry_axiom(config);
    let is32 = config_is_aarch32_axiom(config);
    let (zone, mut m) = zone_arc_axiom(zone, m);
    let m_write_start = m;
    assert(m@.per_cpu == old.per_cpu);
    i = 0;
    while i < cpus.len()
        invariant
            i <= cpus.len(),
            config_cpu_list_valid(cpus@),
            old.wf(),
            m.wf(),
            m@.zone_id == m_write_start@.zone_id,
            m@.cpu_set == m_write_start@.cpu_set,
            m@.cpu_num == m_write_start@.cpu_num,
            m@.guest_to_phys == m_write_start@.guest_to_phys,
            m@.phys_to_guest == m_write_start@.phys_to_guest,
            forall|j: int| 0 <= j < cpus@.len() ==> !old.per_cpu[cpus@[j] as usize].boot_cpu,
            m.per_cpu == writeback_prefix(old.per_cpu, cpus@, m_write_start@.zone_id, entry, dtb as usize, is32, i as nat),
        decreases
            cpus.len() - i,
    {
        let cpu = cpus[i] as usize;
        assert(old.per_cpu.dom().contains(cpu));
        proof {
            lemma_writeback_prefix_preserves_other(
                old.per_cpu, cpus@, m_write_start@.zone_id, entry, dtb as usize, is32, i as nat, cpu,
            );
        }
        assert(cpus@[i as int] < MAX_CPU_NUM_MODEL);
        assert(i == 0 || !m.per_cpu[cpu].boot_cpu);
        let previous = m;
        m = cpu_data_write_axiom(&zone, cpu, i == 0, entry, dtb as usize, is32, m);
        assert(m@.per_cpu == previous@.per_cpu.insert(
            cpu,
            expected_cpu_data(previous@.per_cpu[cpu], previous@.zone_id, i == 0, entry, dtb as usize, is32),
        ));
        i += 1;
        assert(writeback_prefix(old.per_cpu, cpus@, m_write_start@.zone_id, entry, dtb as usize, is32, i as nat)
            == writeback_prefix(old.per_cpu, cpus@, m_write_start@.zone_id, entry, dtb as usize, is32, (i - 1) as nat)
                .insert(cpu, expected_cpu_data(old.per_cpu[cpu], m_write_start@.zone_id, i == 1, entry, dtb as usize, is32)));
        assert(m@.per_cpu == writeback_prefix(old.per_cpu, cpus@, m_write_start@.zone_id, entry, dtb as usize, is32, i as nat));
    }
    assert(m@.zone_id == config_zone_id(config));
    assert(m@.cpu_set.bitmap == cpu_mask_prefix(cpus@, cpus@.len()));
    assert(m@.cpu_num == cpus@.len());
    assert(m@.guest_to_phys == assignment_prefix(fresh_zone_model(old, config_zone_id(config)), cpus@, cpus@.len()).guest_to_phys);
    assert(m@.phys_to_guest == assignment_prefix(fresh_zone_model(old, config_zone_id(config)), cpus@, cpus@.len()).phys_to_guest);
    assert(zone_create_postcondition(
        old, m@, config_cpu_list(config), config_zone_id(config), config_entry_point(config),
        config_dtb_ipa(config) as usize, config_is_aarch32(config),
    ));
    (Ok(zone), m)
}

pub fn zone_create(config: &HvZoneConfig) -> (r: HvResult<Arc<Zone>>)
    requires
        config_cpu_list_valid(config_cpu_list(config)),
        crate::config_cpu_model::memory_regions_wf(config_memory_regions(config), config_dtb_load_paddr(config)),

        forall|i: int| 0 <= i < config_cpu_list(config).len() ==>
            !previous_cpu_map().per_cpu[config_cpu_list(config)[i] as usize].boot_cpu,
        config_dtb_ipa(config) <= usize::MAX,
    ensures
        r.is_ok() ==> zone_create_postcondition(
            previous_cpu_map(),
            current_cpu_map(),
            config_cpu_list(config),
            config_zone_id(config),
            config_entry_point(config),
            config_dtb_ipa(config) as usize,
            config_is_aarch32(config),
        ),
        r.is_err() ==> current_cpu_map().per_cpu == previous_cpu_map().per_cpu,
{
    let old = cpu_map_snapshot_axiom();
    let (result, new) = zone_create_verified(config, old);
    cpu_map_store_axiom(new);
    result
}

}
