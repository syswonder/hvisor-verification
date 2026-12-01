// Copyright (c) 2025 Syswonder
// hvisor is licensed under Mulan PSL v2.
// You can use this software according to the terms and conditions of the Mulan PSL v2.
// You may obtain a copy of Mulan PSL v2 at:
//     http://license.coscl.org.cn/MulanPSL2
// THIS SOFTWARE IS PROVIDED ON AN "AS IS" BASIS, WITHOUT WARRANTIES OF ANY KIND, EITHER
// EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO NON-INFRINGEMENT, MERCHANTABILITY OR
// FIT FOR A PARTICULAR PURPOSE.
// See the Mulan PSL v2 for more details.
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

#[repr(C)]
#[derive(Debug, Clone, Copy)]
pub struct HvConfigMemoryRegion {
    pub mem_type: u32,
    pub physical_start: u64,
    pub virtual_start: u64,
    pub size: u64,
}

pub open spec fn memory_region_contains(region: HvConfigMemoryRegion, dtb: u64) -> bool {
    region.physical_start <= dtb && dtb < region.physical_start + region.size
}

pub open spec fn memory_regions_wf(regions: Seq<HvConfigMemoryRegion>, dtb: u64) -> bool {
    forall|i: int| 0 <= i < regions.len() ==>
        regions[i].physical_start + regions[i].size <= u64::MAX
        && (memory_region_contains(regions[i], dtb) ==>
            regions[i].virtual_start + dtb - regions[i].physical_start <= u64::MAX)
}

pub open spec fn compute_dtb_ipa_prefix(regions: Seq<HvConfigMemoryRegion>, dtb: u64, upto: nat) -> u64
    decreases upto
{
    if upto == 0 {
        u64::MAX
    } else {
        let previous = compute_dtb_ipa_prefix(regions, dtb, (upto - 1) as nat);
        let region = regions[(upto - 1) as int];
        if memory_region_contains(region, dtb) {
            (region.virtual_start + dtb - region.physical_start) as u64
        } else {
            previous
        }
    }
}

pub fn compute_dtb_ipa_from_regions(dtb: u64, regions: &[HvConfigMemoryRegion]) -> (r: u64)
    requires
        memory_regions_wf(regions@, dtb),
    ensures
        r == compute_dtb_ipa_prefix(regions@, dtb, regions@.len()),
{
    let mut result = u64::MAX;
    let mut i: usize = 0;
    while i < regions.len()
        invariant
            i <= regions.len(),
            memory_regions_wf(regions@, dtb),
            result == compute_dtb_ipa_prefix(regions@, dtb, i as nat),
        decreases
            regions.len() - i,
    {
        let region = regions[i];
        if region.physical_start <= dtb && region.physical_start + region.size > dtb {
            assert(region.physical_start + region.size <= u64::MAX);
            let offset = dtb - region.physical_start;
            assert(region.virtual_start + offset <= u64::MAX);
            result = region.virtual_start + offset;
        }
        i += 1;
    }
    result
}

pub open spec fn config_cpus_prefix(bitmap: u64, upto: nat) -> Seq<u64>
    decreases upto
{
    if upto == 0 {
        Seq::empty()
    } else {
        let previous = config_cpus_prefix(bitmap, (upto - 1) as nat);
        if (bitmap >> ((upto - 1) as u64)) & 1 == 1 {
            previous.push((upto - 1) as u64)
        } else {
            previous
        }
    }
}

pub open spec fn config_cpus_spec(bitmap: u64) -> Seq<u64> {
    config_cpus_prefix(bitmap, 64)
}

pub fn config_cpus_from_bitmap(bitmap: u64) -> (r: Vec<u64>)
    ensures
        r@ == config_cpus_spec(bitmap),
        forall|i: int| 0 <= i < r.len() ==> r[i] < 64 && (bitmap >> r[i]) & 1 == 1,
        forall|i: int, j: int| 0 <= i < j < r.len() ==> r[i] < r[j],
        forall|i: int, j: int| 0 <= i < r.len() && 0 <= j < r.len() && r[i] == r[j] ==> i == j,
{
    let mut v = Vec::new();
    let mut i: u64 = 0;
    while i < 64
        invariant
            i <= 64,
            v@ == config_cpus_prefix(bitmap, i as nat),
            forall|j: int| 0 <= j < v.len() ==> v[j] < i && (bitmap >> v[j]) & 1 == 1,
            forall|j: int, k: int| 0 <= j < k < v.len() ==> v[j] < v[k],
        decreases
            64 - i,
    {
        if (bitmap >> i) & 1 == 1 {
            v.push(i);
        }
        i += 1;
    }
    v
}

}
