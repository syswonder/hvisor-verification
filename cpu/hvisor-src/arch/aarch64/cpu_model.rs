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

verus! {

pub const MPIDR_MASK: u64 = 0xff00ffffff;

#[repr(C)]
#[derive(Debug)]
pub struct GeneralRegisters {
    pub exit_reason: u64,
    pub usr: [u64; 31],
}

impl GeneralRegisters {
    pub fn clear(&mut self)
        ensures
            final(self).exit_reason == 0,
            forall|i: int| 0 <= i < 31 ==> final(self).usr[i] == 0,
    {
        self.exit_reason = 0;
        let mut i: usize = 0;
        while i < 31
            invariant
                i <= 31,
                self.exit_reason == 0,
                forall|j: int| 0 <= j < i ==> self.usr[j] == 0,
            decreases
                31 - i,
        {
            self.usr[i] = 0;
            i += 1;
        }
    }
}

#[repr(C)]
#[derive(Debug)]
pub struct ArchCpu {
    pub cpuid: usize,
    pub is_aarch32: bool,
}

impl ArchCpu {
    pub fn new(cpuid: usize) -> (r: Self)
        ensures
            r.cpuid == cpuid,
            !r.is_aarch32,
    {
        Self {
            cpuid,
            is_aarch32: false,
        }
    }
}

pub fn mpidr_to_cpuid_from_table(mpidr: u64, table: &[u64]) -> (r: Option<u64>)
    ensures
        r.is_some() ==> r.unwrap() < table.len(),
        r.is_some() ==> table@[r.unwrap() as int] == mpidr & MPIDR_MASK,
        r.is_some() ==> forall|i: int| 0 <= i < r.unwrap() ==> table[i] != mpidr & MPIDR_MASK,
        r.is_none() ==> forall|i: int| 0 <= i < table.len() ==> table[i] != mpidr & MPIDR_MASK,
{
    let mut i: usize = 0;
    while i < table.len()
        invariant
            i <= table.len(),
            forall|j: int| 0 <= j < i ==> table[j] != mpidr & MPIDR_MASK,
        decreases
            table.len() - i,
    {
        if table[i] == mpidr & MPIDR_MASK {
            assert(table@[i as int] == mpidr & MPIDR_MASK);
            assert(forall|j: int| 0 <= j < i as u64 ==> table[j] != mpidr & MPIDR_MASK);
            return Some(i as u64);
        }
        i += 1;
    }
    None
}

pub fn cpuid_to_mpidr_affinity_from_table(cpuid: u64, table: &[u64]) -> (r: (u64, u64, u64, u64))
    requires
        cpuid < table.len(),
    ensures
        r.0 == (table@[cpuid as int] >> 32) & 0xff,
        r.1 == (table@[cpuid as int] >> 16) & 0xff,
        r.2 == (table@[cpuid as int] >> 8) & 0xff,
        r.3 == table@[cpuid as int] & 0xff,
{
    let mpidr = table[cpuid as usize];
    let aff3 = (mpidr >> 32) & 0xff;
    let aff2 = (mpidr >> 16) & 0xff;
    let aff1 = (mpidr >> 8) & 0xff;
    let aff0 = mpidr & 0xff;
    (aff3, aff2, aff1, aff0)
}

pub open spec fn hcr_el2_aarch64_value() -> u64 {
    (1u64 << 31) | (1u64 << 19) | 1 | (1u64 << 4) | (1u64 << 3) | (1u64 << 41) | (1u64 << 40)
}

pub open spec fn hcr_el2_aarch32_value() -> u64 {
    (1u64 << 19) | 1 | (1u64 << 4) | (1u64 << 3)
}

pub fn hcr_aarch64() -> (r: u64)
    ensures
        r == hcr_el2_aarch64_value(),
        r & (1u64 << 31) != 0,
        r & (1u64 << 19) != 0,
        r & 1 != 0,
        r & (1u64 << 4) != 0,
        r & (1u64 << 3) != 0,
        r & (1u64 << 41) != 0,
        r & (1u64 << 40) != 0,
{
    let r = 0x300_8008_0019u64;
    assert(r == hcr_el2_aarch64_value()
        && r & (1u64 << 31) != 0 && r & (1u64 << 19) != 0 && r & 1 != 0
        && r & (1u64 << 4) != 0 && r & (1u64 << 3) != 0
        && r & (1u64 << 41) != 0 && r & (1u64 << 40) != 0) by(bit_vector)
        requires r == 0x300_8008_0019u64;
    r
}

pub fn hcr_aarch32() -> (r: u64)
    ensures
        r == hcr_el2_aarch32_value(),
        r & (1u64 << 31) == 0,
        r & (1u64 << 19) != 0,
        r & 1 != 0,
        r & (1u64 << 4) != 0,
        r & (1u64 << 3) != 0,
        r & (1u64 << 41) == 0,
        r & (1u64 << 40) == 0,
{
    let r = 0x0008_0019u64;
    assert(r == hcr_el2_aarch32_value()
        && r & (1u64 << 31) == 0 && r & (1u64 << 19) != 0 && r & 1 != 0
        && r & (1u64 << 4) != 0 && r & (1u64 << 3) != 0
        && r & (1u64 << 41) == 0 && r & (1u64 << 40) == 0) by(bit_vector)
        requires r == 0x0008_0019u64;
    r
}

pub fn spsr_aarch64_reset() -> (r: u64)
    ensures
        r == 0x3c5,
        r & 0xf == 5,
        r & (1u64 << 6) != 0,
        r & (1u64 << 7) != 0,
        r & (1u64 << 8) != 0,
        r & (1u64 << 9) != 0,
{
    assert(0x3c5u64 & 0xf == 5) by(bit_vector);
    assert(0x3c5u64 & (1u64 << 6) != 0) by(bit_vector);
    assert(0x3c5u64 & (1u64 << 7) != 0) by(bit_vector);
    assert(0x3c5u64 & (1u64 << 8) != 0) by(bit_vector);
    assert(0x3c5u64 & (1u64 << 9) != 0) by(bit_vector);
    0x3c5
}

pub fn spsr_aarch32_reset() -> (r: u64)
    ensures
        r == 0x1d3,
{
    0x1d3
}

pub fn sctlr_el1_reset() -> (r: u64)
    ensures
        r == (1u64 << 11) | (1u64 << 20) | (3u64 << 22) | (3u64 << 28),
{
    (1u64 << 11) | (1u64 << 20) | (3u64 << 22) | (3u64 << 28)
}

pub open spec fn vtcr_el2_value(parange: u64, parange_bits: usize, is_s2_pt_level3: bool) -> u64 {
    let sl0 = if is_s2_pt_level3 { 1u64 } else { 2u64 };
    let t0sz = if is_s2_pt_level3 { 25u64 } else { (64 - parange_bits) as u64 };
    (parange << 16)
        | (3u64 << 12)
        | (1u64 << 21)
        | (sl0 << 6)
        | (1u64 << 10)
        | (1u64 << 8)
        | t0sz
}

#[verifier::bit_vector]
proof fn lemma_vtcr_fields(parange: u64, sl0: u64, t0sz: u64, r: u64)
    requires
        parange <= 7,
        sl0 <= 3,
        t0sz <= 63,
        r == (parange << 16) | (3u64 << 12) | (1u64 << 21) | (sl0 << 6)
            | (1u64 << 10) | (1u64 << 8) | t0sz,
    ensures
        (r >> 16) & 0x7 == parange,
        (r >> 14) & 0x3 == 0,
        (r >> 12) & 0x3 == 3,
        (r >> 21) & 0x1 == 1,
        (r >> 6) & 0x3 == sl0,
        (r >> 10) & 0x3 == 1,
        (r >> 8) & 0x3 == 1,
        r & 0x3f == t0sz,
{}

pub fn vtcr_value(parange: u64, parange_bits: usize, is_s2_pt_level3: bool) -> (r: u64)
    requires
        parange <= 7,
        is_s2_pt_level3 || parange_bits <= 64,
        is_s2_pt_level3 || parange_bits >= 1,
    ensures
        r == vtcr_el2_value(parange, parange_bits, is_s2_pt_level3),
        (r >> 16) & 0x7 == parange,
        (r >> 14) & 0x3 == 0,
        (r >> 12) & 0x3 == 3,
        (r >> 21) & 0x1 == 1,
        (r >> 6) & 0x3 == if is_s2_pt_level3 { 1u64 } else { 2u64 },
        (r >> 10) & 0x3 == 1,
        (r >> 8) & 0x3 == 1,
        r & 0x3f == if is_s2_pt_level3 { 25u64 } else { (64 - parange_bits) as u64 },
{
    let sl0 = if is_s2_pt_level3 { 1u64 } else { 2u64 };
    let t0sz = if is_s2_pt_level3 { 25u64 } else { (64 - parange_bits) as u64 };
    let r = (parange << 16)
        | (3u64 << 12)
        | (1u64 << 21)
        | (sl0 << 6)
        | (1u64 << 10)
        | (1u64 << 8)
        | t0sz;
    proof {
        lemma_vtcr_fields(parange, sl0, t0sz, r);
    }
    r
}

}
