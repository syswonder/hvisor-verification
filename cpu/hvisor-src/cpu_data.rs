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
use alloc::sync::Arc;
use spin::Mutex;

use crate::arch::cpu::{store_cpu_pointer_to_reg, this_cpu_id, ArchCpu};
use crate::consts::{INVALID_ADDRESS, PER_CPU_ARRAY_PTR, PER_CPU_SIZE};
use crate::memory::addr::VirtAddr;
use crate::zone::Zone;
use crate::ENTERED_CPUS;
use core::fmt::{Debug, Formatter, Result};
use core::sync::atomic::{AtomicU8, Ordering};
use vstd::prelude::*;

#[repr(u8)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum VcpuState {

    Stopped = 0,

    Ready = 1,

    Running = 2,

    Blocked = 3,
}

impl VcpuState {
    fn from_raw(value: u8) -> Self {
        match value {
            0 => Self::Stopped,
            1 => Self::Ready,
            2 => Self::Running,
            3 => Self::Blocked,
            _ => panic!("invalid vcpu state {}", value),
        }
    }
}

#[repr(transparent)]
pub struct VcpuStateCell {
    state: AtomicU8,
}

impl VcpuStateCell {
    pub const fn new(state: VcpuState) -> Self {
        Self {
            state: AtomicU8::new(state as u8),
        }
    }

    pub fn load(&self) -> VcpuState {
        VcpuState::from_raw(self.state.load(Ordering::Acquire))
    }

    pub fn store(&self, state: VcpuState) {
        self.state.store(state as u8, Ordering::Release);
    }

    pub fn is_stopped(&self) -> bool {
        self.load() == VcpuState::Stopped
    }

    pub fn is_ready(&self) -> bool {
        self.load() == VcpuState::Ready
    }

    pub fn is_running(&self) -> bool {
        self.load() == VcpuState::Running
    }

    pub fn is_blocked(&self) -> bool {
        self.load() == VcpuState::Blocked
    }

    pub fn is_online(&self) -> bool {
        !self.is_stopped()
    }
}

impl Debug for VcpuStateCell {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        self.load().fmt(f)
    }
}

#[repr(C)]
pub struct PerCpu {
    pub id: usize,
    pub cpu_on_entry: usize,
    pub dtb_ipa: usize,
    pub vcpu_state: VcpuStateCell,
    pub arch_cpu: ArchCpu,
    pub zone: Option<Arc<Zone>>,
    pub ctrl_lock: Mutex<()>,
    pub boot_cpu: bool,

}

impl PerCpu {
    pub fn new<'a>(cpu_id: usize) -> &'static mut PerCpu {
        let arch_cpu = ArchCpu::new(cpu_id);
        let vaddr = PER_CPU_ARRAY_PTR as VirtAddr + arch_cpu.cpuid as usize * PER_CPU_SIZE;
        let ret = vaddr as *mut Self;
        unsafe {
            ret.write_volatile(PerCpu {
                id: arch_cpu.cpuid,
                cpu_on_entry: INVALID_ADDRESS,
                dtb_ipa: INVALID_ADDRESS,
                vcpu_state: VcpuStateCell::new(VcpuState::Stopped),
                arch_cpu,
                zone: None,
                ctrl_lock: Mutex::new(()),
                boot_cpu: false,
            })
        };
        unsafe {
            let pointer = &ret.as_mut().unwrap().arch_cpu as *const _ as usize;
            store_cpu_pointer_to_reg(pointer);
        }

        unsafe { ret.as_mut().unwrap() }
    }

    pub fn run_vm(&mut self) {
        if !self.boot_cpu {
            info!("CPU{}: Idling the CPU before starting VM...", self.id);
            self.arch_cpu.idle();
        }
        info!("CPU{}: Running the VM...", self.id);
        self.arch_cpu.run();
    }

    pub fn entered_cpus() -> u32 {
        ENTERED_CPUS.load(Ordering::Acquire)
    }

    pub fn activate_gpm(&self) {
        unsafe {
            self.zone.clone().unwrap().read().gpm().activate();
        }
    }
}

pub fn get_cpu_data<'a>(cpu_id: usize) -> &'a mut PerCpu {
    let cpu_data: usize = PER_CPU_ARRAY_PTR as VirtAddr + cpu_id as usize * PER_CPU_SIZE;
    unsafe { &mut *(cpu_data as *mut PerCpu) }
}

pub fn this_cpu_data<'a>() -> &'a mut PerCpu {

    get_cpu_data(this_cpu_id())
}

#[allow(unused)]
pub fn this_zone() -> Arc<Zone> {
    this_cpu_data().zone.clone().unwrap()
}

#[allow(unused)]
pub fn vcpu_suspend() {
    info!("cpu {} suspending...", this_cpu_data().id);
    this_cpu_data().vcpu_state.store(VcpuState::Blocked);
    loop {

        if !this_cpu_data().vcpu_state.is_blocked() {
            break;
        }
        core::hint::spin_loop();
    }

    this_cpu_data().vcpu_state.store(VcpuState::Running);
    info!("cpu {} resumed from suspend.", this_cpu_data().id);
}

#[allow(unused)]
pub fn wait_for_other_vcpus_suspend(cpu_set: CpuSet) {
    let this_cpu_id = this_cpu_id();
    for target_cpu_id in cpu_set.iter() {
        if target_cpu_id == this_cpu_id {
            continue;
        }
        loop {
            if get_cpu_data(target_cpu_id).vcpu_state.is_blocked() {
                break;
            }
            core::hint::spin_loop();
        }
    }
}

#[allow(unused)]
pub fn signal_other_vcpus_resume(cpu_set: CpuSet) {
    let this_cpu_id = this_cpu_id();
    for target_cpu_id in cpu_set.iter() {
        if target_cpu_id == this_cpu_id {
            continue;
        }
        get_cpu_data(target_cpu_id)
            .vcpu_state
            .store(VcpuState::Ready);
    }
}

verus! {

#[repr(C)]
#[derive(Copy, Clone, Debug)]
pub struct CpuSet {
    pub max_cpu_id: usize,
    pub bitmap: u64,
}

pub open spec fn cpu_in_set(set: CpuSet, id: usize) -> bool {
    id <= set.max_cpu_id && id < 64 && (set.bitmap & (1u64 << id)) != 0
}

#[verifier::bit_vector]
proof fn lemma_set_bit_preserves_other(old_bitmap: u64, id: usize, other: usize)
    requires
        id < 64,
        other < 64,
        other != id,
    ensures
        (((old_bitmap | (1u64 << id)) & (1u64 << other)) != 0) ==
            ((old_bitmap & (1u64 << other)) != 0),
{}

#[verifier::bit_vector]
proof fn lemma_clear_bit_preserves_other(old_bitmap: u64, id: usize, other: usize)
    requires
        id < 64,
        other < 64,
        other != id,
    ensures
        (((old_bitmap & !(1u64 << id)) & (1u64 << other)) != 0) ==
            ((old_bitmap & (1u64 << other)) != 0),
{}

#[verifier::bit_vector]
proof fn lemma_set_bit_present(old_bitmap: u64, id: usize)
    requires
        id < 64,
    ensures
        ((old_bitmap | (1u64 << id)) & (1u64 << id)) != 0,
{}

#[verifier::bit_vector]
proof fn lemma_clear_bit_absent(old_bitmap: u64, id: usize)
    requires
        id < 64,
    ensures
        ((old_bitmap & !(1u64 << id)) & (1u64 << id)) == 0,
{}

impl CpuSet {
    pub fn new(max_cpu_id: usize, bitmap: u64) -> (r: Self)
        ensures
            r.max_cpu_id == max_cpu_id,
            r.bitmap == bitmap,
    {
        Self { max_cpu_id, bitmap }
    }

    #[allow(unused)]
    pub fn set_bit(&mut self, id: usize)
        requires
            id <= old(self).max_cpu_id,
            id < 64,
        ensures
            final(self).max_cpu_id == old(self).max_cpu_id,
            final(self).bitmap == old(self).bitmap | (1u64 << id),
            cpu_in_set(*final(self), id),
            forall|other: usize| other != id ==>
                (cpu_in_set(*final(self), other) == cpu_in_set(*old(self), other)),
    {
        assert(id <= self.max_cpu_id);
        self.bitmap |= 1 << id;
        proof {
            lemma_set_bit_present(old(self).bitmap, id);
        }
        assert forall|other: usize| other != id implies
            cpu_in_set(*self, other) == cpu_in_set(*old(self), other) by {
            if other < 64 {
                lemma_set_bit_preserves_other(old(self).bitmap, id, other);
            }
        }
    }

    #[allow(unused)]
    pub fn clear_bit(&mut self, id: usize)
        requires
            id <= old(self).max_cpu_id,
            id < 64,
        ensures
            final(self).max_cpu_id == old(self).max_cpu_id,
            final(self).bitmap == old(self).bitmap & !(1u64 << id),
            !cpu_in_set(*final(self), id),
            forall|other: usize| other != id ==>
                (cpu_in_set(*final(self), other) == cpu_in_set(*old(self), other)),
    {
        assert(id <= self.max_cpu_id);
        self.bitmap &= !(1 << id);
        proof {
            lemma_clear_bit_absent(old(self).bitmap, id);
        }
        assert forall|other: usize| other != id implies
            cpu_in_set(*self, other) == cpu_in_set(*old(self), other) by {
            if other < 64 {
                lemma_clear_bit_preserves_other(old(self).bitmap, id, other);
            }
        }
    }

    pub fn contains_cpu(&self, id: usize) -> (r: bool)
        requires
            id < 64 || id > self.max_cpu_id,
        ensures
            r == cpu_in_set(*self, id),
    {
        id <= self.max_cpu_id && (self.bitmap & (1 << id)) != 0
    }

    #[allow(unused)]
    pub fn first_cpu(&self) -> (r: Option<usize>)
        requires
            self.max_cpu_id < 64,
        ensures
            r.is_some() ==> r.unwrap() <= self.max_cpu_id && cpu_in_set(*self, r.unwrap()),
            r.is_some() ==> forall|id: usize| id < r.unwrap() ==> !cpu_in_set(*self, id),
            r.is_none() ==> forall|id: usize| id <= self.max_cpu_id ==> !cpu_in_set(*self, id),
    {
        let mut i: usize = 0;
        while i <= self.max_cpu_id
            invariant
                self.max_cpu_id < 64,
                i <= self.max_cpu_id + 1,
                forall|id: usize| id < i ==> !cpu_in_set(*self, id),
            decreases
                self.max_cpu_id + 1 - i,
        {
            if self.contains_cpu(i) {
                return Some(i);
            }
            assert(i < self.max_cpu_id + 1);
            i += 1;
        }
        None
    }
}

}

impl CpuSet {
    pub fn iter<'a>(&'a self) -> impl Iterator<Item = usize> + 'a {
        (0..=self.max_cpu_id).filter(move |&i| self.contains_cpu(i))
    }
    pub fn iter_except<'a>(&'a self, id: usize) -> impl Iterator<Item = usize> + 'a {
        (0..=self.max_cpu_id).filter(move |&i| self.contains_cpu(i) && i != id)
    }
}

#[test_case]
fn test_cpuset() {
    use alloc::vec::Vec;

    let mut cpuset = CpuSet::new(3, 0b1010);
    assert_eq!(cpuset.contains_cpu(0), false);
    assert_eq!(cpuset.contains_cpu(1), true);
    assert_eq!(cpuset.contains_cpu(2), false);
    assert_eq!(cpuset.contains_cpu(3), true);
    cpuset.set_bit(0);
    assert_eq!(cpuset.contains_cpu(0), true);
    assert_eq!(cpuset.contains_cpu(1), true);
    assert_eq!(cpuset.contains_cpu(2), false);
    assert_eq!(cpuset.contains_cpu(3), true);
    cpuset.clear_bit(1);
    assert_eq!(cpuset.contains_cpu(0), true);
    assert_eq!(cpuset.contains_cpu(1), false);
    assert_eq!(cpuset.contains_cpu(2), false);
    assert_eq!(cpuset.contains_cpu(3), true);
    assert_eq!(cpuset.first_cpu(), Some(0));
    assert_eq!(cpuset.iter().collect::<Vec<_>>(), vec![0, 3]);
    assert_eq!(cpuset.iter_except(0).collect::<Vec<_>>(), vec![3]);
}
