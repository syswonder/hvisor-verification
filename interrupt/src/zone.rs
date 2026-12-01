use spin::{RwLock, RwLockReadGuard, RwLockWriteGuard};

use vstd::prelude::*;

use crate::cpu_data::CpuSet;
use crate::memory::{MemorySet, MMIOHandler};
use crate::pci::pci_struct::VirtualRootComplex;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRwLock<#[verifier::reject_recursive_types] T: ?Sized, #[verifier::reject_recursive_types] R>(
    spin::rwlock::RwLock<T, R>,
);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRwLockReadGuard<'a, #[verifier::reject_recursive_types] T: ?Sized>(
    spin::rwlock::RwLockReadGuard<'a, T>,
);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRwLockWriteGuard<'a, #[verifier::reject_recursive_types] T: 'a + ?Sized, #[verifier::reject_recursive_types] R>(
    spin::rwlock::RwLockWriteGuard<'a, T, R>,
);

pub assume_specification<T: ?Sized, R: spin::relax::RelaxStrategy> [spin::rwlock::RwLock::<T, R>::read] (
    _0: &spin::rwlock::RwLock<T, R>,
) -> spin::rwlock::RwLockReadGuard<'_, T>;

pub assume_specification<T: ?Sized, R: spin::relax::RelaxStrategy> [spin::rwlock::RwLock::<T, R>::write] (
    _0: &spin::rwlock::RwLock<T, R>,
) -> spin::rwlock::RwLockWriteGuard<'_, T, R>;

pub assume_specification<'a, 's, T: ?Sized> [<spin::rwlock::RwLockReadGuard<'a, T> as core::ops::Deref>::deref] (
    _0: &'s spin::rwlock::RwLockReadGuard<'a, T>,
) -> (r: &'s T);

pub assume_specification<'a, 's, T: ?Sized, R> [<spin::rwlock::RwLockWriteGuard<'a, T, R> as core::ops::Deref>::deref] (
    _0: &'s spin::rwlock::RwLockWriteGuard<'a, T, R>,
) -> (r: &'s T);

pub assume_specification<'a, 's, T: ?Sized, R> [<spin::rwlock::RwLockWriteGuard<'a, T, R> as core::ops::DerefMut>::deref_mut] (
    _0: &'s mut spin::rwlock::RwLockWriteGuard<'a, T, R>,
) -> (r: &'s mut T);

#[verifier::external_body]
pub fn this_zone_id() -> (r: usize)
    ensures
        r as int == crate::verus::context::current_zone(),
{
    unimplemented!()
}

pub struct Zone {
    id: usize,
    inner: RwLock<ZoneInner>,
}

pub struct ZoneInner {
    pub irq_bitmap: [u32; 1024 / 32],
    pub cpu_set: CpuSet,
    pub gpm: MemorySet,
    pub vpci_bus: VirtualRootComplex,
}

impl Zone {

    #[verifier::external_body]
    pub fn read<'a>(&'a self) -> RwLockReadGuard<'a, ZoneInner> {
        unimplemented!()
    }

    #[verifier::external_body]
    pub fn write<'a>(&'a self) -> RwLockWriteGuard<'a, ZoneInner> {
        unimplemented!()
    }

    pub fn id(&self) -> usize {
        self.id
    }
}

impl ZoneInner {

    #[verifier::external_body]
    pub fn irq_in_zone(&self, irq_id: u32) -> (r: bool)
        requires
            (irq_id as int) < crate::config::CONFIG_MAX_INTERRUPTS as int,
        ensures
            r == crate::verus::context::spec_irq_in_bitmap(self.irq_bitmap@, irq_id as int),
    {
        unimplemented!()
    }

    pub fn irq_bitmap(&self) -> (r: &[u32; 1024 / 32])
        ensures
            r@ == self.irq_bitmap@,
    {
        &self.irq_bitmap
    }

    pub fn irq_bitmap_mut<'a>(&'a mut self) -> (r: &'a mut [u32; 1024 / 32])
        ensures
            *r == old(self).irq_bitmap,
    {
        &mut self.irq_bitmap
    }

    pub fn cpu_set(&self) -> CpuSet {
        self.cpu_set
    }

    pub fn gpm(&self) -> &MemorySet {
        &self.gpm
    }

    pub fn vpci_bus(&self) -> &VirtualRootComplex {
        &self.vpci_bus
    }
}

#[verifier::external_body]
pub proof fn axiom_zone_bitmap_tie(inner: &ZoneInner)
    ensures
        inner.irq_bitmap@ == crate::verus::context::current_zone_bitmap(),
{}

}

impl ZoneInner {

    pub fn mmio_region_register(
        &mut self,
        _start: usize,
        _size: usize,
        _handler: MMIOHandler,
        _arg: usize,
    ) {
        unimplemented!()
    }
}
