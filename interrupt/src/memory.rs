use vstd::prelude::*;

use crate::error::HvResult;

pub type GuestPhysAddr = usize;

verus! {

#[derive(Copy, Clone)]
pub struct MMIOAccess {
    pub address: GuestPhysAddr,
    pub size: usize,
    pub is_write: bool,
    pub value: usize,

    pub log: Ghost<Seq<(usize, bool, u64)>>,
}

pub type MMIOHandler = fn(&mut MMIOAccess, usize) -> HvResult;

pub uninterp spec fn gicd_read_view(addr: int, size: int) -> u64;

#[verifier::external_body]
pub fn mmio_perform_access(_base: usize, mmio: &mut MMIOAccess)
    ensures
        final(mmio).log@ == old(mmio).log@.push(
            (
                old(mmio).address,
                old(mmio).is_write,
                if old(mmio).is_write {
                    old(mmio).value as u64
                } else {
                    gicd_read_view(_base + old(mmio).address, old(mmio).size as int)
                },
            ),
        ),
        !old(mmio).is_write ==> final(mmio).value as u64 == gicd_read_view(
            _base + old(mmio).address,
            old(mmio).size as int,
        ),
        final(mmio).address == old(mmio).address,
        final(mmio).size == old(mmio).size,
        final(mmio).is_write == old(mmio).is_write,
        old(mmio).is_write ==> final(mmio).value == old(mmio).value,
{
    unimplemented!()
}

pub struct Frame {
    start_paddr: usize,
}

impl Frame {

    #[verifier::external_body]
    pub fn new_contiguous(_frame_count: usize, _align_log2: usize) -> HvResult<Self> {
        unimplemented!()
    }

    #[verifier::external_body]
    pub fn new_contiguous_with_base(_frame_count: usize, _align_log2: usize) -> HvResult<Self> {
        unimplemented!()
    }

    pub fn start_paddr(&self) -> usize {
        self.start_paddr
    }
}

pub struct MemFlags;

pub struct PageSize;

pub struct MemorySet;

impl MemorySet {

    #[verifier::external_body]
    pub unsafe fn page_table_query(
        &self,
        _vaddr: usize,
    ) -> HvResult<(usize, MemFlags, PageSize)> {
        unimplemented!()
    }
}

}
