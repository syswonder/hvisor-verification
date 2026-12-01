use std::cell::UnsafeCell;

use verified_hv_mem::{
    address::{addr::PAddr, frame::FrameSize},
    bitmap_allocator::bitmap_impl::BitAlloc1M,
    global_allocator::GlobalAllocator,
    page_table::{
        pt_arch::{PTArch, PTArchLevel},
        Aarch64PTE, ExPageTable, PTConstants,
    },
};
use vstd::prelude::Tracked;

pub const PAGE_SIZE: usize = 4096;
pub const POOL_FRAMES: usize = 1024;
pub type Bitmap = BitAlloc1M;
pub type Allocator = GlobalAllocator<Bitmap>;
pub type Table = ExPageTable<Bitmap, Aarch64PTE>;

#[repr(C, align(4096))]
struct Page([u8; PAGE_SIZE]);

/// Real, zeroed host pages for the allocator and its page tables.
pub struct Pool(Box<[UnsafeCell<Page>]>);

impl Pool {
    pub fn new() -> Self {
        Self(
            (0..POOL_FRAMES)
                .map(|_| UnsafeCell::new(Page([0; PAGE_SIZE])))
                .collect(),
        )
    }

    pub fn base(&self) -> usize {
        self.0.as_ptr() as usize
    }

    fn frame_index(&self, address: PAddr) -> usize {
        let offset = address
            .0
            .checked_sub(self.base())
            .expect("frame below pool");
        assert_eq!(offset % PAGE_SIZE, 0, "unaligned frame");
        let index = offset / PAGE_SIZE;
        assert!(index < self.0.len(), "frame outside pool");
        index
    }
}

pub fn allocator(pool: &Pool) -> Allocator {
    let allocator = Allocator::default(PAddr(pool.base()));
    // The host pages supply the zeroed, exclusively owned backing for the erased permission map.
    allocator.init(POOL_FRAMES, Tracked::assume_new());
    allocator
}

pub fn constants(pool: &Pool) -> PTConstants {
    PTConstants {
        arch: PTArch(
            [FrameSize::Size1G, FrameSize::Size2M, FrameSize::Size4K]
                .into_iter()
                .map(|frame_size| PTArchLevel {
                    entry_count: 512,
                    frame_size,
                })
                .collect(),
        ),
        huge_pages: false,
        // Page-table entries encode simulated physical addresses starting at 256 MiB.
        hva_to_pa_offset: pool.base().checked_sub(0x1000_0000).unwrap(),
    }
}

pub fn assert_all_frames_returned(allocator: &Allocator, pool: &Pool) {
    let mut token = allocator.register_client();
    let mut frames = Vec::with_capacity(POOL_FRAMES);
    let mut seen = [false; POOL_FRAMES];
    for _ in 0..POOL_FRAMES {
        let (frame, next) = allocator.alloc(token);
        token = next;
        let index = pool.frame_index(frame);
        assert!(!seen[index], "allocator returned a duplicate frame");
        seen[index] = true;
        // SAFETY: the client exclusively owns this allocated frame until deallocation.
        let page = unsafe { &*pool.0[index].get() };
        assert!(
            page.0.iter().all(|&byte| byte == 0),
            "frame was not cleared"
        );
        frames.push(frame);
    }
    assert!(seen.iter().all(|&present| present));
    for frame in frames {
        token = allocator.dealloc(token, frame);
    }
}
