mod support;

use support::{allocator, assert_all_frames_returned, constants, Pool, Table, PAGE_SIZE};
use verified_hv_mem::{
    address::{
        addr::{PAddr, VAddr},
        frame::{Frame, FrameSize, MemAttr},
    },
    page_table::PageTable,
};

#[test]
fn allocator_reuses_every_aligned_zeroed_frame() {
    let pool = Pool::new();
    let allocator = allocator(&pool);
    assert_all_frames_returned(&allocator, &pool);
    assert_all_frames_returned(&allocator, &pool);
}

#[test]
fn page_table_maps_queries_and_unmaps_each_page() {
    const GUEST_BASE: usize = 0x1000_0000;
    const DATA_BASE: usize = 0x6000_0000;
    const PAGES: usize = 100;

    let pool = Pool::new();
    let allocator = allocator(&pool);
    let mut table = Table::new(&allocator, constants(&pool));
    let attr = MemAttr::new(true, true, false, false);
    for _ in 0..2 {
        for i in 0..PAGES {
            let guest = VAddr(GUEST_BASE + i * PAGE_SIZE);
            assert!(table.query(guest).is_err());
            let frame = Frame {
                base: PAddr(DATA_BASE + i * PAGE_SIZE),
                size: FrameSize::Size4K,
                attr,
            };
            table.map(&allocator, guest, frame).unwrap();
        }

        for i in 0..PAGES {
            let guest = GUEST_BASE + i * PAGE_SIZE;
            for offset in [0, 17, PAGE_SIZE - 1] {
                let (base, frame) = table.query(VAddr(guest + offset)).unwrap();
                assert_eq!(base.0, guest);
                assert_eq!(frame.base.0, DATA_BASE + i * PAGE_SIZE);
                assert!(frame.size == FrameSize::Size4K && frame.attr == attr);
            }
        }
        assert!(table.query(VAddr(GUEST_BASE - 1)).is_err());
        assert!(table.query(VAddr(GUEST_BASE + PAGES * PAGE_SIZE)).is_err());

        for i in 0..PAGES {
            let guest = VAddr(GUEST_BASE + i * PAGE_SIZE);
            let frame = table.unmap(&allocator, guest).unwrap();
            assert_eq!(frame.base.0, DATA_BASE + i * PAGE_SIZE);
            assert!(frame.size == FrameSize::Size4K && frame.attr == attr);
            assert!(table.query(VAddr(guest.0 + 17)).is_err());
        }
    }
    table.drop(&allocator);
    assert_all_frames_returned(&allocator, &pool);
}
