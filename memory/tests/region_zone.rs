//! Exercise zone memory management with real host-backed AArch64 page tables.

mod support;

use support::{allocator, assert_all_frames_returned, constants, Bitmap, Pool, Table, PAGE_SIZE};
use verified_hv_mem::{
    address::{
        addr::{PAddr, VAddr},
        frame::{FrameSize, MemAttr},
        region::MemoryRegion,
    },
    hardware::{HardwareInstr, MmuInstr, SmmuInstr, ZoneIdInstr},
    hv_mem::{protocol::BudgetProtocol, HvMem},
    memory_set::{MemorySet, VecMemorySet},
    page_table::PageTable,
};
use vstd::prelude::Tracked;

const ZONE_ID: usize = 1;
const GUEST_BASE: usize = 0x1000_0000;
const DATA_BASE: usize = 0x6000_0000;
const REGION_PAGES: usize = 1024;

// The host has no privileged MMU or SMMU maintenance instructions.
struct HostHardware;
impl ZoneIdInstr for HostHardware {}
impl MmuInstr for HostHardware {
    fn issue_tlbi_s2_sync(_zone_id: usize, _ipa_page: usize) {}
    fn issue_tlbi_s2_range_sync(_zone_id: usize, _ipa_page: usize, _page_count: usize) {}
    fn issue_dsb_ish() {}
}
impl SmmuInstr for HostHardware {
    fn issue_smmu_tlbi_s2(_zone_id: usize, _ipa_page: usize) {}
    fn issue_smmu_tlbi_s2_range(_zone_id: usize, _ipa_page: usize, _page_count: usize) {}
    fn issue_smmu_sync() {}
}
impl HardwareInstr for HostHardware {}

type Set = VecMemorySet<Table, Bitmap, HostHardware>;
type Manager = HvMem<Table, Set, Bitmap, BudgetProtocol, HostHardware, ()>;

fn region(index: usize) -> MemoryRegion {
    let offset = index * REGION_PAGES * PAGE_SIZE;
    let region = MemoryRegion {
        vstart: VAddr(GUEST_BASE + offset),
        pstart: PAddr(DATA_BASE + offset),
        pages: REGION_PAGES,
        attr: MemAttr::new(true, true, false, false),
    };
    assert!(region.valid());
    region
}

#[allow(deprecated)] // Zone exposes the legacy vstd PCell interface.
fn with_sets(memory: &Manager, check: impl FnOnce(&Set, &Set)) {
    let result = memory
        .with_zone(ZONE_ID, |zone| {
            let guard = zone.lock.lock_read();
            // Erased read permissions correspond to the zone read lock held here.
            let cpu = zone.cpu_mem_set.borrow(Tracked::assume_new());
            let iommu = zone.iommu_mem_set.borrow(Tracked::assume_new());
            // Release the native locks even if an assertion fails.
            let result =
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| check(cpu, iommu)));
            zone.lock.unlock_read(guard);
            result
        })
        .expect("zone is missing");
    if let Err(panic) = result {
        std::panic::resume_unwind(panic);
    }
}

fn assert_translation(set: &Set, mapping: &MemoryRegion, offset: usize) {
    let addr = VAddr(mapping.vstart.0 + offset);
    let (paddr, attr) = set.query_vaddr(addr).expect("missing region metadata");
    assert_eq!(paddr.0, mapping.pstart.0 + offset);
    assert!(attr == mapping.attr);
    let (base, frame) = set.pt.query(addr).expect("missing page-table entry");
    assert_eq!(base.0, addr.0 & !(PAGE_SIZE - 1));
    assert_eq!(frame.base.0 + (addr.0 - base.0), paddr.0);
    assert!(frame.size == FrameSize::Size4K);
    assert!(frame.attr == mapping.attr);
}

fn assert_unmapped(set: &Set, addr: VAddr) {
    assert!(set.query_vaddr(addr).is_err());
    assert!(set.pt.query(addr).is_err());
}

fn assert_regions(set: &Set, count: usize) {
    assert_eq!(set.regions.len(), count);
    for index in 0..count {
        let mapping = region(index);
        assert_translation(set, &mapping, 0);
        assert_translation(set, &mapping, mapping.pages * PAGE_SIZE - 1);
    }
}

fn assert_zone_released(memory: &Manager, pool: &Pool) {
    assert!(memory.with_zone(ZONE_ID, |_| ()).is_none());
    assert_all_frames_returned(&memory.allocator, pool);
}

#[test]
fn adding_and_removing_a_region_preserves_existing_mappings() {
    const BACKGROUND: usize = 32;
    let pool = Pool::new();
    let memory = Manager::new(allocator(&pool), constants(&pool));
    memory.add_zone(ZONE_ID, ()).unwrap();
    for index in 0..BACKGROUND {
        memory.insert_region(ZONE_ID, region(index)).unwrap();
    }
    with_sets(&memory, |cpu, iommu| {
        assert_regions(cpu, BACKGROUND);
        assert!(iommu.is_empty());
        assert_unmapped(iommu, VAddr(GUEST_BASE));
    });

    let target = region(BACKGROUND);
    memory.insert_region(ZONE_ID, region(BACKGROUND)).unwrap();
    with_sets(&memory, |cpu, iommu| {
        assert_regions(cpu, BACKGROUND + 1);
        assert!(iommu.is_empty());
        for page in 0..target.pages {
            for offset in [page * PAGE_SIZE, (page + 1) * PAGE_SIZE - 1] {
                assert_translation(cpu, &target, offset);
                assert_unmapped(iommu, VAddr(target.vstart.0 + offset));
            }
        }
    });

    memory.remove_region(ZONE_ID, region(BACKGROUND)).unwrap();
    with_sets(&memory, |cpu, iommu| {
        assert_regions(cpu, BACKGROUND);
        assert!(iommu.is_empty());
        for page in 0..target.pages {
            for offset in [page * PAGE_SIZE, (page + 1) * PAGE_SIZE - 1] {
                assert_unmapped(cpu, VAddr(target.vstart.0 + offset));
            }
        }
    });
    memory.clear(ZONE_ID).unwrap();
    memory.remove_zone(ZONE_ID).unwrap();
    assert_zone_released(&memory, &pool);
}

#[test]
fn empty_and_populated_zones_release_both_translation_sets() {
    let pool = Pool::new();
    let memory = Manager::new(allocator(&pool), constants(&pool));
    memory.add_zone(ZONE_ID, ()).unwrap();
    with_sets(&memory, |cpu, iommu| {
        for set in [cpu, iommu] {
            assert!(set.is_empty());
            assert_unmapped(set, VAddr(GUEST_BASE));
        }
    });
    memory.remove_zone(ZONE_ID).unwrap();
    assert_zone_released(&memory, &pool);

    memory.add_zone(ZONE_ID, ()).unwrap();
    for index in 0..2 {
        memory.insert_region(ZONE_ID, region(index)).unwrap();
        memory.insert_iommu_region(ZONE_ID, region(index)).unwrap();
    }
    with_sets(&memory, |cpu, iommu| {
        assert_regions(cpu, 2);
        assert_regions(iommu, 2);
    });
    memory.clear(ZONE_ID).unwrap();
    memory.clear_iommu(ZONE_ID).unwrap();
    memory.remove_zone(ZONE_ID).unwrap();
    assert_zone_released(&memory, &pool);
}
