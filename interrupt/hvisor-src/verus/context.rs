#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

pub uninterp spec fn current_cpu() -> int;

pub uninterp spec fn current_zone() -> int;

pub uninterp spec fn spec_mpidr_affinity(cpu_id: u64) -> (u64, u64, u64, u64);

#[verifier::external_body]
pub proof fn axiom_context_bounded()
    ensures
        0 <= current_cpu(),
        current_cpu() < crate::consts::MAX_CPU_NUM as int,
        0 <= current_zone(),
        current_zone() < crate::consts::MAX_ZONE_NUM as int,
{}

pub uninterp spec fn current_zone_bitmap() -> Seq<u32>;

pub open spec fn spec_irq_in_bitmap(bitmap: Seq<u32>, irq: int) -> bool {
    0 <= irq < 1024 && bitmap.len() == 32 && (bitmap[irq / 32]
        & (1u32 << ((irq % 32) as u32))) != 0u32
}

#[verifier::external_body]
pub proof fn axiom_current_zone_bitmap_wf()
    ensures
        current_zone_bitmap().len() == 32,
{}

}
