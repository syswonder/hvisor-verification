use alloc::sync::Arc;

use vstd::prelude::*;

use crate::zone::Zone;

verus! {

#[derive(Clone, Copy)]
pub struct CpuSet {
    pub max_cpu_id: usize,
    pub bitmap: u64,
}

pub struct PerCpu {
    pub zone: Option<Arc<Zone>>,
}

#[verifier::external_body]
pub fn this_zone() -> Arc<Zone> {
    unimplemented!()
}

#[verifier::external_body]
pub fn get_cpu_data(_cpu_id: usize) -> &'static PerCpu {
    unimplemented!()
}

}
