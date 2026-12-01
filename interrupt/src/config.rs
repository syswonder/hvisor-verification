use vstd::prelude::*;

use crate::arch::zone::HvArchZoneConfig;

verus! {

pub type BitmapWord = u32;
pub const CONFIG_INTERRUPTS_BITMAP_BITS_PER_WORD: usize = 32;
pub const CONFIG_MAX_INTERRUPTS: usize = 1024;

pub struct HvZoneConfig {
    pub arch_config: HvArchZoneConfig,
}

#[verifier::external_body]
pub fn root_zone_config() -> &'static HvZoneConfig {
    unimplemented!()
}

}
