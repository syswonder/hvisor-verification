use vstd::prelude::*;

verus! {

#[derive(Debug)]
pub struct HvError;

}

pub type HvResult<T = ()> = core::result::Result<T, HvError>;
