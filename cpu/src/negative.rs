use vstd::prelude::*;

verus! {

fn negative_dabt_size8_sign_extension(value: usize) -> usize {
    crate::trap_model::mmio_read_result(value, 8, true)
}

fn positive_control_dabt_size4_sign_extension(value: usize) -> usize {
    crate::trap_model::mmio_read_result(value, 4, true)
}

}
