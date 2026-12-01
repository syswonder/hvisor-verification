use vstd::prelude::*;

use crate::device::irqchip::gicv3::gicd::{GICD_CTLR, GICD_IGRPMODR, GICD_TYPER};
use crate::device::irqchip::gicv3::vgic::vgicv3_dist_handler;
use crate::memory::{gicd_read_view, MMIOAccess};

verus! {

fn mk_mmio(reg: usize, is_write: bool, value: usize) -> (r: MMIOAccess)
    ensures
        r.address == reg,
        r.size == 4,
        r.is_write == is_write,
        r.value == value,
        r.log@ == Seq::empty(),
{
    MMIOAccess {
        address: reg,
        size: 4,
        is_write,
        value,
        log: Ghost(Seq::empty()),
    }
}

fn harness_write_ignored() {
    let mut mmio = mk_mmio(GICD_CTLR, true, 0xdead_beef);
    let _res = vgicv3_dist_handler(&mut mmio, 0);
    proof {

        assert(mmio.log@ == Seq::empty());
        assert(mmio.value == 0xdead_beef);
    }
}

fn harness_read_through() {
    let mut mmio = mk_mmio(GICD_TYPER, false, 0);
    let _res = vgicv3_dist_handler(&mut mmio, 0);
    proof {
        assert(crate::device::irqchip::gicv3::vgic::gicd_readonly_reg(GICD_TYPER));
        assert(mmio.log@.len() == 1);
        assert(mmio.log@ == Seq::empty().push((
            GICD_TYPER,
            false,
            gicd_read_view(
                crate::device::irqchip::gicv3::vgic::host_gicd_base_view() + GICD_TYPER,
                4,
            ),
        )));
    }
}

fn harness_igrpmodr_write_rejected() {
    let mut mmio = mk_mmio(GICD_IGRPMODR + 4, true, 0xffff_ffff);
    let _res = vgicv3_dist_handler(&mut mmio, 0);
    proof {
        assert(mmio.log@ == Seq::empty());
    }
}

fn harness_igrpmodr_read_rejected() {
    let mut mmio = mk_mmio(GICD_IGRPMODR + 4, false, 0);
    let _res = vgicv3_dist_handler(&mut mmio, 0);
    proof {
        assert(mmio.log@ == Seq::empty());
        assert(mmio.value == 0);
    }
}

}
