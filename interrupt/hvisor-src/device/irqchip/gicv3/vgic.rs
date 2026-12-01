// Copyright (c) 2025 Syswonder
// hvisor is licensed under Mulan PSL v2.
// You can use this software according to the terms and conditions of the Mulan PSL v2.
// You may obtain a copy of Mulan PSL v2 at:
//     http://license.coscl.org.cn/MulanPSL2
// THIS SOFTWARE IS PROVIDED ON AN "AS IS" BASIS, WITHOUT WARRANTIES OF ANY KIND, EITHER
// EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO NON-INFRINGEMENT, MERCHANTABILITY OR
// FIT FOR A PARTICULAR PURPOSE.
// See the Mulan PSL v2 for more details.
//
// Syswonder Website:
//      https://www.syswonder.org
//
// Authors:
//
use super::CPU_UNUSED_GICR_BASE;
use super::{gicd::GICD_LOCK, is_spi};
use crate::platform::BOARD_MPIDR_MAPPINGS;
use crate::{
    arch::zone::{GicConfig, HvArchZoneConfig},
    config::{BitmapWord, CONFIG_INTERRUPTS_BITMAP_BITS_PER_WORD, CONFIG_MAX_INTERRUPTS},
    consts::MAX_CPU_NUM,
    cpu_data::{get_cpu_data, this_zone},
    device::irqchip::gicv3::{
        gicd::*, gicr::*, gits::*, host_gicd_base, host_gicr_base, host_gits_base,
        MAINTENACE_INTERRUPT, PER_GICR_SIZE,
    },
    error::HvResult,
    hypercall::SGI_IPI_ID,
    memory::{mmio_perform_access, MMIOAccess},
    zone::{this_zone_id, Zone},
};
use alloc::sync::Arc;
use vstd::prelude::*;

pub fn reg_range(base: usize, n: usize, size: usize) -> core::ops::Range<usize> {
    base..(base + n * size)
}

verus! {

pub uninterp spec fn host_gicd_base_view() -> int;

pub assume_specification[crate::device::irqchip::gicv3::vgic::reg_range] (
    base: usize,
    n: usize,
    size: usize,
) -> (r: core::ops::Range<usize>)
    ensures
        r.start == base,
        r.end == base + n * size,
;

pub open spec fn in_reg_range(base: usize, n: usize, size: usize, reg: usize) -> bool {
    base <= reg && reg < base + n * size
}

proof fn lemma_reg_range(base: usize, n: usize, size: usize, reg: usize, cond: bool)
    requires
        cond == (base <= reg && reg < base + n * size),
    ensures
        cond == in_reg_range(base, n, size, reg),
{
}

pub open spec fn gicd_readonly_reg(reg: usize) -> bool {
    in_reg_range(GICDV3_PIDR0, 4, 4, reg) || in_reg_range(GICDV3_PIDR4, 4, 4, reg)
        || in_reg_range(GICDV3_CIDR0, 4, 4, reg) || reg == GICD_CTLR || reg == GICD_TYPER
        || reg == GICD_IIDR || reg == GICD_TYPER2
}

pub open spec fn gicd_igrpmodr_reg(reg: usize) -> bool {
    in_reg_range(GICD_IGRPMODR, 32, 4, reg)
}

pub open spec fn spec_irq_ops_passthrough(irq: u32) -> bool {
    31 < irq && irq < 1020 && crate::verus::context::spec_irq_in_bitmap(
        crate::verus::context::current_zone_bitmap(),
        irq as int,
    )
}

pub open spec fn spec_access_mask_upto(
    bitmap: Seq<u32>,
    first_irq: usize,
    bits_per_irq: usize,
    irq: usize,
) -> usize
    decreases irq,
{
    if irq == 0 {
        0usize
    } else if crate::verus::context::spec_irq_in_bitmap(bitmap, first_irq + irq - 1) {

        (spec_access_mask_upto(bitmap, first_irq, bits_per_irq, (irq - 1) as usize)
            | (((1usize << bits_per_irq) - 1) as usize) << (((irq - 1) * bits_per_irq) as usize)) as usize
    } else {
        spec_access_mask_upto(bitmap, first_irq, bits_per_irq, (irq - 1) as usize)
    }
}

pub open spec fn spec_access_mask(bitmap: Seq<u32>, reg_index: usize, bits_per_irq: usize) -> usize {
    spec_access_mask_upto(
        bitmap,
        (reg_index * (32usize / bits_per_irq)) as usize,
        bits_per_irq,
        (32usize / bits_per_irq) as usize,
    )
}

pub open spec fn masked_access_ok(before: MMIOAccess, after: MMIOAccess, index: usize, bits: usize, poke: bool) -> bool {
    let mask = spec_access_mask(crate::verus::context::current_zone_bitmap(), index, bits);
    let read = crate::memory::gicd_read_view(host_gicd_base_view() + before.address, before.size as int);
    let read_log = before.log@.push((before.address, false, read));
    if !before.is_write {
        after.value == read as usize & mask && after.log@ == read_log
    } else if poke {
        after.log@ == before.log@.push((before.address, true, (before.value & mask) as u64))
    } else {
        after.log@ == read_log.push((before.address, true, ((read as usize & !mask) | (before.value & mask)) as u64))
    }
}

pub open spec fn gicd_routing_effect(before: MMIOAccess, after: MMIOAccess, irq: u32) -> bool {
    if !spec_irq_ops_passthrough(irq) { after == before }
    else if before.is_write {
        after.log@ == before.log@.push((before.address, true, before.value as u64))
    } else {
        let read = crate::memory::gicd_read_view(host_gicd_base_view() + before.address, before.size as int);
        after.value as u64 == read && after.log@ == before.log@.push((before.address, false, read))
    }
}

pub open spec fn gicd_masked_dispatch(before: MMIOAccess, after: MMIOAccess) -> bool {
    let reg = before.address;
    if in_reg_range(GICD_ICFGR, 64, 4, reg) {
        masked_access_ok(before, after, ((reg & 0xff) / 4) as usize, 2, false)
    } else if in_reg_range(GICD_IPRIORITYR, 255, 4, reg) {
        masked_access_ok(before, after, ((reg & 0x3ff) / 4) as usize, 8, false)
    } else if in_reg_range(GICD_IGROUPR, 32, 4, reg) {
        masked_access_ok(before, after, ((reg & 0x7f) / 4) as usize, 1, false)
    } else if in_reg_range(GICD_ISENABLER, 32, 4, reg) || in_reg_range(GICD_ICENABLER, 32, 4, reg)
        || in_reg_range(GICD_ISPENDR, 32, 4, reg) || in_reg_range(GICD_ICPENDR, 32, 4, reg)
        || in_reg_range(GICD_ISACTIVER, 32, 4, reg) || in_reg_range(GICD_ICACTIVER, 32, 4, reg) {
        masked_access_ok(before, after, ((reg & 0x7f) / 4) as usize, 1, true)
    } else { true }
}

proof fn lemma_usize_as_u32(x: usize)
    requires
        x <= u32::MAX as usize,
    ensures
        x as u32 as int == x as int,
{
}

#[verifier::bit_vector]
proof fn lemma_one_shl_ge_one(b: usize)
    requires
        b < 32,
    ensures
        1usize << b >= 1,
{
}

#[verifier::bit_vector]
proof fn lemma_reg_and_masks(reg: usize)
    ensures
        (reg & 0x7f) <= 0x7f,
        (reg & 0xff) <= 0xff,
        (reg & 0x3ff) <= 0x3ff,
{
}

pub assume_specification[crate::device::irqchip::gicv3::host_gicd_base] () -> (r: usize)
    ensures
        r as int == host_gicd_base_view(),
;

pub uninterp spec fn spec_gicr_frame_has_zone(cpu: usize) -> bool;
pub uninterp spec fn spec_gicr_frame_owned_by_current_zone(cpu: usize) -> bool;

#[verifier::external_body]
fn gicr_frame_has_zone(cpu: usize) -> (r: bool)
    ensures
        r == spec_gicr_frame_has_zone(cpu),
{
    get_cpu_data(cpu).zone.is_some()
}

#[verifier::external_body]
fn gicr_frame_owned_by_current_zone(cpu: usize) -> (r: bool)
    requires
        spec_gicr_frame_has_zone(cpu),
    ensures
        r == spec_gicr_frame_owned_by_current_zone(cpu),
{
    Arc::ptr_eq(&this_zone(), get_cpu_data(cpu).zone.as_ref().unwrap())
}

pub uninterp spec fn spec_gicr_typer_last(cpu: usize) -> bool;

#[verifier::external_body]
fn gicr_typer_last(cpu: usize) -> (r: bool)
    requires
        cpu < MAX_CPU_NUM,
    ensures
        r == spec_gicr_typer_last(cpu),
{
    let max_mpidr = BOARD_MPIDR_MAPPINGS.iter().max().copied().unwrap_or(0);
    let current_mpidr = BOARD_MPIDR_MAPPINGS[cpu];
    current_mpidr == max_mpidr
}

#[verifier::external_body]
fn gicr_maintenance_interrupt_id() -> (r: u64)
    ensures
        r == 25,
{
    MAINTENACE_INTERRUPT
}

#[verifier::external_body]
fn gicr_sgi_ipi_id() -> (r: u64)
    ensures
        r == 7,
{
    SGI_IPI_ID
}

}

impl Zone {
    pub fn vgicv3_mmio_init(&mut self, arch: &HvArchZoneConfig) {
        let mut inner = self.write();
        match arch.gic_config {
            GicConfig::Gicv2(_) => {
                panic!("vgicv3_mmio_init: GICv2 is not supported in this function");
            }
            GicConfig::Gicv3(ref gicv3_config) => {

                info!("Initializing GICv3 MMIO regions for zone {}", self.id());
                if gicv3_config.gicd_base == 0 || gicv3_config.gicr_base == 0 {
                    panic!("vgicv3_mmio_init: gicd_base or gicr_base is null");
                }

                inner.mmio_region_register(
                    gicv3_config.gicd_base,
                    gicv3_config.gicd_size,
                    vgicv3_dist_handler,
                    0,
                );
                inner.mmio_region_register(
                    gicv3_config.gits_base,
                    gicv3_config.gits_size,
                    vgicv3_its_handler,
                    0,
                );

                for cpu in 0..MAX_CPU_NUM {
                    let gicr_base = host_gicr_base(cpu);
                    info!(
                        "Registering GIC Redistributor region for CPU {} at {:#x?}",
                        cpu, gicr_base
                    );
                    inner.mmio_region_register(
                        gicr_base,
                        PER_GICR_SIZE,
                        vgicv3_redist_handler,
                        cpu,
                    );
                }

                for base in CPU_UNUSED_GICR_BASE.iter() {
                    let unused_gicr_base = base.clone();
                    debug!(
                        "Registering unused GIC Redistributor region at {:#x?}",
                        unused_gicr_base
                    );
                    inner.mmio_region_register(
                        unused_gicr_base,
                        PER_GICR_SIZE,
                        vgicv3_unused_redist_handler,
                        unused_gicr_base,
                    );
                }
            }
        }
    }

    pub fn irq_bitmap_init(&mut self, irqs_bitmap: &[BitmapWord]) {
        let mut inner = self.write();
        for i in 0..irqs_bitmap.len() {
            let word = irqs_bitmap[i];

            for j in 0..CONFIG_INTERRUPTS_BITMAP_BITS_PER_WORD {
                if ((word >> j) & 1) == 1 {
                    let irq_id = (i * CONFIG_INTERRUPTS_BITMAP_BITS_PER_WORD + j) as u32;
                    assert!(irq_id < (CONFIG_MAX_INTERRUPTS as u32));
                    let irq_index = irq_id / (CONFIG_INTERRUPTS_BITMAP_BITS_PER_WORD as u32);
                    let irq_bit = irq_id % (CONFIG_INTERRUPTS_BITMAP_BITS_PER_WORD as u32);
                    inner.irq_bitmap_mut()[irq_index as usize] |= 1 << irq_bit;
                }
            }
        }

        for (index, &word) in inner.irq_bitmap().iter().enumerate() {
            for bit_position in 0..CONFIG_INTERRUPTS_BITMAP_BITS_PER_WORD {
                if word & (1 << bit_position) != 0 {
                    let interrupt_number =
                        index * CONFIG_INTERRUPTS_BITMAP_BITS_PER_WORD + bit_position;
                    info!(
                        "Found interrupt in Zone {} irq_bitmap: {}",
                        self.id(),
                        interrupt_number
                    );
                }
            }
        }
    }
}

verus! {

fn restrict_bitmask_access(
    mmio: &mut MMIOAccess,
    reg_index: usize,
    bits_per_irq: usize,
    is_poke: bool,
    gicd_base: usize,
) -> HvResult
    requires
        bits_per_irq == 1 || bits_per_irq == 2 || bits_per_irq == 8,

        (reg_index + 1) * (32usize / bits_per_irq) <= crate::config::CONFIG_MAX_INTERRUPTS,
    ensures

        !old(mmio).is_write ==> final(mmio).value == crate::memory::gicd_read_view(
            gicd_base + old(mmio).address,
            old(mmio).size as int,
        ) as usize & spec_access_mask(
            crate::verus::context::current_zone_bitmap(),
            reg_index,
            bits_per_irq,
        ),

        !old(mmio).is_write ==> final(mmio).value & !spec_access_mask(
            crate::verus::context::current_zone_bitmap(),
            reg_index,
            bits_per_irq,
        ) == 0,

        !old(mmio).is_write ==> final(mmio).log@ == old(mmio).log@.push(
            (
                old(mmio).address,
                false,
                crate::memory::gicd_read_view(
                    gicd_base + old(mmio).address,
                    old(mmio).size as int,
                ),
            ),
        ),

        old(mmio).is_write && is_poke ==> final(mmio).log@ == old(mmio).log@.push(
            (
                old(mmio).address,
                true,
                (old(mmio).value & spec_access_mask(
                    crate::verus::context::current_zone_bitmap(),
                    reg_index,
                    bits_per_irq,
                )) as u64,
            ),
        ),

        old(mmio).is_write && !is_poke ==> final(mmio).log@ == old(mmio).log@
            .push(
            (
                old(mmio).address,
                false,
                crate::memory::gicd_read_view(
                    gicd_base + old(mmio).address,
                    old(mmio).size as int,
                ),
            ),
        )
            .push(
            (
                old(mmio).address,
                true,
                ((crate::memory::gicd_read_view(
                    gicd_base + old(mmio).address,
                    old(mmio).size as int,
                ) as usize & !spec_access_mask(
                    crate::verus::context::current_zone_bitmap(),
                    reg_index,
                    bits_per_irq,
                )) | (old(mmio).value & spec_access_mask(
                    crate::verus::context::current_zone_bitmap(),
                    reg_index,
                    bits_per_irq,
                ))) as u64,
            ),
        ),
        old(mmio).is_write && !is_poke ==> final(mmio).value & !spec_access_mask(
            crate::verus::context::current_zone_bitmap(),
            reg_index,
            bits_per_irq,
        ) == crate::memory::gicd_read_view(
            gicd_base + old(mmio).address,
            old(mmio).size as int,
        ) as usize & !spec_access_mask(
            crate::verus::context::current_zone_bitmap(),
            reg_index,
            bits_per_irq,
        ),
        old(mmio).is_write && !is_poke ==> final(mmio).value & spec_access_mask(
            crate::verus::context::current_zone_bitmap(),
            reg_index,
            bits_per_irq,
        ) == old(mmio).value & spec_access_mask(
            crate::verus::context::current_zone_bitmap(),
            reg_index,
            bits_per_irq,
        ),
{
    let zone = this_zone();
    let zone_r = zone.read();

    let zone_r = &*zone_r;
    proof {
        crate::zone::axiom_zone_bitmap_tie(zone_r);
    }
    let mut access_mask: usize = 0;

    let irqs_per_reg = 32 / bits_per_irq;
    proof {

        lemma_one_shl_ge_one(bits_per_irq);
        assert((reg_index + 1) * irqs_per_reg == reg_index * irqs_per_reg + irqs_per_reg)
            by (nonlinear_arith);
        assert(irqs_per_reg == 4 || irqs_per_reg == 16 || irqs_per_reg == 32);
        assert(irqs_per_reg * bits_per_irq == 32) by (nonlinear_arith)
            requires
                irqs_per_reg == 32usize / bits_per_irq,
                bits_per_irq == 1 || bits_per_irq == 2 || bits_per_irq == 8,
        ;
    }
    let irq_bits = (1 << bits_per_irq) - 1;

    let first_irq = reg_index * irqs_per_reg;

    for irq in 0..irqs_per_reg
        invariant

            zone_r.irq_bitmap@ == crate::verus::context::current_zone_bitmap(),
            first_irq + irqs_per_reg <= crate::config::CONFIG_MAX_INTERRUPTS,
            irqs_per_reg == 32usize / bits_per_irq,
            irqs_per_reg * bits_per_irq == 32,
            irq_bits == (1usize << bits_per_irq) - 1,
            access_mask == spec_access_mask_upto(
                crate::verus::context::current_zone_bitmap(),
                first_irq,
                bits_per_irq,
                irq,
            ),
    {
        proof {
            lemma_usize_as_u32((first_irq + irq) as usize);

            assert(irq * bits_per_irq < 32) by (nonlinear_arith)
                requires
                    irq < irqs_per_reg,
                    irqs_per_reg * bits_per_irq == 32,
            ;
        }
        if zone_r.irq_in_zone((first_irq + irq) as _) {
            trace!("restrict visit irq {}", first_irq + irq);
            access_mask |= irq_bits << (irq * bits_per_irq);
        }
    }

    if !mmio.is_write {

        mmio_perform_access(gicd_base, mmio);
        mmio.value &= access_mask;
        proof {

            assert forall|v: usize, m: usize| ((v & m) & !m) == 0 by {
                assert(((v & m) & !m) == 0) by (bit_vector);
            }
        }
        return Ok(());
    }

    if !is_poke {

        let access_val = mmio.value;

        let _lock = GICD_LOCK.lock();

        mmio.is_write = false;
        mmio_perform_access(gicd_base, mmio);

        mmio.is_write = true;
        mmio.value &= !access_mask;
        mmio.value |= access_val & access_mask;
        mmio_perform_access(gicd_base, mmio);
        proof {

            assert forall|r: usize, v: usize, m: usize|
                (((r & !m) | (v & m)) & !m == r & !m) && (((r & !m) | (v & m)) & m == v & m) by {
                assert((((r & !m) | (v & m)) & !m == r & !m) && (((r & !m) | (v & m)) & m == v
                    & m)) by (bit_vector);
            }
        }

    } else {
        mmio.value &= access_mask;
        mmio_perform_access(gicd_base, mmio);
    }
    Ok(())
}

}

pub fn vgicv3_unused_redist_handler(mmio: &mut MMIOAccess, base: usize) -> HvResult {
    mmio_perform_access(base, mmio);
    HvResult::Ok(())
}

verus! {

pub open spec fn redist_ctlr_effect(before: MMIOAccess, after: MMIOAccess, gicr_base: usize, cpu: usize) -> bool {
    if !before.is_write {
        let value = crate::memory::gicd_read_view(gicr_base + before.address, before.size as int);
        after.value as u64 == value && after.log@ == before.log@.push((before.address, false, value))
    } else if spec_gicr_frame_has_zone(cpu) && spec_gicr_frame_owned_by_current_zone(cpu) {
        after.log@ == before.log@.push((before.address, true, before.value as u64))
    } else { after == before }
}

fn vgicv3_redist_ctlr_verified(mmio: &mut MMIOAccess, gicr_base: usize, cpu: usize) -> HvResult
    ensures
        redist_ctlr_effect(*old(mmio), *final(mmio), gicr_base, cpu),
{
    let has_zone = gicr_frame_has_zone(cpu);
    if !has_zone {
        if !mmio.is_write {
            mmio_perform_access(gicr_base, mmio);
        }
    } else {
        let owned = gicr_frame_owned_by_current_zone(cpu);
        if owned {
            mmio_perform_access(gicr_base, mmio);
        } else {
            if !mmio.is_write {
                mmio_perform_access(gicr_base, mmio);
            }
        }
    }
    Ok(())
}

pub open spec fn redist_sgi_effect(before: MMIOAccess, after: MMIOAccess, gicr_base: usize, cpu: usize, reg: usize) -> bool {
    if !spec_gicr_frame_owned_by_current_zone(cpu) { after == before }
    else if before.is_write {
        let value = if reg == GICR_SGI_BASE + GICR_ICENABLER {
            before.value & !(1usize << 25) & !(1usize << 7)
        } else { before.value };
        after.log@ == before.log@.push((before.address, true, value as u64))
    } else {
        let value = crate::memory::gicd_read_view(gicr_base + before.address, before.size as int);
        after.value as u64 == value && after.log@ == before.log@.push((before.address, false, value))
    }
}

fn vgicv3_redist_sgi_verified(
    mmio: &mut MMIOAccess,
    gicr_base: usize,
    cpu: usize,
    reg: usize,
) -> HvResult
    requires
        spec_gicr_frame_has_zone(cpu),
    ensures
        redist_sgi_effect(*old(mmio), *final(mmio), gicr_base, cpu, reg),
{
    if gicr_frame_owned_by_current_zone(cpu) {

        if reg == GICR_SGI_BASE + GICR_ICENABLER {
            let maintenance = gicr_maintenance_interrupt_id();
            let doorbell = gicr_sgi_ipi_id();
            mmio.value &= !(1 << maintenance);
            mmio.value &= !(1 << doorbell);
        }

        mmio_perform_access(gicr_base, mmio);
    } else {
        trace!("*** gicv3_gicr_mmio_handler: ignore access to foreign redistributors ***");
    }
    Ok(())
}

pub open spec fn redist_typer_effect(before: MMIOAccess, after: MMIOAccess, gicr_base: usize, cpu: usize, reg: usize) -> bool {
    let value = if before.is_write { before.value as u64 } else {
        crate::memory::gicd_read_view(gicr_base + before.address, before.size as int)
    };
    &&& after.log@ == before.log@.push((before.address, before.is_write, value))
    &&& if spec_gicr_typer_last(cpu) && reg == GICR_TYPER {
        after.value == value as usize | GICR_TYPER_LAST
    } else { after.value as u64 == value }
}

fn vgicv3_redist_typer_verified(
    mmio: &mut MMIOAccess,
    gicr_base: usize,
    cpu: usize,
    reg: usize,
) -> HvResult
    requires
        cpu < MAX_CPU_NUM,
    ensures
        redist_typer_effect(*old(mmio), *final(mmio), gicr_base, cpu, reg),
{

    mmio_perform_access(gicr_base, mmio);
    if gicr_typer_last(cpu) && reg == GICR_TYPER {
        mmio.value |= GICR_TYPER_LAST;
    }
    Ok(())
}

pub uninterp spec fn host_gicr_base_view(cpu: usize) -> usize;

pub assume_specification[crate::device::irqchip::gicv3::host_gicr_base](cpu: usize) -> (base: usize)
    requires cpu < MAX_CPU_NUM,
    ensures base == host_gicr_base_view(cpu),
;

pub open spec fn redist_sgi_reg(reg: usize) -> bool {
    reg == GICR_STATUSR
            || reg == GICR_WAKER
            || reg == GICR_SGI_BASE + GICR_ISENABLER
            || reg == GICR_SGI_BASE + GICR_ICENABLER
            || reg == GICR_SGI_BASE + GICR_ISPENDR
            || reg == GICR_SGI_BASE + GICR_ICPENDR
            || reg == GICR_SGI_BASE + GICR_ISACTIVER
            || reg == GICR_SGI_BASE + GICR_ICACTIVER
            || in_reg_range((GICR_SGI_BASE + GICR_IPRIORITYR) as usize, 8, 4, reg)
            || in_reg_range((GICR_SGI_BASE + GICR_ICFGR) as usize, 2, 4, reg)
}

pub fn vgicv3_redist_handler(mmio: &mut MMIOAccess, cpu: usize) -> HvResult
    requires
        cpu < MAX_CPU_NUM,
        redist_sgi_reg(mmio.address) ==> spec_gicr_frame_has_zone(cpu),
    ensures
        old(mmio).address == GICR_CTLR ==> redist_ctlr_effect(*old(mmio), *final(mmio), host_gicr_base_view(cpu), cpu),
        old(mmio).address == GICR_TYPER || old(mmio).address == GICR_TYPER + 4 ==>
            redist_typer_effect(*old(mmio), *final(mmio), host_gicr_base_view(cpu), cpu, old(mmio).address),
        redist_sgi_reg(old(mmio).address) ==> redist_sgi_effect(*old(mmio), *final(mmio), host_gicr_base_view(cpu), cpu, old(mmio).address),
{
    trace!("gicr({}) mmio = {:#x?}", cpu, mmio);
    let gicr_base = host_gicr_base(cpu);
    match mmio.address {
        GICR_CTLR => {

            let _ = vgicv3_redist_ctlr_verified(mmio, gicr_base, cpu);
        }
        reg if reg == GICR_TYPER || reg == GICR_TYPER + 0x4 => {

            let _ = vgicv3_redist_typer_verified(mmio, gicr_base, cpu, reg);
        }
        reg if reg == GICR_STATUSR
            || reg == GICR_WAKER
            || reg == GICR_SGI_BASE + GICR_ISENABLER
            || reg == GICR_SGI_BASE + GICR_ICENABLER
            || reg == GICR_SGI_BASE + GICR_ISPENDR
            || reg == GICR_SGI_BASE + GICR_ICPENDR
            || reg == GICR_SGI_BASE + GICR_ISACTIVER
            || reg == GICR_SGI_BASE + GICR_ICACTIVER
            || reg_range(GICR_SGI_BASE + GICR_IPRIORITYR, 8, 4).contains(&reg)
            || reg_range(GICR_SGI_BASE + GICR_ICFGR, 2, 4).contains(&reg) =>
        {

            let _ = vgicv3_redist_sgi_verified(mmio, gicr_base, cpu, reg);
        }
        _ => redist_misc_access(mmio, gicr_base),
    }
    HvResult::Ok(())
}

#[verifier::external_body]
fn redist_misc_access(mmio: &mut MMIOAccess, gicr_base: usize) {
    match mmio.address {
        GICR_IIDR | 0xffd0..=0xfffc => {

            mmio_perform_access(gicr_base, mmio);
        }
        GICR_PENDBASER => {

            mmio_perform_access(gicr_base, mmio);
            if mmio.is_write {
                trace!("write pending tbl base : 0x{:x}", mmio.value);
            } else {
                trace!("read pending tbl base : 0x{:x}", mmio.value);
            }
        }
        GICR_PROPBASER => {

            if mmio.is_write {
                set_prop_baser(mmio.value);
                trace!("write prop tbl base : 0x{:x}!", mmio.value);
            } else {
                mmio.value = read_prop_baser();
                trace!("read prop tbl base : 0x{:x}", mmio.value);
            }
        }
        GICR_SYNCR => {
            mmio.value = 0;
        }
        GICR_SETLPIR => {
            mmio_perform_access(gicr_base, mmio);
        }
        reg if reg == GICR_CLRLPIR || reg == GICR_INVALLR => {
            mmio_perform_access(gicr_base, mmio);
        }
        GICR_INVLPIR => {

            enable_one_lpi((mmio.value & 0xffffffff) - 8192);
        }
        _ => {}
    }
}

}

verus! {

fn vgicv3_handle_irq_ops(mmio: &mut MMIOAccess, irq: u32) -> HvResult
    ensures

        !spec_irq_ops_passthrough(irq) ==> *final(mmio) == *old(mmio),

        spec_irq_ops_passthrough(irq) && old(mmio).is_write ==> final(mmio).log@
            == old(mmio).log@.push((old(mmio).address, true, old(mmio).value as u64)),

        spec_irq_ops_passthrough(irq) && !old(mmio).is_write ==> final(mmio).log@
            == old(mmio).log@.push(
            (
                old(mmio).address,
                false,
                crate::memory::gicd_read_view(
                    host_gicd_base_view() + old(mmio).address,
                    old(mmio).size as int,
                ),
            ),
        ),
        spec_irq_ops_passthrough(irq) && !old(mmio).is_write ==> final(mmio).value as u64
            == crate::memory::gicd_read_view(
            host_gicd_base_view() + old(mmio).address,
            old(mmio).size as int,
        ),
{
    let zone = this_zone();
    let zone_r = zone.read();

    let zone_r = &*zone_r;
    proof {
        crate::zone::axiom_zone_bitmap_tie(zone_r);
    }
    if !is_spi(irq) || !zone_r.irq_in_zone(irq) {
        debug!(
            "gicd-mmio: skip irq {} access, reg = {:#x?}",
            irq, mmio.address
        );
        return Ok(());
    }

    mmio_perform_access(host_gicd_base(), mmio);

    Ok(())
}

}

verus! {

#[verifier::external_body]
fn unsupported_mmio_access(reg: usize) -> ! {
    todo!("vgicv3_dist_misc_access: MMIO.Address = {:#x?}", reg)
}

fn vgicv3_dist_misc_access(mmio: &mut MMIOAccess, gicd_base: usize) -> HvResult
    ensures

        !old(mmio).is_write && gicd_readonly_reg(old(mmio).address) ==> final(mmio).log@
            == old(mmio).log@.push(
            (
                old(mmio).address,
                false,
                crate::memory::gicd_read_view(
                    gicd_base + old(mmio).address,
                    old(mmio).size as int,
                ),
            ),
        ),

        !old(mmio).is_write && gicd_readonly_reg(old(mmio).address) ==> final(mmio).value as u64
            == crate::memory::gicd_read_view(
            gicd_base + old(mmio).address,
            old(mmio).size as int,
        ),

        old(mmio).is_write && gicd_readonly_reg(old(mmio).address) ==> final(mmio).log@
            == old(mmio).log@,

        old(mmio).is_write && gicd_readonly_reg(old(mmio).address) ==> final(mmio).value
            == old(mmio).value,
{
    let reg = mmio.address;

    let c1 = reg_range(GICDV3_PIDR0, 4, 4).contains(&reg);
    let c2 = reg_range(GICDV3_PIDR4, 4, 4).contains(&reg);
    let c3 = reg_range(GICDV3_CIDR0, 4, 4).contains(&reg);
    let c4 = reg == GICD_CTLR;
    let c5 = reg == GICD_TYPER;
    let c6 = reg == GICD_IIDR;
    let c7 = reg == GICD_TYPER2;
    proof {
        lemma_reg_range(GICDV3_PIDR0, 4, 4, reg, c1);
        lemma_reg_range(GICDV3_PIDR4, 4, 4, reg, c2);
        lemma_reg_range(GICDV3_CIDR0, 4, 4, reg, c3);
    }
    if c1 || c2 || c3 || c4 || c5 || c6 || c7
    {
        if !mmio.is_write {

            mmio_perform_access(gicd_base, mmio);
        }
    } else {

        unsupported_mmio_access(reg)
    }

    Ok(())
}

pub fn vgicv3_dist_handler(mmio: &mut MMIOAccess, _arg: usize) -> HvResult
    requires
        !mmio.is_write ==> mmio.value == 0,
    ensures
        gicd_masked_dispatch(*old(mmio), *final(mmio)),
        in_reg_range(GICD_ITARGETSR, 1024, 1, old(mmio).address) ==>
            gicd_routing_effect(*old(mmio), *final(mmio), (old(mmio).address - GICD_ITARGETSR) as u32),
        in_reg_range(GICD_IROUTER, 1024, 8, old(mmio).address)
            && (!old(mmio).is_write || !cfg!(all(dwc_pcie, dwc_msi))) ==>
            gicd_routing_effect(*old(mmio), *final(mmio), ((old(mmio).address - GICD_IROUTER) / 8) as u32),

        gicd_igrpmodr_reg(old(mmio).address) ==> final(mmio).log@ == old(mmio).log@,

        !old(mmio).is_write && gicd_igrpmodr_reg(old(mmio).address) ==> final(mmio).value == 0,

        !old(mmio).is_write && gicd_readonly_reg(old(mmio).address) ==> final(mmio).log@
            == old(mmio).log@.push(
            (
                old(mmio).address,
                false,
                crate::memory::gicd_read_view(
                    host_gicd_base_view() + old(mmio).address,
                    old(mmio).size as int,
                ),
            ),
        ),

        !old(mmio).is_write && gicd_readonly_reg(old(mmio).address) ==> final(mmio).value as u64
            == crate::memory::gicd_read_view(
            host_gicd_base_view() + old(mmio).address,
            old(mmio).size as int,
        ),

        old(mmio).is_write && gicd_readonly_reg(old(mmio).address) ==> final(mmio).log@
            == old(mmio).log@,

        old(mmio).is_write && gicd_readonly_reg(old(mmio).address) ==> final(mmio).value
            == old(mmio).value,
{
    trace!("gicd mmio = {:#x?}", mmio);
    let gicd_base = host_gicd_base();
    let reg = mmio.address;

    let g_irouter = reg_range(GICD_IROUTER, 1024, 8).contains(&reg);
    let g_itargetsr = reg_range(GICD_ITARGETSR, 1024, 1).contains(&reg);
    let g_icenabler = reg_range(GICD_ICENABLER, 32, 4).contains(&reg);
    let g_isenabler = reg_range(GICD_ISENABLER, 32, 4).contains(&reg);
    let g_icpendr = reg_range(GICD_ICPENDR, 32, 4).contains(&reg);
    let g_ispendr = reg_range(GICD_ISPENDR, 32, 4).contains(&reg);
    let g_icactiver = reg_range(GICD_ICACTIVER, 32, 4).contains(&reg);
    let g_isactiver = reg_range(GICD_ISACTIVER, 32, 4).contains(&reg);
    let g_igroup = reg_range(GICD_IGROUPR, 32, 4).contains(&reg);
    let g_icfgr = reg_range(GICD_ICFGR, 64, 4).contains(&reg);
    let g_ipriority = reg_range(GICD_IPRIORITYR, 255, 4).contains(&reg);
    let g_igrpmodr = reg_range(GICD_IGRPMODR, 32, 4).contains(&reg);
    proof {
        lemma_reg_range(GICD_IROUTER, 1024, 8, reg, g_irouter);
        lemma_reg_range(GICD_ITARGETSR, 1024, 1, reg, g_itargetsr);
        lemma_reg_range(GICD_ICENABLER, 32, 4, reg, g_icenabler);
        lemma_reg_range(GICD_ISENABLER, 32, 4, reg, g_isenabler);
        lemma_reg_range(GICD_ICPENDR, 32, 4, reg, g_icpendr);
        lemma_reg_range(GICD_ISPENDR, 32, 4, reg, g_ispendr);
        lemma_reg_range(GICD_ICACTIVER, 32, 4, reg, g_icactiver);
        lemma_reg_range(GICD_ISACTIVER, 32, 4, reg, g_isactiver);
        lemma_reg_range(GICD_IGROUPR, 32, 4, reg, g_igroup);
        lemma_reg_range(GICD_ICFGR, 64, 4, reg, g_icfgr);
        lemma_reg_range(GICD_IPRIORITYR, 255, 4, reg, g_ipriority);
        lemma_reg_range(GICD_IGRPMODR, 32, 4, reg, g_igrpmodr);
    }

    match reg {
        reg if reg_range(GICD_IROUTER, 1024, 8).contains(&reg) => {
            let irq = (reg - GICD_IROUTER) as u32 / 8;

            #[cfg(all(dwc_pcie, dwc_msi))]
            {

                if mmio.is_write && crate::pci::dwc_msi::is_dwc_msi_hwirq(irq) {
                    info!("remap dwc msi hwirq {} to cpu0!", irq);
                    mmio.value = 0;
                }
            }

            vgicv3_handle_irq_ops(mmio, irq)
        }
        reg if reg_range(GICD_ITARGETSR, 1024, 1).contains(&reg) => {
            vgicv3_handle_irq_ops(mmio, (reg - GICD_ITARGETSR) as u32)
        }
        reg if reg_range(GICD_ICENABLER, 32, 4).contains(&reg)
            || reg_range(GICD_ISENABLER, 32, 4).contains(&reg)
            || reg_range(GICD_ICPENDR, 32, 4).contains(&reg)
            || reg_range(GICD_ISPENDR, 32, 4).contains(&reg)
            || reg_range(GICD_ICACTIVER, 32, 4).contains(&reg)
            || reg_range(GICD_ISACTIVER, 32, 4).contains(&reg) =>
        {
            proof {
                lemma_reg_and_masks(reg);
            }
            restrict_bitmask_access(mmio, (reg & 0x7f) / 4, 1, true, gicd_base)
        }
        reg if reg_range(GICD_IGROUPR, 32, 4).contains(&reg) => {
            proof {
                lemma_reg_and_masks(reg);
            }
            restrict_bitmask_access(mmio, (reg & 0x7f) / 4, 1, false, gicd_base)
        }
        reg if reg_range(GICD_ICFGR, 64, 4).contains(&reg) => {
            proof {
                lemma_reg_and_masks(reg);
            }
            restrict_bitmask_access(mmio, (reg & 0xff) / 4, 2, false, gicd_base)
        }
        reg if reg_range(GICD_IPRIORITYR, 255, 4).contains(&reg) => {
            proof {
                lemma_reg_and_masks(reg);
            }
            restrict_bitmask_access(mmio, (reg & 0x3ff) / 4, 8, false, gicd_base)
        }
        reg if reg_range(GICD_IGRPMODR, 32, 4).contains(&reg) => {

            warn!(
                "GICD_IGRPMODR is not supported in hvisor, reg = {:#x?}",
                reg
            );
            Ok(())
        }
        _ => vgicv3_dist_misc_access(mmio, gicd_base),
    }
}

}

pub fn vgicv3_its_handler(mmio: &mut MMIOAccess, _arg: usize) -> HvResult {
    let gits_base = host_gits_base();
    let reg = mmio.address;
    let zone_id = this_zone_id();

    match reg {
        GITS_CTRL => {
            mmio_perform_access(gits_base, mmio);
        }
        GITS_CBASER => {
            if mmio.is_write {
                set_cbaser(mmio.value, zone_id);
            } else {
                mmio.value = read_cbaser(zone_id);
            }
        }

        GITS_BASER => {
            if mmio.is_write {
                set_dt_baser(mmio.value, zone_id);
                if zone_id == 0 {
                    let v_dt_addr = mmio.value & 0xfff_fff_fff_000usize;
                    let phys_dt_trans =
                        unsafe { this_zone().read().gpm().page_table_query(v_dt_addr) };
                    match phys_dt_trans {
                        Ok(p) => {
                            mmio.value &= !0xfff_fff_fff_000usize;
                            mmio.value |= p.0 as usize;
                        }
                        _ => {}
                    }
                    mmio_perform_access(gits_base, mmio);
                }
            } else {
                mmio.value = read_dt_baser(zone_id);
            }
        }
        GITS_COLLECTION_BASER => {
            if mmio.is_write {
                set_ct_baser(mmio.value, zone_id);
                if zone_id == 0 {
                    let v_ct_addr = mmio.value & 0xfff_fff_fff_000usize;
                    let phys_ct_trans =
                        unsafe { this_zone().read().gpm().page_table_query(v_ct_addr) };
                    match phys_ct_trans {
                        Ok(p) => {
                            mmio.value &= !0xfff_fff_fff_000usize;
                            mmio.value |= p.0 as usize;
                        }
                        _ => {}
                    }
                    mmio_perform_access(gits_base, mmio);
                }
            } else {
                mmio.value = read_ct_baser(zone_id);
            }
        }
        GITS_CWRITER => {
            if mmio.is_write {
                set_cwriter(mmio.value, zone_id);
            } else {
                mmio.value = read_cwriter(zone_id);
            }
        }
        GITS_CREADR => {
            mmio.value = read_creadr(zone_id);
        }
        GITS_TYPER => {
            mmio_perform_access(gits_base, mmio);
        }
        _ => {
            mmio_perform_access(gits_base, mmio);
            if mmio.is_write {
                debug!(
                    "write GITS offset: {:#x}, 0x{:016x}",
                    mmio.address, mmio.value
                );
            } else {
                debug!(
                    "read GITS offset: {:#x}, 0x{:016x}",
                    mmio.address, mmio.value
                );
            }
        }
    }
    Ok(())
}
