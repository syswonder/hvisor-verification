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

#![allow(dead_code)]
pub mod gicd;
pub mod gicr;
pub mod gits;
pub mod msix_backend;
pub mod vgic;

use core::arch::asm;
use core::ptr::write_volatile;
use core::sync::atomic::AtomicU64;

use alloc::collections::vec_deque::VecDeque;
use alloc::vec::Vec;
use gicr::init_lpi_prop;
use gits::gits_init;
use spin::{Lazy, Mutex, Once};

use self::gicd::{enable_gic_are_ns, GICD_ICACTIVER, GICD_ICENABLER};
use self::gicr::{enable_ipi, GICR_BASE_LAYOUT};
use crate::arch::aarch64::sysreg::{read_sysreg, smc_arg1, write_sysreg};
use crate::arch::cpu::this_cpu_id;
use crate::arch::zone::GicConfig;
use crate::config::root_zone_config;
use crate::consts::{self, MAX_CPU_NUM};

use crate::device::irqchip::gicv3::gits::gits_reset;
use crate::event::check_events;
use crate::hypercall::SGI_IPI_ID;
use crate::zone::Zone;

use vstd::prelude::*;

pub fn gicc_init() {

    let sdei_ver = unsafe { smc_arg1!(0xc4000020) };

    let _ctlr = read_sysreg!(icc_ctlr_el1);
    write_sysreg!(icc_ctlr_el1, 0x2);

    let pmr = read_sysreg!(icc_pmr_el1);
    write_sysreg!(icc_pmr_el1, 0xf0);

    let _igrpen = read_sysreg!(icc_igrpen1_el1);
    write_sysreg!(icc_igrpen1_el1, 0x1);

    gicv3_clear_pending_irqs();
    let _vtr = read_sysreg!(ich_vtr_el2);
    let vmcr = ((pmr & 0xff) << 24) | (1 << 1);
    write_sysreg!(ich_vmcr_el2, vmcr);
    write_sysreg!(ich_hcr_el2, 0x1);

    info!("gicc init done, sdei_ver = {}", sdei_ver);
}

fn gicv3_clear_pending_irqs() {
    let vtr = read_sysreg!(ich_vtr_el2) as usize;
    let lr_num: usize = (vtr & 0xf) + 1;
    for i in 0..lr_num {
        write_lr_init(i, 0)
    }
    let num_priority_bits = (vtr >> 29) + 1;

    if num_priority_bits >= 5 {
        write_sysreg!(ICH_AP1R0_EL2, 0);
    }
    if num_priority_bits >= 6 {
        write_sysreg!(ICH_AP1R1_EL2, 0);
    }
    if num_priority_bits > 6 {
        write_sysreg!(ICH_AP1R2_EL2, 0);
        write_sysreg!(ICH_AP1R3_EL2, 0);
    }
}

static TIMER_INTERRUPT_COUNTER: AtomicU64 = AtomicU64::new(0);

const TIMER_INTERRUPT_PRINT_INTERVAL: u64 = 50;

fn pending_irq() -> Option<usize> {
    let iar = read_sysreg!(icc_iar1_el1) as usize;
    if iar == 0x3ff {
        None
    } else {
        Some(iar as _)
    }
}

fn deactivate_irq(irq_id: usize) {
    write_sysreg!(icc_eoir1_el1, irq_id as u64);
    if irq_id < 16 || irq_id == 25 {
        write_sysreg!(icc_dir_el1, irq_id as u64);
    }
}

verus! {

pub uninterp spec fn spec_iar_at(index: int) -> int;
pub uninterp spec fn spec_check_events_at(index: int) -> bool;

pub open spec fn spec_route_push(
    log: Seq<(usize, bool)>,
    index: int,
    irq_id: usize,
) -> Seq<(usize, bool)> {
    match direct_injection(index, irq_id) {
        Some(hw) => log.push((irq_id, hw)),
        None => log,
    }
}

pub open spec fn direct_injection(index: int, irq_id: usize) -> Option<bool> {
    if irq_id < 8 && !(irq_id == 7 && spec_check_events_at(index)) {
        Some(false)
    } else if irq_id >= 16 && irq_id != 25 {
        Some(true)
    } else {
        None
    }
}

pub open spec fn spec_route_injections(acks: Seq<usize>) -> Seq<(usize, bool)>
    decreases acks.len(),
{
    if acks.len() == 0 {
        Seq::empty()
    } else {
        spec_route_push(
            spec_route_injections(acks.subrange(0, acks.len() - 1)),
            acks.len() - 1,
            acks[acks.len() - 1],
        )
    }
}

pub open spec fn spec_deactivate_push(log: Seq<(u8, usize)>, irq_id: usize) -> Seq<(u8, usize)> {
    if irq_id < 16 || irq_id == 25 {
        log.push((0u8, irq_id)).push((1u8, irq_id))
    } else {
        log.push((0u8, irq_id))
    }
}

pub open spec fn spec_deactivate_writes(acks: Seq<usize>) -> Seq<(u8, usize)>
    decreases acks.len(),
{
    if acks.len() == 0 {
        Seq::empty()
    } else {
        spec_deactivate_push(
            spec_deactivate_writes(acks.subrange(0, acks.len() - 1)),
            acks[acks.len() - 1],
        )
    }
}

proof fn lemma_irq_logs_push(acks: Seq<usize>, irq_id: usize)
    ensures
        spec_route_injections(acks.push(irq_id)) == spec_route_push(
            spec_route_injections(acks),
            acks.len() as int,
            irq_id,
        ),
        spec_deactivate_writes(acks.push(irq_id)) == spec_deactivate_push(
            spec_deactivate_writes(acks),
            irq_id,
        ),
{
    reveal_with_fuel(spec_route_injections, 2);
    reveal_with_fuel(spec_deactivate_writes, 2);
    assert(acks.push(irq_id).subrange(0, acks.len() as int) == acks);
    assert(acks.push(irq_id)[acks.len() as int] == irq_id);
}

pub open spec fn spec_iar_sequence_valid() -> bool {
    forall|i: int| 0 <= i && spec_iar_at(i) != 0x3ff ==>
        0 <= spec_iar_at(i) && spec_iar_at(i) < 1024
}

#[verifier::external_body]
fn pending_irq_at(Ghost(acks): Ghost<Seq<usize>>) -> (r: Option<usize>)
    ensures
        r.is_Some() == (spec_iar_at(acks.len() as int) != 0x3ff),
        r.is_Some() ==> r.unwrap() as int == spec_iar_at(acks.len() as int),
{
    pending_irq()
}

#[verifier::external_body]
fn check_events_at(Ghost(acks): Ghost<Seq<usize>>) -> (r: bool)
    ensures
        r == spec_check_events_at((acks.len() - 1) as int),
{
    check_events()
}

#[verifier::external_body]
fn timer_interrupt_action() {
    TIMER_INTERRUPT_COUNTER.fetch_add(1, core::sync::atomic::Ordering::SeqCst);
    if TIMER_INTERRUPT_COUNTER.load(core::sync::atomic::Ordering::SeqCst)
        % TIMER_INTERRUPT_PRINT_INTERVAL
        == 0
    {
        trace!(
            "Virtual timer interrupt, counter = {}",
            TIMER_INTERRUPT_COUNTER.load(core::sync::atomic::Ordering::SeqCst)
        );
    }
}

#[verifier::external_body]
fn sgi_ipi_id_mod() -> (r: u64)
    ensures
        r == 7,
{
    SGI_IPI_ID
}

fn deactivate_irq_logged(
    irq_id: usize,
    Ghost(writes): Ghost<Seq<(u8, usize)>>,
) -> (r: Ghost<Seq<(u8, usize)>>)
    ensures
        r@ == spec_deactivate_push(writes, irq_id),
{
    let ghost mut w = writes;
    write_sysreg!(icc_eoir1_el1, irq_id as u64);
    proof {
        w = w.push((0u8, irq_id));
    }
    if irq_id < 16 || irq_id == 25 {
        write_sysreg!(icc_dir_el1, irq_id as u64);
        proof {
            w = w.push((1u8, irq_id));
        }
    }
    Ghost(w)
}

pub enum InjectionOutcome {
    Matched(int),
    Written(int),
    Queued,
}

pub open spec fn injection_effect(
    before: Gicv3Model, after: Gicv3Model, irq: usize, hw: bool, outcome: InjectionOutcome,
) -> bool {
    let cpu = crate::verus::context::current_cpu();
    let empty = crate::verus::hw::sysreg_view("ich_elrsr_el2"@);
    &&& before.wf() && after.wf()
    &&& 0 <= cpu < before.queues.len()
    &&& match outcome {
        InjectionOutcome::Matched(i) => {
            &&& 0 <= i < spec_lr_num() && (1u64 << i) & empty == 0
            &&& lr_matches_vintid(cpu, i, irq)
            &&& after == before
        },
        InjectionOutcome::Written(i) => {
            &&& 0 <= i < spec_lr_num() && (1u64 << i) & empty != 0
            &&& lr_format_ok(after.lrs[i], irq as u64, hw && irq >= 16)
            &&& after.lrs == before.lrs.update(i, after.lrs[i])
            &&& after.queues == before.queues && after.uie == before.uie
        },
        InjectionOutcome::Queued => {
            &&& forall|i: int| 0 <= i < spec_lr_num() ==>
                (1u64 << i) & empty == 0 && !lr_matches_vintid(cpu, i, irq)
            &&& after.queues == before.queues.update(cpu, before.queues[cpu].push((irq, hw)))
            &&& after.uie == before.uie.update(cpu, true) && after.lrs == before.lrs
        },
    }
}

pub open spec fn maintenance_effect(before: Gicv3Model, after: Gicv3Model) -> bool {
    let cpu = crate::verus::context::current_cpu();
    &&& before.wf() && after.wf()
    &&& 0 <= cpu < before.queues.len()
    &&& after.uie[cpu] == (after.queues[cpu].len() > 0)
    &&& forall|v: usize| vintid_count(after.queues[cpu], v) <= vintid_count(before.queues[cpu], v)
}

pub enum IrqDispatch {
    Skipped,
    Injection(Gicv3Model, Gicv3Model, InjectionOutcome),
    Maintenance(Gicv3Model, Gicv3Model),
}

pub open spec fn dispatch_ok(index: int, irq: usize, action: IrqDispatch) -> bool {
    match action {
        IrqDispatch::Skipped => irq != 25 && direct_injection(index, irq) is None,
        IrqDispatch::Maintenance(before, after) => irq == 25 && maintenance_effect(before, after),
        IrqDispatch::Injection(before, after, outcome) => match direct_injection(index, irq) {
            Some(hw) => injection_effect(before, after, irq, hw, outcome),
            None => false,
        },
    }
}

pub struct IrqBatch {
    pub acks: Seq<usize>,
    pub writes: Seq<(u8, usize)>,
    pub injects: Seq<(usize, bool)>,
    pub dispatches: Seq<IrqDispatch>,
}

impl IrqBatch {
    pub open spec fn complete(self) -> bool {
        &&& spec_iar_at(self.acks.len() as int) == 0x3ff
        &&& self.writes == spec_deactivate_writes(self.acks)
        &&& self.injects == spec_route_injections(self.acks)
        &&& self.dispatches.len() == self.acks.len()
        &&& forall|i: int| 0 <= i < self.acks.len() ==> {
            &&& #[trigger] self.acks[i] as int == spec_iar_at(i)
            &&& self.acks[i] != 0x3ff
            &&& dispatch_ok(i, self.acks[i], self.dispatches[i])
        }
    }
}

fn refresh_lrs_verified(Ghost(m): Ghost<Gicv3Model>) -> (r: Ghost<Gicv3Model>)
    requires
        m.wf(),
    ensures
        r@.wf(),
        r@.queues == m.queues,
        r@.uie == m.uie,
        r@.lrs.len() == spec_lr_num(),
        forall|i: int| 0 <= i < spec_lr_num() ==> r@.lrs[i] == lr_view(
            crate::verus::context::current_cpu(),
            i,
        ),
{
    let vtr = read_sysreg!(ich_vtr_el2) as usize;
    proof {
        lemma_mask15(vtr);
    }
    let lr_num: usize = (vtr & 0xf) + 1;
    let ghost mut m_cur = m;
    for i in 0..lr_num
        invariant
            lr_num >= 1 && lr_num <= 16,
            lr_num as int == spec_lr_num(),
            vtr == crate::verus::hw::sysreg_view("ich_vtr_el2"@) as usize,
            m_cur.wf(),
            m_cur.queues == m.queues,
            m_cur.uie == m.uie,
            m_cur.lrs.len() == spec_lr_num(),
            forall|j: int| 0 <= j < i ==> m_cur.lrs[j] == lr_view(
                crate::verus::context::current_cpu(),
                j,
            ),
    {
        let val = read_lr(i);
        proof {
            m_cur = Gicv3Model {
                queues: m_cur.queues,
                uie: m_cur.uie,
                lrs: m_cur.lrs.update(i as int, val),
            };
        }
    }
    Ghost(m_cur)
}

#[verifier::exec_allows_no_decreases_clause]
fn gicv3_handle_irq_el1_verified() -> (r: Ghost<IrqBatch>)
    requires
        spec_iar_sequence_valid(),
    ensures
        r@.complete(),
{
    let ghost mut acks = Seq::empty();
    let ghost mut writes = Seq::empty();
    let ghost mut injects = Seq::empty();
    let ghost mut dispatches: Seq<IrqDispatch> = Seq::empty();
    loop
        invariant
            spec_iar_sequence_valid(),
            dispatches.len() == acks.len(),
            forall|i: int| 0 <= i < acks.len() ==> {
                &&& #[trigger] acks[i] as int == spec_iar_at(i)
                &&& acks[i] != 0x3ff
                &&& dispatch_ok(i, acks[i], dispatches[i])
            },
            writes == spec_deactivate_writes(acks),
            injects == spec_route_injections(acks),
    {
        let next = pending_irq_at(Ghost(acks));
        match next {
            Some(irq_id) => {
                let ghost mut dispatch = IrqDispatch::Skipped;
                let ghost old_acks = acks;
                let ghost old_writes = writes;
                let ghost old_injects = injects;
                proof {
                    assert(irq_id as int == spec_iar_at(acks.len() as int));
                    assert(irq_id < 1024);
                    acks = acks.push(irq_id);
                }
                if irq_id < 8 {
                    trace!("sgi get {}, try to handle...", irq_id);
                    let Ghost(w1) = deactivate_irq_logged(irq_id, Ghost(writes));
                    proof {
                        writes = w1;
                    }
                    let mut ipi_handled = false;
                    if irq_id == sgi_ipi_id_mod() as _ {
                        ipi_handled = check_events_at(Ghost(acks));
                    }
                    if !ipi_handled {
                        trace!("sgi get {}, inject", irq_id);
                        let (_, Ghost(action)) = inject_irq_with_outcome(irq_id, false);
                        proof {
                            dispatch = action;
                            injects = injects.push((irq_id, false));
                        }
                    }
                } else if irq_id < 16 {
                    warn!("skip sgi {}", irq_id);
                    let Ghost(w1) = deactivate_irq_logged(irq_id, Ghost(writes));
                    proof {
                        writes = w1;
                    }
                } else {
                    #[cfg(all(dwc_pcie, dwc_msi))]
                    let mut is_dwc_msi_irq = false;

                    if irq_id == 27 {

                        timer_interrupt_action();
                    } else if irq_id == 25 {

                        let Ghost(action) = handle_maintenace_interrupt();
                        proof { dispatch = action; }
                    } else if irq_id > 31 {

                        trace!("*** get spi_irq id = {}", irq_id);

                        #[cfg(all(dwc_pcie, dwc_msi))]
                        {
                            if let Some(domain_id) =
                                crate::pci::dwc_msi::get_domain_id_by_irq(irq_id as u32)
                            {
                                is_dwc_msi_irq = true;
                                crate::pci::dwc_msi::dwc_msi_transfer_and_inject(domain_id, irq_id);
                            }
                        }
                    } else {
                        warn!("not konw irq id = {}", irq_id);
                    }

                    #[cfg(all(dwc_pcie, dwc_msi))]
                    if irq_id != 25 && !is_dwc_msi_irq {
                        let (_, Ghost(action)) = inject_irq_with_outcome(irq_id, true);
                        proof {
                            dispatch = action;
                            injects = injects.push((irq_id, true));
                        }
                    }

                    #[cfg(not(all(dwc_pcie, dwc_msi)))]
                    if irq_id != 25 {
                        let (_, Ghost(action)) = inject_irq_with_outcome(irq_id, true);
                        proof {
                            dispatch = action;
                            injects = injects.push((irq_id, true));
                        }
                    }

                    let Ghost(w1) = deactivate_irq_logged(irq_id, Ghost(writes));
                    proof {
                        writes = w1;
                    }
                }
                proof {
                    assert(dispatch_ok(old_acks.len() as int, irq_id, dispatch));
                    dispatches = dispatches.push(dispatch);
                    lemma_irq_logs_push(old_acks, irq_id);
                    assert(injects == spec_route_push(old_injects, old_acks.len() as int, irq_id));
                    assert(writes == spec_deactivate_push(old_writes, irq_id));
                    assert(injects == spec_route_injections(acks));
                    assert(writes == spec_deactivate_writes(acks));
                }
            },
            None => {
                return Ghost(IrqBatch { acks, writes, injects, dispatches });
            },
        }
    }
}

pub fn irqchip_handle_irq1() -> (batch: Ghost<IrqBatch>)
    requires spec_iar_sequence_valid(),
    ensures batch@.complete(),
{
    trace!("irq from el1");
    crate::device::irqchip::gic_handle_irq()
}

pub fn gicv3_handle_irq_el1() -> (r: Ghost<IrqBatch>)
    requires
        spec_iar_sequence_valid(),
    ensures
        r@.complete(),
{
    let pending_irqs = PENDING_VIRQS.get().unwrap();
    let ghost m0;
    vstd::invariant::open_atomic_invariant!(pending_irqs.inv.borrow() => inner => {
        proof {
            m0 = inner@;
        }
    });
    let Ghost(m1) = refresh_lrs_verified(Ghost(m0));
    vstd::invariant::open_atomic_invariant!(pending_irqs.inv.borrow() => inner => {
        proof {
            inner = Ghost(m1);
        }
    });
    let batch = gicv3_handle_irq_el1_verified();
    trace!("handle done");
    batch
}

#[verifier::bit_vector]
proof fn lemma_sgi1r_value(
    aff3: u64,
    aff2: u64,
    aff1: u64,
    aff0: u64,
    irm: u64,
    sgi_id: u64,
    target_list: u64,
    val: u64,
)
    requires
        aff0 < 16,
        irm == 0,
        target_list == 1u64 << aff0,
        val == (aff1 << 16) | (aff2 << 32) | (aff3 << 48) | irm | sgi_id | target_list,
    ensures
        val == (aff1 << 16) | (aff2 << 32) | (aff3 << 48) | sgi_id | (1u64 << aff0),
{
}

pub fn gic_send_event_verified(cpu_id: u64, sgi_num: u64) -> (r: u64)
    requires
        cpu_id < MAX_CPU_NUM as u64,
        sgi_num < 16,
        crate::verus::context::spec_mpidr_affinity(cpu_id).3 < 16,
    ensures
        r == (crate::verus::context::spec_mpidr_affinity(cpu_id).2 << 16)
            | (crate::verus::context::spec_mpidr_affinity(cpu_id).1 << 32)
            | (crate::verus::context::spec_mpidr_affinity(cpu_id).0 << 48)
            | (sgi_num << 24)
            | (1u64 << crate::verus::context::spec_mpidr_affinity(cpu_id).3),
{
    let (aff3, aff2, aff1, aff0) = crate::arch::cpu::cpuid_to_mpidr_affinity(cpu_id);
    proof {
        assert(aff0 < 16);
    }
    let target_list = 1 << aff0;
    let irm: u64 = 0 << 40;
    let sgi_id: u64 = sgi_num << 24;
    let val: u64 = (aff1 << 16) | (aff2 << 32) | (aff3 << 48) | irm | sgi_id | target_list;
    proof {
        assert(0u64 << 40 == 0) by (bit_vector);
        assert(irm == 0);
        lemma_sgi1r_value(aff3, aff2, aff1, aff0, irm, sgi_id, target_list, val);
    }
    write_sysreg!(icc_sgi1r_el1, val);
    debug!("write sgi sys value = {:#x}", val);
    val
}

}

verus! {

#[verifier::external_body]
fn read_lr(id: usize) -> (r: u64)
    requires
        id < 16,
    ensures
        r == lr_view(crate::verus::context::current_cpu(), id as int),
{
    let id = id as u64;
    match id {

        0 => read_sysreg!(ich_lr0_el2),
        1 => read_sysreg!(ich_lr1_el2),
        2 => read_sysreg!(ich_lr2_el2),
        3 => read_sysreg!(ich_lr3_el2),
        4 => read_sysreg!(ich_lr4_el2),
        5 => read_sysreg!(ich_lr5_el2),
        6 => read_sysreg!(ich_lr6_el2),
        7 => read_sysreg!(ich_lr7_el2),
        8 => read_sysreg!(ich_lr8_el2),
        9 => read_sysreg!(ich_lr9_el2),
        10 => read_sysreg!(ich_lr10_el2),
        11 => read_sysreg!(ich_lr11_el2),
        12 => read_sysreg!(ich_lr12_el2),
        13 => read_sysreg!(ich_lr13_el2),
        14 => read_sysreg!(ich_lr14_el2),
        15 => read_sysreg!(ich_lr15_el2),
        _ => {
            error!("lr over");
            loop {}
        }
    }
}

#[verifier::external_body]
fn write_lr(id: usize, val: u64, Ghost(m): Ghost<Gicv3Model>) -> (r: Ghost<Gicv3Model>)
    requires
        id < 16,
        m.wf(),
        (id as int) < m.lrs.len(),
    ensures
        r@.wf(),
        r@.lrs == m.lrs.update(id as int, val),
        r@.queues == m.queues,
        r@.uie == m.uie,
{

    let ghost r_m = Gicv3Model {
        queues: m.queues,
        uie: m.uie,
        lrs: m.lrs.update(id as int, val),
    };
    let id = id as u64;
    match id {
        0 => write_sysreg!(ich_lr0_el2, val),
        1 => write_sysreg!(ich_lr1_el2, val),
        2 => write_sysreg!(ich_lr2_el2, val),
        3 => write_sysreg!(ich_lr3_el2, val),
        4 => write_sysreg!(ich_lr4_el2, val),
        5 => write_sysreg!(ich_lr5_el2, val),
        6 => write_sysreg!(ich_lr6_el2, val),
        7 => write_sysreg!(ich_lr7_el2, val),
        8 => write_sysreg!(ich_lr8_el2, val),
        9 => write_sysreg!(ich_lr9_el2, val),
        10 => write_sysreg!(ich_lr10_el2, val),
        11 => write_sysreg!(ich_lr11_el2, val),
        12 => write_sysreg!(ich_lr12_el2, val),
        13 => write_sysreg!(ich_lr13_el2, val),
        14 => write_sysreg!(ich_lr14_el2, val),
        15 => write_sysreg!(ich_lr15_el2, val),
        _ => {
            error!("lr over");
            loop {}
        }
    }
    Ghost(r_m)
}

#[verifier::external_body]
fn write_lr_init(id: usize, val: u64)
    requires
        id < 16,
{
    let ghost m = Gicv3Model {
        queues: Seq::empty(),
        uie: Seq::empty(),
        lrs: Seq::empty(),
    };
    write_lr(id, val, Ghost(m));
}

}

verus! {

exec static PENDING_VIRQS: Once<PendingIrqs> = Once::new();

}
pub const MAINTENACE_INTERRUPT: u64 = 25;

verus! {

pub open spec fn irq_elem_ok(irq_id: usize, is_hardware: bool) -> bool {
    &&& irq_id <= u32::MAX as usize
    &&& (is_hardware ==> irq_id < 1024)
}

pub struct Gicv3Model {

    pub queues: Seq<Seq<(usize, bool)>>,

    pub uie: Seq<bool>,

    pub lrs: Seq<u64>,
}

impl Gicv3Model {

    pub open spec fn wf(&self) -> bool {
        &&& self.queues.len() == crate::consts::MAX_CPU_NUM as int
        &&& self.uie.len() == crate::consts::MAX_CPU_NUM as int
        &&& self.lrs.len() == spec_lr_num()
        &&& forall|i: int, j: int|
            0 <= i < self.queues.len() && 0 <= j < self.queues[i].len() ==> irq_elem_ok(
                self.queues[i][j].0,
                self.queues[i][j].1,
            )
    }

    pub open spec fn empty() -> Self {
        Gicv3Model {
            queues: Seq::new(crate::consts::MAX_CPU_NUM as nat, |_i| Seq::empty()),
            uie: Seq::new(crate::consts::MAX_CPU_NUM as nat, |_i| false),
            lrs: Seq::new(spec_lr_num() as nat, |_i| 0u64),
        }
    }

    pub proof fn lemma_empty_wf()
        ensures
            Gicv3Model::empty().wf(),

            forall|i: int|
                0 <= i < Gicv3Model::empty().queues.len() ==> (
                    Gicv3Model::empty().queues[i].len() == 0
                        <==> Gicv3Model::empty().uie[i] == false
                ),
    {
    }
}

pub open spec fn vintid_count(q: Seq<(usize, bool)>, v: usize) -> nat
    decreases q.len(),
{
    if q.len() == 0 {
        0
    } else {
        vintid_count(q.subrange(1, q.len() as int), v) + if q[0].0 == v {
            1nat
        } else {
            0nat
        }
    }
}

proof fn lemma_vintid_count_push(q: Seq<(usize, bool)>, e: (usize, bool), v: usize)
    ensures
        vintid_count(q.push(e), v) == vintid_count(q, v) + if e.0 == v {
            1nat
        } else {
            0nat
        },
    decreases q.len(),
{
    reveal_with_fuel(vintid_count, 3);
    if q.len() > 0 {
        lemma_vintid_count_push(q.subrange(1, q.len() as int), e, v);
        assert(
            q.push(e).subrange(1, q.push(e).len() as int) =~= q.subrange(1, q.len() as int).push(e)
        );
        assert(q.push(e)[0] == q[0]);
    }
}

pub struct Gicv3InvPred;

impl vstd::invariant::InvariantPredicate<(), Ghost<Gicv3Model>> for Gicv3InvPred {
    open spec fn inv(k: (), v: Ghost<Gicv3Model>) -> bool {
        &&& v@.wf()

        &&& forall|i: int|
            0 <= i < v@.queues.len() ==> (v@.queues[i].len() == 0 <==> v@.uie[i] == false)
    }
}

struct PendingIrqs {
    inner: Vec<Mutex<VecDeque<(usize, bool)>>>,
    inv: Tracked<vstd::invariant::AtomicInvariant<(), Ghost<Gicv3Model>, Gicv3InvPred>>,
}

axiom fn axiom_queue_tie(dq: &VecDeque<(usize, bool)>, m: Ghost<Gicv3Model>)
    ensures
        dq@ == m@.queues[crate::verus::context::current_cpu()],
;

axiom fn axiom_pending_virqs_wf(p: &PendingIrqs)
    ensures
        p.inner@.len() == crate::consts::MAX_CPU_NUM as int,
;

impl PendingIrqs {

    fn new(max_cpus: usize) -> Self {
        let mut vs = vec![];
        for _ in 0..max_cpus {
            let v = Mutex::new(VecDeque::new());
            vs.push(v)
        }

        let ghost model = Gicv3Model::empty();
        proof {
            Gicv3Model::lemma_empty_wf();
        }
        let tracked inv = vstd::invariant::AtomicInvariant::new((), Ghost(model), 0int);
        Self { inner: vs, inv: Tracked(inv) }
    }

    fn add_irq(
        &self,
        irq_id: usize,
        is_hardware: bool,
        Ghost(m): Ghost<Gicv3Model>,
    ) -> (r: (Option<()>, Ghost<Gicv3Model>))
        requires
            self.inner@.len() == crate::consts::MAX_CPU_NUM as int,
            m.wf(),
            irq_elem_ok(irq_id, is_hardware),
        ensures
            r.1@.wf(),
            r.0.is_Some() <==> 0 <= crate::verus::context::current_cpu()
                && crate::verus::context::current_cpu() < self.inner@.len() as int,
            r.0.is_Some() ==> r.1@.queues == m.queues.update(
                crate::verus::context::current_cpu(),
                m.queues[crate::verus::context::current_cpu()].push((irq_id, is_hardware)),
            ),

            r.0.is_Some() ==> r.1@.uie == m.uie,

            r.0.is_Some() ==> r.1@.lrs == m.lrs,
            r.0.is_None() ==> r.1@ == m,
    {
        let ghost mut m = m;
        let r = match self.inner.get(this_cpu_id()) {
            Some(pending_irqs) => {
                let mut irqs = pending_irqs.lock();

                let irqs = &mut *irqs;
                proof {
                    broadcast use vstd::slice::group_slice_axioms;
                    crate::verus::context::axiom_context_bounded();
                    axiom_queue_tie(&*irqs, Ghost(m));
                }
                irqs.push_back((irq_id, is_hardware));
                proof {
                    let ghost q = m.queues;
                    m = Gicv3Model {
                        queues: q.update(crate::verus::context::current_cpu(), irqs@),
                        uie: m.uie,
                        lrs: m.lrs,
                    };
                }
                Some(())
            }
            _ => None,
        };
        (r, Ghost(m))
    }

    fn fetch_irq(&self, Ghost(m): Ghost<Gicv3Model>) -> (r: (
        Option<(usize, bool)>,
        Ghost<Gicv3Model>,
    ))
        requires
            self.inner@.len() == crate::consts::MAX_CPU_NUM as int,
            m.wf(),
        ensures
            r.1@.wf(),
            r.0.is_Some() ==> 0 <= crate::verus::context::current_cpu()
                && crate::verus::context::current_cpu() < m.queues.len(),
            r.0.is_Some() ==> m.queues[crate::verus::context::current_cpu()].len() > 0,
            r.0.is_Some() ==> r.0.unwrap() == m.queues[crate::verus::context::current_cpu()][0],
            r.0.is_Some() ==> r.1@.queues == m.queues.update(
                crate::verus::context::current_cpu(),
                m.queues[crate::verus::context::current_cpu()].subrange(
                    1,
                    m.queues[crate::verus::context::current_cpu()].len() as int,
                ),
            ),

            r.0.is_Some() ==> r.1@.uie == m.uie,

            r.0.is_Some() ==> r.1@.lrs == m.lrs,
            r.0.is_None() ==> r.1@ == m,
            r.0.is_None() && 0 <= crate::verus::context::current_cpu()
                && crate::verus::context::current_cpu() < m.queues.len()
                ==> m.queues[crate::verus::context::current_cpu()].len() == 0,

            r.0.is_Some() ==> irq_elem_ok(r.0.unwrap().0, r.0.unwrap().1),
    {
        let ghost mut m = m;
        let r = match self.inner.get(this_cpu_id()) {
            Some(pending_irqs) => {
                let mut irqs = pending_irqs.lock();

                let irqs = &mut *irqs;
                proof {
                    broadcast use vstd::slice::group_slice_axioms;
                    crate::verus::context::axiom_context_bounded();
                    axiom_queue_tie(&*irqs, Ghost(m));
                }
                let x = irqs.pop_front();
                proof {
                    if x.is_some() {
                        let ghost q = m.queues;
                        m = Gicv3Model {
                            queues: q.update(
                                crate::verus::context::current_cpu(),
                                q[crate::verus::context::current_cpu()].subrange(
                                    1,
                                    q[crate::verus::context::current_cpu()].len() as int,
                                ),
                            ),
                            uie: m.uie,
                            lrs: m.lrs,
                        };
                    }
                }
                x
            }
            _ => None,
        };
        (r, Ghost(m))
    }
}

}

verus! {

const ICH_HCR_UIE: u64 = 1 << 1;

fn enable_maintenace_interrupt(
    is_enable: bool,
    Ghost(m): Ghost<Gicv3Model>,
) -> (r: Ghost<Gicv3Model>)
    requires
        m.wf(),
    ensures
        r@.wf(),
        r@.queues == m.queues,
        r@.uie == m.uie.update(crate::verus::context::current_cpu(), is_enable),
        r@.uie[crate::verus::context::current_cpu()] == is_enable,

        r@.lrs == m.lrs,
{
    let ghost mut m = m;
    trace!("enable_maintenace_interrupt, is_enable is {}", is_enable);
    let mut hcr = read_sysreg!(ich_hcr_el2);
    trace!("hcr is {}", hcr);
    if is_enable {
        hcr |= ICH_HCR_UIE;
    } else {
        hcr &= !ICH_HCR_UIE;
    }
    write_sysreg!(ich_hcr_el2, hcr);
    proof {
        crate::verus::context::axiom_context_bounded();
        let ghost q = m.queues;
        let ghost u = m.uie;
        m = Gicv3Model {
            queues: q,
            uie: u.update(crate::verus::context::current_cpu(), is_enable),
            lrs: m.lrs,
        };
    }
    Ghost(m)
}

}

verus! {

#[verifier::exec_allows_no_decreases_clause]
fn handle_maintenace_interrupt_verified(Ghost(m): Ghost<Gicv3Model>) -> (rm:
    Ghost<Gicv3Model>)
    requires
        m.wf(),
        0 <= crate::verus::context::current_cpu(),
        crate::verus::context::current_cpu() < crate::consts::MAX_CPU_NUM as int,
    ensures
        rm@.wf(),

        forall|v: usize|
            vintid_count(rm@.queues[crate::verus::context::current_cpu()], v)
                <= vintid_count(m.queues[crate::verus::context::current_cpu()], v),

        rm@.queues[crate::verus::context::current_cpu()].len() == 0 <==> rm@.uie[crate::verus::context::current_cpu()]
            == false,

        forall|i: int|
            0 <= i < rm@.queues.len() && i != crate::verus::context::current_cpu()
            ==> rm@.queues[i] == m.queues[i] && rm@.uie[i] == m.uie[i],
{
    trace!("handle_maintenace_interrupt");
    let pending_irqs = PENDING_VIRQS.get().unwrap();
    let ghost mut m_cur = m;
    loop
        invariant
            m_cur.wf(),
            0 <= crate::verus::context::current_cpu(),
            crate::verus::context::current_cpu() < crate::consts::MAX_CPU_NUM as int,

            forall|v: usize|
                vintid_count(m_cur.queues[crate::verus::context::current_cpu()], v)
                    <= vintid_count(m.queues[crate::verus::context::current_cpu()], v),

            m_cur.uie == m.uie,
            forall|i: int|
                0 <= i < m_cur.queues.len() && i != crate::verus::context::current_cpu()
                ==> m_cur.queues[i] == m.queues[i],
    {
        proof {

            axiom_pending_virqs_wf(pending_irqs);
            crate::verus::context::axiom_context_bounded();
        }
        let ghost m_pre = m_cur;
        let (fetched, Ghost(m1)) = pending_irqs.fetch_irq(Ghost(m_cur));
        proof {
            m_cur = m1;
        }
        match fetched {
            Some((irq_id, is_hardware)) => {

                let (is_injected, Ghost(m2), _) = inject_irq_verified(irq_id, is_hardware, Ghost(m_cur));
                proof {
                    m_cur = m2;
                }
                if is_injected {
                    trace!("inject pending irq in maintenace interrupt");
                }
                if !is_injected {

                    proof {
                        let ghost q_pre = m_pre.queues[crate::verus::context::current_cpu()];
                        let ghost e = (irq_id, is_hardware);

                        assert(q_pre.len() > 0 && q_pre[0] == e);
                        assert(
                            m_cur.queues[crate::verus::context::current_cpu()] == q_pre.subrange(
                                1,
                                q_pre.len() as int,
                            ).push(e)
                        );
                        reveal_with_fuel(vintid_count, 3);
                        assert forall|v: usize|
                            vintid_count(
                                m_cur.queues[crate::verus::context::current_cpu()],
                                v,
                            ) <= vintid_count(
                                m.queues[crate::verus::context::current_cpu()],
                                v,
                            ) by {
                            lemma_vintid_count_push(q_pre.subrange(1, q_pre.len() as int), e, v);
                        }
                    }
                    let Ghost(m4) = enable_maintenace_interrupt(true, Ghost(m_cur));
                    return Ghost(m4);
                }
                proof {

                    reveal_with_fuel(vintid_count, 2);
                }
            },
            None => {

                proof {
                    assert(m_cur.queues[crate::verus::context::current_cpu()].len() == 0);
                }

                let Ghost(m5) = enable_maintenace_interrupt(false, Ghost(m_cur));
                return Ghost(m5);
            },
        }
    }
}

fn handle_maintenace_interrupt() -> (r: Ghost<IrqDispatch>)
    ensures
        match r@ {
            IrqDispatch::Maintenance(before, after) => maintenance_effect(before, after),
            _ => false,
        },
{
    let pending_irqs = PENDING_VIRQS.get().unwrap();
    proof {
        crate::verus::context::axiom_context_bounded();
    }
    let ghost m0;
    vstd::invariant::open_atomic_invariant!(pending_irqs.inv.borrow() => inner => {
        proof {
            m0 = inner@;
        }
    });
    let Ghost(m1) = handle_maintenace_interrupt_verified(Ghost(m0));
    vstd::invariant::open_atomic_invariant!(pending_irqs.inv.borrow() => inner => {
        proof {
            inner = Ghost(m1);
        }
    });
    Ghost(IrqDispatch::Maintenance(m0, m1))
}

}

verus! {

const LR_VIRTIRQ_MASK: usize = 0xffff_ffff;

pub uninterp spec fn lr_view(cpu: int, idx: int) -> u64;

pub open spec fn spec_lr_num() -> int {
    ((crate::verus::hw::sysreg_view("ich_vtr_el2"@) as usize & 0xfusize) + 1usize) as int
}

pub open spec fn lr_matches_vintid(cpu: int, idx: int, irq_id: usize) -> bool {
    (lr_view(cpu, idx) as usize) & 0xffff_ffffusize == irq_id
}

pub open spec fn lr_vintid(val: u64) -> u64 {
    val & 0xffff_ffffu64
}

pub open spec fn lr_is_group1(val: u64) -> bool {
    val & (1u64 << 60) != 0
}

pub open spec fn lr_hw_mapped(val: u64) -> bool {
    val & (1u64 << 61) != 0
}

pub open spec fn lr_is_pending(val: u64) -> bool {
    val & (1u64 << 62) != 0
}

pub open spec fn lr_pintid(val: u64) -> u64 {
    (val >> 32) & 0x3ffu64
}

pub open spec fn lr_format_ok(val: u64, vintid: u64, hw_map: bool) -> bool {
    &&& val & 0xffff_ffffu64 == vintid
    &&& val & (1u64 << 60) != 0
    &&& val & (1u64 << 62) != 0
    &&& (hw_map ==> val & (1u64 << 61) != 0 && (val >> 32) & 0x3ffu64 == vintid)
    &&& (!hw_map ==> val & (1u64 << 61) == 0 && (val >> 32) & 0x3ffu64 == 0)
}

#[verifier::bit_vector]
proof fn lemma_mask15(x: usize)
    ensures
        x & 0xfusize <= 0xfusize,
{}

proof fn lemma_cast_usize_isize_small(x: usize)
    requires
        x < 16,
    ensures
        (x as isize) >= 0,
        (x as isize) < 16,
{}

proof fn lemma_cast_isize_usize_small(x: isize)
    requires
        0 <= x && x < 16,
    ensures
        (x as usize) < 16,
{}

#[verifier::bit_vector]
proof fn lemma_lr_format_hw(val: u64, vintid: u64)
    requires
        vintid <= 0xffff_ffffu64,
        vintid < 1024,
        val == (vintid | (1u64 << 60) | (1u64 << 62) | (1u64 << 61) | (vintid << 32)),
    ensures
        val & 0xffff_ffffu64 == vintid,
        val & (1u64 << 60) != 0,
        val & (1u64 << 62) != 0,
        val & (1u64 << 61) != 0,
        (val >> 32) & 0x3ffu64 == vintid,
{}

#[verifier::bit_vector]
proof fn lemma_lr_format_base(val: u64, vintid: u64)
    requires
        vintid <= 0xffff_ffffu64,
        val == (vintid | (1u64 << 60) | (1u64 << 62)),
    ensures
        val & 0xffff_ffffu64 == vintid,
        val & (1u64 << 60) != 0,
        val & (1u64 << 62) != 0,
        val & (1u64 << 61) == 0,
        (val >> 32) & 0x3ffu64 == 0,
{}

fn inject_irq_verified(
    irq_id: usize,
    is_hardware: bool,
    Ghost(m): Ghost<Gicv3Model>,
) -> (r: (bool, Ghost<Gicv3Model>, Ghost<InjectionOutcome>))
    requires

        irq_id <= u32::MAX as usize,

        is_hardware ==> irq_id < 1024,
        m.wf(),
        0 <= crate::verus::context::current_cpu(),
        crate::verus::context::current_cpu() < crate::consts::MAX_CPU_NUM as int,
    ensures
        injection_effect(m, r.1@, irq_id, is_hardware, r.2@),
        r.0 == !(r.2@ is Queued),
        r.1@.wf(),

        r.0 == ((exists|i: int|
            0 <= i
            && i < spec_lr_num()
            && (1u64 << i) & crate::verus::hw::sysreg_view("ich_elrsr_el2"@) == 0
            && lr_matches_vintid(crate::verus::context::current_cpu(), i, irq_id))
            || (exists|i: int|
                0 <= i
                && i < spec_lr_num()
                && (1u64 << i) & crate::verus::hw::sysreg_view("ich_elrsr_el2"@) != 0)),

        r.1@.queues == if r.0 {
            m.queues
        } else {
            m.queues.update(
                crate::verus::context::current_cpu(),
                m.queues[crate::verus::context::current_cpu()].push((irq_id, is_hardware)),
            )
        },

        r.1@.uie == if r.0 {
            m.uie
        } else {
            m.uie.update(crate::verus::context::current_cpu(), true)
        },

        r.0 == false ==> r.1@.lrs == m.lrs,

        r.0 == true ==> (r.1@.lrs == m.lrs) || (exists|i: int|
            0 <= i && i < m.lrs.len()
            && r.1@.lrs == m.lrs.update(i, r.1@.lrs[i])
            && lr_format_ok(r.1@.lrs[i], irq_id as u64, is_hardware && irq_id >= 16)
            && (1u64 << i) & crate::verus::hw::sysreg_view("ich_elrsr_el2"@) != 0u64),
{
    let elsr: u64 = read_sysreg!(ich_elrsr_el2);
    let vtr = read_sysreg!(ich_vtr_el2) as usize;
    proof {
        lemma_mask15(vtr);
    }
    let lr_num: usize = (vtr & 0xf) + 1;
    let mut free_ir = -1 as isize;
    for i in 0..lr_num
        invariant

            lr_num >= 1 && lr_num <= 16,
            0 <= i && i <= lr_num,
            free_ir == -1 || (0 <= free_ir && free_ir < 16isize),

            elsr == crate::verus::hw::sysreg_view("ich_elrsr_el2"@),
            vtr == crate::verus::hw::sysreg_view("ich_vtr_el2"@) as usize,

            lr_num as int == spec_lr_num(),

            forall|j: int|
                0 <= j && j < i && (1u64 << j) & elsr == 0
                ==> !lr_matches_vintid(crate::verus::context::current_cpu(), j, irq_id),

            free_ir == -1 ==> forall|j: int|
                0 <= j && j < i ==> (1u64 << j) & elsr == 0,

            free_ir != -1 ==> 0 <= free_ir && free_ir < lr_num as isize
                && (1u64 << free_ir as int) & elsr != 0,

            m.wf(),
            0 <= crate::verus::context::current_cpu() < m.queues.len(),
    {

        if (1 << i) & elsr > 0 {
            if free_ir == -1 {
                free_ir = i as isize;
                proof {
                    lemma_cast_usize_isize_small(i);
                }
            }
        } else {

            let lr_val = read_lr(i) as usize;

            if (lr_val & LR_VIRTIRQ_MASK) == irq_id {
                trace!("virtual irq {} enables again", irq_id);
                proof {

                    assert(0 <= i as int && (i as int) < spec_lr_num());
                    assert(
                        (1u64 << i as int) & crate::verus::hw::sysreg_view("ich_elrsr_el2"@) == 0
                        && lr_matches_vintid(crate::verus::context::current_cpu(), i as int, irq_id)
                    );
                }
                return (true, Ghost(m), Ghost(InjectionOutcome::Matched(i as int)));
            }
        }
    }
    trace!("To Inject IRQ {}, find lr {}", irq_id, free_ir);

    if free_ir == -1 {
        trace!("all list registers are valid, add to pending queue");

        proof {

            assert(forall|i: int|
                0 <= i && i < spec_lr_num()
                ==> (1u64 << i) & crate::verus::hw::sysreg_view("ich_elrsr_el2"@) == 0);
            assert(forall|i: int|
                0 <= i && i < spec_lr_num()
                && (1u64 << i) & crate::verus::hw::sysreg_view("ich_elrsr_el2"@) == 0
                ==> !lr_matches_vintid(crate::verus::context::current_cpu(), i, irq_id));
        }
        let pending_irqs = PENDING_VIRQS.get().unwrap();
        proof {
            axiom_pending_virqs_wf(pending_irqs);
        }
        let (add_r, Ghost(m1)) = pending_irqs.add_irq(irq_id, is_hardware, Ghost(m));
        add_r.unwrap();

        let Ghost(m2) = enable_maintenace_interrupt(true, Ghost(m1));
        return (false, Ghost(m2), Ghost(InjectionOutcome::Queued));
    } else {
        let mut val = irq_id as u64;
        val |= 1 << 60;
        val |= 1 << 62;

        if !is_sgi(irq_id as _) && is_hardware {
            val |= 1 << 61;
            val |= (irq_id as u64) << 32;
        }
        proof {

            if is_hardware && (irq_id as u32) >= 16 {
                lemma_lr_format_hw(val, irq_id as u64);
            } else {
                lemma_lr_format_base(val, irq_id as u64);
            }

            assert(lr_format_ok(val, irq_id as u64, is_hardware && (irq_id as u32) >= 16));
            lemma_cast_isize_usize_small(free_ir);

            assert(0 <= free_ir as int && (free_ir as int) < spec_lr_num());
            assert(
                (1u64 << free_ir as int) & crate::verus::hw::sysreg_view("ich_elrsr_el2"@) != 0
            );
        }
        let Ghost(m_w) = write_lr(free_ir as usize, val, Ghost(m));
        proof {

            assert(0 <= free_ir as int && (free_ir as int) < m.lrs.len());
            assert(m_w.lrs == m.lrs.update(free_ir as int, m_w.lrs[free_ir as int]));

            assert((is_hardware && (irq_id as u32) >= 16) == (is_hardware && irq_id >= 16));
            assert(lr_format_ok(m_w.lrs[free_ir as int], irq_id as u64, is_hardware && irq_id >= 16));
            assert(
                (1u64 << free_ir as int) & crate::verus::hw::sysreg_view("ich_elrsr_el2"@) != 0u64
            );
        }
        return (true, Ghost(m_w), Ghost(InjectionOutcome::Written(free_ir as int)));
    }
}

pub fn inject_irq(irq_id: usize, is_hardware: bool) -> bool
    requires
        irq_elem_ok(irq_id, is_hardware),
{
    inject_irq_with_outcome(irq_id, is_hardware).0
}

fn inject_irq_with_outcome(irq_id: usize, is_hardware: bool) -> (r: (bool, Ghost<IrqDispatch>))
    requires

        irq_id <= u32::MAX as usize,

        is_hardware ==> irq_id < 1024,
    ensures
        match r.1@ {
            IrqDispatch::Injection(before, after, outcome) =>
                injection_effect(before, after, irq_id, is_hardware, outcome)
                && r.0 == !(outcome is Queued),
            _ => false,
        },
{
    let pending_irqs = PENDING_VIRQS.get().unwrap();
    proof {
        crate::verus::context::axiom_context_bounded();
    }
    let ghost m0;
    vstd::invariant::open_atomic_invariant!(pending_irqs.inv.borrow() => inner => {
        proof {
            m0 = inner@;
        }
    });
    let (r, Ghost(m1), Ghost(outcome)) = inject_irq_verified(irq_id, is_hardware, Ghost(m0));
    vstd::invariant::open_atomic_invariant!(pending_irqs.inv.borrow() => inner => {
        proof {
            inner = Ghost(m1);
        }
    });
    (r, Ghost(IrqDispatch::Injection(m0, m1, outcome)))
}

}

pub static GIC: Once<Gic> = Once::new();
pub const PER_GICR_SIZE: usize = 0x20000;

const GICR_TYPER_AFFINITY_VALUE_SHIFT: usize = 32;
const GICR_TYPER_AFFINITY_VALUE_MASK: u64 = 0xFFFFFFFF << GICR_TYPER_AFFINITY_VALUE_SHIFT;

#[derive(Debug)]
pub struct Gic {
    pub gicd_base: usize,
    pub gicr_base: usize,
    pub gicd_size: usize,
    pub gicr_size: usize,
    pub gits_base: usize,
    pub gits_size: usize,
}

pub fn host_gicd_base() -> usize {
    GIC.get().unwrap().gicd_base
}

pub static CPU_UNUSED_GICR_BASE: Lazy<Vec<usize>> = Lazy::new(|| {
    let unused_bases = GICR_BASE_LAYOUT.unused_bases();
    debug!("Unused GICR bases: {:#x?}", unused_bases);
    unused_bases
});

static CPU_GICR_BASE: Lazy<Vec<usize>> = Lazy::new(|| {
    let bases = GICR_BASE_LAYOUT.cpu_bases();
    info!("GICR bases: {:#x?}", bases);
    bases
});

pub fn host_gicr_base(id: usize) -> usize {
    assert!(id < consts::MAX_CPU_NUM);
    CPU_GICR_BASE[id]
}

pub fn host_gits_base() -> usize {
    GIC.get().unwrap().gits_base
}

pub fn host_gicd_size() -> usize {
    GIC.get().unwrap().gicd_size
}

pub fn host_gicr_size() -> usize {
    GIC.get().unwrap().gicr_size
}

pub fn host_gits_size() -> usize {
    GIC.get().unwrap().gits_size
}

verus! {

pub fn is_spi(irqn: u32) -> (r: bool)
    ensures
        r == (irqn > 31 && irqn < 1020),
{
    irqn > 31 && irqn < 1020
}

pub fn is_sgi(irqn: u32) -> (r: bool)
    ensures
        r == (irqn < 16),
{
    irqn < 16
}

}

pub fn enable_irqs() {
    unsafe { asm!("msr daifclr, #0xf") };
}

pub fn disable_irqs() {
    unsafe { asm!("msr daifset, #0xf") };
}

pub fn primary_init_early() {
    let root_config = root_zone_config();
    match root_config.arch_config.gic_config {
        GicConfig::Gicv2(_) => {
            panic!("GICv2 is not supported in this version of hvisor");
        }
        GicConfig::Gicv3(ref gicv3_config) => {
            info!("GICv3 detected");
            GIC.call_once(|| Gic {
                gicd_base: gicv3_config.gicd_base,
                gicr_base: gicv3_config.gicr_base,
                gicd_size: gicv3_config.gicd_size,
                gicr_size: gicv3_config.gicr_size,
                gits_base: gicv3_config.gits_base,
                gits_size: gicv3_config.gits_size,
            });
            info!(
                "GIC Distributor base: {:#x}, size: {:#x}",
                GIC.get().unwrap().gicd_base,
                GIC.get().unwrap().gicd_size
            );
            info!(
                "GIC Redistributor base: {:#x}, size: {:#x}",
                GIC.get().unwrap().gicr_base,
                GIC.get().unwrap().gicr_size
            );
            info!(
                "GIC ITS base: {:#x}, size: {:#x}",
                GIC.get().unwrap().gits_base,
                GIC.get().unwrap().gits_size
            );
        }
    }
    init_lpi_prop();

    if host_gits_base() != 0 && host_gits_size() != 0 {
        gits_init();
    }

    PENDING_VIRQS.call_once(|| PendingIrqs::new(MAX_CPU_NUM));
    debug!("gic = {:#x?}", GIC.get().unwrap());
}

pub fn primary_init_late() {
    enable_gic_are_ns();
    enable_irqs();
}

pub fn percpu_init() {
    gicc_init();
    enable_ipi();
}

impl Zone {
    pub fn arch_irqchip_reset(&self) {
        let gicd_base = host_gicd_base();
        let zone = self.read();
        for (idx, &mask) in zone.irq_bitmap().iter().enumerate() {
            if idx == 0 {
                continue;
            }
            unsafe {
                write_volatile((gicd_base + GICD_ICENABLER + idx * 4) as *mut u32, mask);
                write_volatile((gicd_base + GICD_ICACTIVER + idx * 4) as *mut u32, mask);
            }
        }
        if host_gits_size() != 0 {
            gits_reset(self.id());
        }
    }
}

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSpin(spin::relax::Spin);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExOnce<#[verifier::reject_recursive_types] T, #[verifier::reject_recursive_types] R>(spin::once::Once<T, R>);

pub assume_specification<T, R> [spin::once::Once::<T, R>::get] (
    _0: &spin::once::Once<T, R>,
) -> (r: core::option::Option<&T>)
    ensures
        r.is_Some();

pub assume_specification<T, R> [spin::once::Once::<T, R>::new] () -> spin::once::Once<T, R>;

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExMutex<#[verifier::reject_recursive_types] T: ?Sized, #[verifier::reject_recursive_types] R>(spin::mutex::Mutex<T, R>);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExMutexGuard<'a, #[verifier::reject_recursive_types] T: 'a + ?Sized>(spin::mutex::MutexGuard<'a, T>);

pub assume_specification<T, R> [spin::mutex::Mutex::<T, R>::new] (
    _0: T,
) -> spin::mutex::Mutex<T, R>;

pub assume_specification<T: ?Sized, R: spin::relax::RelaxStrategy> [spin::mutex::Mutex::<T, R>::lock] (
    _0: &spin::mutex::Mutex<T, R>,
) -> spin::mutex::MutexGuard<'_, T>;

pub assume_specification<'a, 's, T: ?Sized> [<spin::mutex::MutexGuard<'a, T> as core::ops::Deref>::deref] (
    _0: &'s spin::mutex::MutexGuard<'a, T>,
) -> (r: &'s T);

pub assume_specification<'a, 's, T: ?Sized> [<spin::mutex::MutexGuard<'a, T> as core::ops::DerefMut>::deref_mut] (
    _0: &'s mut spin::mutex::MutexGuard<'a, T>,
) -> (r: &'s mut T);

}
