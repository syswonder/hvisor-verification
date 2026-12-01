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
use core::ptr;

use crate::device::irqchip::gicv3::msix_backend::msix_intercept_its;

use crate::{
    consts::MAX_ZONE_NUM, cpu_data::this_zone, device::irqchip::gicv3::gicr::enable_one_lpi,
    memory::Frame, pci::pci_struct::Bdf,
};
use alloc::{sync::Arc, vec::Vec};
use spin::{mutex::Mutex, Once, RwLock};
use vstd::prelude::*;

use super::host_gits_base;

pub const GITS_CTRL: usize = 0x0000;
pub const GITS_IIDR: usize = 0x0004;
pub const GITS_TYPER: usize = 0x0008;
pub const GITS_MPAMIDR: usize = 0x0010;
pub const GITS_PARTIDR: usize = 0x0014;
pub const GITS_MPIDR: usize = 0x0018;
pub const GITS_STATUSR: usize = 0x0040;
pub const GITS_UMSIR: usize = 0x0048;
pub const GITS_CBASER: usize = 0x0080;
pub const GITS_CWRITER: usize = 0x0088;
pub const GITS_CREADR: usize = 0x0090;
pub const GITS_BASER: usize = 0x0100;
pub const GITS_COLLECTION_BASER: usize = GITS_BASER + 0x8;
pub const GITS_TRANSLATER: usize = 0x10000 + 0x0040;

verus! {

pub const CMDQ_PAGE_SIZE: usize = 0x1000;
pub const CMDQ_PAGES_NUM: usize = 16;
pub const PER_CMD_BYTES: usize = 0x20;
pub const PER_CMD_QWORD: usize = PER_CMD_BYTES >> 3;

}

verus! {

pub const ITS_CMD_MOVI: usize = 0x01;
pub const ITS_CMD_INT: usize = 0x03;
pub const ITS_CMD_CLEAR: usize = 0x04;
pub const ITS_CMD_SYNC: usize = 0x05;
pub const ITS_CMD_MAPD: usize = 0x08;
pub const ITS_CMD_MAPC: usize = 0x09;
pub const ITS_CMD_MAPTI: usize = 0x0a;
pub const ITS_CMD_MAPI: usize = 0x0b;
pub const ITS_CMD_INV: usize = 0x0c;
pub const ITS_CMD_INVALL: usize = 0x0d;
pub const ITS_CMD_DISCARD: usize = 0x0f;

pub uninterp spec fn vicid_mappable(vicid: int, cpuset_bitmap: u64) -> bool;
pub uninterp spec fn gpm_translate_ok(gpa: int) -> bool;
pub uninterp spec fn current_zone_cpuset_bitmap() -> u64;
pub uninterp spec fn spec_vicid_to_icid(vicid: u64, cpuset_bitmap: u64) -> u64;
pub uninterp spec fn spec_gpm_translate(gpa: u64) -> u64;

pub open spec fn cmd_pre_ok(value: [u64; 4]) -> bool {
    let code = (value[0] & 0xff) as usize;
    ((code == ITS_CMD_MAPI || code == ITS_CMD_MAPTI || code == ITS_CMD_MOVI
        || code == ITS_CMD_MAPC)
        ==> vicid_mappable((value[2] & 0xffff) as int, current_zone_cpuset_bitmap()))
    && (code == ITS_CMD_MAPD
        ==> gpm_translate_ok((value[2] & 0x000fffffffffff00) as int))
    && (code == ITS_CMD_MAPI
        ==> (value[1] & 0xffffffff) >= 8192)
    && (code == ITS_CMD_MAPTI
        ==> (value[1] >> 32) >= 8192)
}

pub open spec fn cmd_rewrites_bdf(code: usize) -> bool {
    code == ITS_CMD_MAPI || code == ITS_CMD_MAPD || code == ITS_CMD_MAPTI
        || code == ITS_CMD_MOVI || code == ITS_CMD_CLEAR || code == ITS_CMD_DISCARD
        || code == ITS_CMD_INT || code == ITS_CMD_INV
}

pub open spec fn cmd_rewrites_icid(code: usize) -> bool {
    code == ITS_CMD_MAPI || code == ITS_CMD_MAPTI || code == ITS_CMD_MOVI
        || code == ITS_CMD_MAPC
}

pub uninterp spec fn spec_its_writer() -> int;
pub uninterp spec fn spec_its_readr() -> int;
pub uninterp spec fn spec_cmdq_page_num(zone_id: int) -> int;
pub uninterp spec fn spec_virt_cwriter(zone_id: int) -> int;
pub uninterp spec fn spec_virt_creadr(zone_id: int) -> int;
pub uninterp spec fn spec_cbaser_gpa(zone_id: int) -> int;
pub uninterp spec fn spec_phy_base(zone_id: int) -> int;
pub uninterp spec fn phy_base_is_current_frame(zone_id: int) -> bool;

pub open spec fn spec_virt_capacity(zone_id: int) -> int {
    CMDQ_PAGE_SIZE * spec_cmdq_page_num(zone_id)
}

pub open spec fn spec_its_cmd_size(zone_id: int) -> int {
    if spec_virt_cwriter(zone_id) < spec_virt_creadr(zone_id) {
        spec_virt_capacity(zone_id) - spec_virt_creadr(zone_id)
            + spec_virt_cwriter(zone_id)
    } else {
        spec_virt_cwriter(zone_id) - spec_virt_creadr(zone_id)
    }
}

pub open spec fn insert_cmd_pre_ok(zone_id: int) -> bool {
    spec_cmdq_page_num(zone_id) > 0
        && 0 <= spec_virt_creadr(zone_id)
        && spec_virt_creadr(zone_id) <= spec_virt_capacity(zone_id)
        && 0 <= spec_virt_cwriter(zone_id)
        && spec_virt_cwriter(zone_id) <= spec_virt_capacity(zone_id)
        && spec_its_cmd_size(zone_id) <= CMDQ_PAGE_SIZE * CMDQ_PAGES_NUM
        && spec_virt_creadr(zone_id) % (PER_CMD_BYTES as int) == 0
        && spec_virt_cwriter(zone_id) % (PER_CMD_BYTES as int) == 0
        && spec_its_writer() % (PER_CMD_BYTES as int) == 0
        && spec_its_readr() % (PER_CMD_BYTES as int) == 0
        && gpm_translate_ok(spec_cbaser_gpa(zone_id))
        && phy_base_is_current_frame(zone_id)
        && spec_its_readr() == spec_its_writer()
}

pub open spec fn spec_real_unconsumed_len() -> int {
    if spec_its_readr() <= spec_its_writer() {
        spec_its_writer() - spec_its_readr()
    } else {
        CMDQ_PAGE_SIZE * CMDQ_PAGES_NUM - spec_its_readr() + spec_its_writer()
    }
}

pub open spec fn spec_real_write_interval(zone_id: int) -> (int, int) {
    (spec_its_readr(), spec_its_cmd_size(zone_id))
}

pub open spec fn spec_real_unconsumed_interval() -> (int, int) {
    (spec_its_readr(), spec_real_unconsumed_len())
}

pub open spec fn spec_intervals_overlap(a: (int, int), b: (int, int)) -> bool {
    a.1 > 0 && b.1 > 0 && a.0 < b.0 + b.1 && b.0 < a.0 + a.1
}

proof fn lemma_insert_cmd_write_does_not_overwrite_unconsumed(zone_id: int)
    requires
        insert_cmd_pre_ok(zone_id),
    ensures
        !spec_intervals_overlap(
            spec_real_write_interval(zone_id),
            spec_real_unconsumed_interval(),
        ),
{
}

#[verifier::external_body]
proof fn axiom_current_zone_cpuset_tie(cpuset_bitmap: u64)
    ensures
        cpuset_bitmap == current_zone_cpuset_bitmap(),
{}

#[verifier::external_body]
fn vicid_to_icid_checked(vicid: u64, cpuset_bitmap: u64) -> (r: u64)
    requires
        vicid_mappable(vicid as int, cpuset_bitmap),
    ensures
        r == spec_vicid_to_icid(vicid, cpuset_bitmap),
{
    vicid_to_icid(vicid, cpuset_bitmap)
        .expect("vicid to icid failed, maybe logical_id out of range")
}

fn set_cmd2_icid_verified(cmd2: &mut u64, icid: u64)
    ensures
        *final(cmd2) == (*old(cmd2) & !0xffffu64) | (icid & 0xffff),
{
    *cmd2 &= !0xffffu64;
    *cmd2 |= icid & 0xffff;
}

#[verifier::external_body]
fn itt_gpa_to_hpa(itt_base: u64) -> (r: usize)
    requires
        gpm_translate_ok(itt_base as int),
    ensures
        r as u64 == spec_gpm_translate(itt_base),
{
    unsafe {
        this_zone()
            .read()
            .gpm()
            .page_table_query(itt_base as _)
            .unwrap()
            .0
    }
}

pub assume_specification[
    crate::device::irqchip::gicv3::msix_backend::msix_intercept_its
] (device_id: u64, event_id: u64, irq_id: u64);

}

verus! {

spec fn ring_offset(pos: int, size: int) -> int {
    if pos >= size { pos - size } else { pos }
}

fn ring_ptr_update(val: usize, page_num: usize) -> (r: usize)
    requires CMDQ_PAGE_SIZE * page_num <= usize::MAX,
    ensures r == ring_offset(val as int, CMDQ_PAGE_SIZE * page_num),
{
    let total_size = CMDQ_PAGE_SIZE * page_num;
    if val >= total_size {
        val - total_size
    } else {
        val
    }
}

}

fn vicid_to_icid(vicid: u64, cpu_bitmap: u64) -> Option<u64> {
    let mut count = 0;

    for phys_id in 0..64 {
        if (cpu_bitmap & (1 << phys_id)) != 0 {
            if count == vicid {
                return Some(phys_id);
            }
            count += 1;
        }
    }

    None
}

verus! {

pub struct DeviceTable {
    baser: usize,
    mask: usize,
    fix_val: usize,
}

impl DeviceTable {

    fn set_baser_verified(&mut self, value: usize)
        ensures
            final(self).baser == (value & !old(self).mask) | old(self).fix_val,
    {
        self.baser = (value & !self.mask) | self.fix_val;
    }

    fn read_baser_verified(&self) -> (r: usize)
        ensures
            r == self.baser,
    {
        self.baser
    }
}

pub struct CollectionTable {
    baser: usize,
    mask: usize,
    fix_val: usize,
}

impl CollectionTable {

    fn set_baser_verified(&mut self, value: usize)
        ensures
            final(self).baser == (value & !old(self).mask) | old(self).fix_val,
    {
        self.baser = (value & !self.mask) | self.fix_val;
    }

    fn read_baser_verified(&self) -> (r: usize)
        ensures
            r == self.baser,
    {
        self.baser
    }
}

}

impl DeviceTable {
    fn new() -> Self {
        let dt_baser_reg = host_gits_base() + GITS_BASER;
        let dt_baser = unsafe { ptr::read_volatile(dt_baser_reg as *mut u64) };
        let mask = 0x71f000000000000;
        let fix_val = dt_baser & mask;
        Self {
            baser: dt_baser as _,
            mask: mask as _,
            fix_val: fix_val as _,
        }
    }

    fn set_baser(&mut self, value: usize) {

        self.set_baser_verified(value)
    }

    fn read_baser(&self) -> usize {

        self.read_baser_verified()
    }
}

impl CollectionTable {
    fn new() -> Self {
        let ct_baser_reg = host_gits_base() + GITS_COLLECTION_BASER;
        let ct_baser = unsafe { ptr::read_volatile(ct_baser_reg as *mut u64) };
        let mask = 0x71f000000000000;
        let fix_val = ct_baser & mask;
        Self {
            baser: ct_baser as _,
            mask: mask as _,
            fix_val: fix_val as _,
        }
    }

    fn set_baser(&mut self, value: usize) {

        self.set_baser_verified(value)
    }

    fn read_baser(&self) -> usize {

        self.read_baser_verified()
    }
}

verus! {

pub struct Cmdq {
    phy_addr: usize,
    readr: usize,
    writer: usize,
    frame: Frame,

    phy_base_list: [usize; MAX_ZONE_NUM],
    cbaser_list: [usize; MAX_ZONE_NUM],
    creadr_list: [usize; MAX_ZONE_NUM],
    cwriter_list: [usize; MAX_ZONE_NUM],
    cmdq_page_num: [usize; MAX_ZONE_NUM],
}

impl Cmdq {

    fn set_cbaser_store_verified(&mut self, zone_id: usize, value: usize)
        requires
            zone_id < MAX_ZONE_NUM,
        ensures
            final(self).cbaser_list@ == old(self).cbaser_list@.update(zone_id as int, value),
    {
        self.cbaser_list[zone_id] = value;
    }

    fn set_cmdq_page_num_verified(&mut self, zone_id: usize, value: usize)
        requires
            zone_id < MAX_ZONE_NUM,
        ensures
            final(self).cmdq_page_num@ == old(self).cmdq_page_num@.update(
                zone_id as int, ((value & 0xff) + 1) as usize),
    {

        proof {
            assert(value & 0xff <= 0xff) by (bit_vector);
        }
        self.cmdq_page_num[zone_id] = (value & 0xff) + 1;
    }

    fn read_baser_verified(&self, zone_id: usize) -> (r: usize)
        requires
            zone_id < MAX_ZONE_NUM,
        ensures
            r == self.cbaser_list@[zone_id as int],
    {
        self.cbaser_list[zone_id]
    }

    fn set_cwriter_store_verified(&mut self, zone_id: usize, value: usize)
        requires
            zone_id < MAX_ZONE_NUM,
        ensures
            final(self).cwriter_list@ == old(self).cwriter_list@.update(zone_id as int, value),
    {
        self.cwriter_list[zone_id] = value;
    }

    fn read_cwriter_verified(&self, zone_id: usize) -> (r: usize)
        requires
            zone_id < MAX_ZONE_NUM,
        ensures
            r == self.cwriter_list@[zone_id as int],
    {
        self.cwriter_list[zone_id]
    }

    fn read_creadr_verified(&self, zone_id: usize) -> (r: usize)
        requires
            zone_id < MAX_ZONE_NUM,
        ensures
            r == self.creadr_list@[zone_id as int],
    {
        self.creadr_list[zone_id]
    }

    fn update_creadr_verified(&mut self, zone_id: usize, writer: usize)
        requires
            zone_id < MAX_ZONE_NUM,
        ensures
            final(self).creadr_list@ == old(self).creadr_list@.update(zone_id as int, writer),
            final(self).writer == old(self).writer && final(self).readr == old(self).readr,
    {
        self.creadr_list[zone_id] = writer;
    }
}

struct ItsCommandWrite {
    source: usize,
    destination: usize,
    input: [u64; 4],
    output: [u64; 4],
    physical_id: u32,
    lpi_calls: Seq<u64>,
    writes: Seq<(usize, u64)>,
}

spec fn translated_cmd(input: [u64; 4], output: [u64; 4], phys: u32, calls: Seq<u64>) -> bool {
    let code = (input[0] & 0xff) as usize;
    &&& output[0] == (if cmd_rewrites_bdf(code) { (input[0] & 0xffffffff) | ((phys as u64) << 32) } else { input[0] })
    &&& output[1] == input[1] && output[3] == input[3]
    &&& output[2] == (if cmd_rewrites_icid(code) {
        (input[2] & !0xffffu64) | (spec_vicid_to_icid(input[2] & 0xffff, current_zone_cpuset_bitmap()) & 0xffff)
    } else if code == ITS_CMD_MAPD {
        (input[2] & !0x000fffffffffff00u64) | spec_gpm_translate(input[2] & 0x000fffffffffff00)
    } else { input[2] })
    &&& if code == ITS_CMD_MAPI || code == ITS_CMD_MAPTI {
        calls.len() == 1 && calls[0] == (if code == ITS_CMD_MAPI { input[1] & 0xffffffff } else { input[1] >> 32 }) - 8192
    } else { calls.len() == 0 }
}

uninterp spec fn command_read_at(address: usize, value: [u64; 4]) -> bool;

uninterp spec fn readable_command(address: usize) -> bool;
uninterp spec fn writable_word(address: usize) -> bool;

#[verifier::external_body]
fn read_command(address: usize) -> (r: ([u64; 4], Ghost<usize>))
    requires readable_command(address),
    ensures r.1@ == address, command_read_at(address, r.0),
{
    let value = unsafe { ptr::read_volatile(address as *const [u64; PER_CMD_QWORD]) };
    (value, Ghost(address))
}

#[verifier::external_body]
fn write_command_word(address: usize, value: u64) -> (event: Ghost<(usize, u64)>)
    requires writable_word(address),
    ensures event@ == (address, value),
{
    unsafe { ptr::write_volatile(address as *mut u64, value); }
    Ghost((address, value))
}

fn write_command(address: usize, words: [u64; 4]) -> (events: Ghost<Seq<(usize, u64)>>)
    requires address + PER_CMD_BYTES <= usize::MAX,
        forall|j: int| 0 <= j < 4 ==> #[trigger] writable_word((address + 8*j) as usize),
    ensures events@.len() == 4,
        forall|j: int| 0 <= j < 4 ==> #[trigger] events@[j] == ((address + 8*j) as usize, words[j]),
{
    assert(PER_CMD_BYTES >> 3 == 4) by(bit_vector);
    let ghost mut writes = Seq::empty();
    for i in 0..PER_CMD_QWORD
        invariant PER_CMD_QWORD == 4, writes.len() == i, address + PER_CMD_BYTES <= usize::MAX,
            forall|j: int| 0 <= j < 4 ==> #[trigger] writable_word((address + 8*j) as usize),
            forall|j: int| 0 <= j < i ==> #[trigger] writes[j] == ((address + 8*j) as usize, words[j]),
    {
        proof { assert(writable_word((address + 8*i) as usize)); }
        let Ghost(event) = write_command_word(address + 8*i, words[i]);
        proof { writes = writes.push(event); }
    }
    Ghost(writes)
}

#[verifier::external_body]
fn publish_writer(writer: usize) -> (event: Ghost<usize>)
    ensures event@ == writer,
{
    let cwriter = host_gits_base() + GITS_CWRITER;
    unsafe { ptr::write_volatile(cwriter as *mut u64, writer as u64); }
    Ghost(writer)
}

#[verifier::external_body]
fn hw_creadr_address() -> usize { host_gits_base() + GITS_CREADR }

#[verifier::external_body]
fn read_hw_creadr(address: usize) -> usize {
    unsafe { ptr::read_volatile(address as *const u64) as usize }
}

#[verifier::exec_allows_no_decreases_clause]
fn wait_for_creadr_match(readr: &mut usize, writer: usize)
    ensures *final(readr) == writer,
{
    let address = hw_creadr_address();
    loop {
        *readr = read_hw_creadr(address);
        if *readr == writer {
            debug!("readr={:#x}, writer={:#x}, its cmd end", *readr, writer);
            return;
        }
    }
}

spec fn command_source(base: usize, start: usize, index: int, cap: int) -> usize {
    (base + ring_offset(start + index * 32, cap)) as usize
}

spec fn batch_bytes(start: int, end: int, capacity: int) -> int {
    if end < start { capacity - start + end } else { end - start }
}

impl ItsCommandWrite {
    spec fn valid(self, source: int, destination: int) -> bool {
        &&& self.source == source && self.destination == destination
        &&& command_read_at(self.source, self.input)
        &&& translated_cmd(self.input, self.output, self.physical_id, self.lpi_calls)
        &&& self.writes.len() == 4
        &&& forall|j: int| 0 <= j < 4 ==> #[trigger] self.writes[j] == ((destination + j*8) as usize, self.output[j])
    }
}

impl Cmdq {

    fn analyze_cmd(&self, value: [u64; 4]) -> (r: ([u64; 4], Ghost<Seq<u64>>, Ghost<u32>))
        requires cmd_pre_ok(value),
        ensures translated_cmd(value, r.0, r.2@, r.1@),
    {
        let code = (value[0] & 0xff) as usize;
        let binding = this_zone();
        let zone = binding.read();

        let id_32 = (value[0] >> 32) as u32;
        let domain = (id_32 >> 16) as u8;
        let vbus = ((id_32 >> 8) & 0xFF) as u8;
        let vdevice = ((id_32 >> 3) & 0x1F) as u8;
        let vfunction = (id_32 & 0x07) as u8;

        let vbdf = Bdf::new(domain, vbus, vdevice, vfunction);
        let bdf = match zone.vpci_bus().get(&vbdf) {
            Some(vdev) => vdev.read().get_bdf(),
            None => Bdf {
                domain,
                bus: 0,
                device: 0,
                function: 0,
            },
        };

        let phys_id_32 = ((bdf.domain as u32) << 16)
            | ((bdf.bus as u32) << 8)
            | ((bdf.device as u32) << 3)
            | (bdf.function as u32);

        let (words, calls) = analyze_cmd_verified(
            value,
            code,
            phys_id_32,
            domain,
            vbus,
            vdevice,
            vfunction,
            bdf,
        );
        (words, calls, Ghost(phys_id_32))
    }

    spec fn ready(self, zone: usize, end: usize) -> bool {
        let pages = self.cmdq_page_num[zone as int];
        let cap = CMDQ_PAGE_SIZE * pages;
        let real_cap = CMDQ_PAGE_SIZE * CMDQ_PAGES_NUM;
        let start = self.creadr_list[zone as int];
        let bytes = batch_bytes(start as int, end as int, cap);
        &&& zone < MAX_ZONE_NUM && 0 < cap <= usize::MAX
        &&& start < cap && end < cap && start % 32 == 0 && end % 32 == 0
        &&& self.readr == self.writer && self.writer < real_cap && self.writer % 32 == 0
        &&& bytes <= real_cap
        &&& self.phy_addr + real_cap <= usize::MAX && self.phy_base_list[zone as int] + cap <= usize::MAX
        &&& self.phy_base_list[zone as int] + cap <= self.phy_addr || self.phy_addr + real_cap <= self.phy_base_list[zone as int]
        &&& forall|addr: usize| self.phy_addr <= addr && addr + 8 <= self.phy_addr + real_cap
            && (addr - self.phy_addr) % 8 == 0 ==> #[trigger] writable_word(addr)
        &&& forall|i: int| 0 <= i < bytes / 32 ==> readable_command(#[trigger] command_source(self.phy_base_list[zone as int], start, i, cap))
        &&& forall|i: int, value: [u64; 4]| 0 <= i < bytes / 32
            && #[trigger] command_read_at(command_source(self.phy_base_list[zone as int], start, i, cap), value)
            ==> cmd_pre_ok(value)
    }

    fn insert_cmd(&mut self, zone_id: usize, writer: usize) -> (r: Ghost<(Seq<ItsCommandWrite>, usize)>)
        requires old(self).ready(zone_id, writer),
        ensures ({
            let cap = CMDQ_PAGE_SIZE * old(self).cmdq_page_num[zone_id as int];
            let real_cap = CMDQ_PAGE_SIZE * CMDQ_PAGES_NUM;
            let start = old(self).creadr_list[zone_id as int];
            let bytes = batch_bytes(start as int, writer as int, cap);
            &&& r@.0.len() * 32 == bytes
            &&& r@.1 == ring_offset(old(self).writer + bytes, real_cap)
            &&& final(self).writer == r@.1 && final(self).readr == r@.1
            &&& final(self).creadr_list@ == old(self).creadr_list@.update(zone_id as int, writer)
            &&& forall|i: int| 0 <= i < r@.0.len() ==> (#[trigger] r@.0[i]).valid(
                old(self).phy_base_list[zone_id as int] + ring_offset(start + 32*i, cap),
                old(self).phy_addr + ring_offset(old(self).readr + 32*i, real_cap))
        }),
    {
        let zone_addr = self.phy_base_list[zone_id];
        let origin_readr = self.creadr_list[zone_id];
        let vm_page_num = self.cmdq_page_num[zone_id];
        let vm_cmdq_size = CMDQ_PAGE_SIZE * vm_page_num;
        let real_size = CMDQ_PAGE_SIZE * CMDQ_PAGES_NUM;
        let cmd_size = if writer < origin_readr {

            (vm_cmdq_size - origin_readr) + writer
        } else {
            writer - origin_readr
        };
        let cmd_num = cmd_size / PER_CMD_BYTES;
        debug!("cmd size: {:#x}, cmd num: {:#x}", cmd_size, cmd_num);
        let mut vm_cmdq_addr = zone_addr + origin_readr;
        let mut real_cmdq_addr = self.phy_addr + self.readr;
        let ghost mut records: Seq<ItsCommandWrite> = Seq::empty();
        for i in 0..cmd_num
            invariant
                self.ready(zone_id, writer), zone_addr == self.phy_base_list[zone_id as int],
                origin_readr == self.creadr_list[zone_id as int], vm_page_num == self.cmdq_page_num[zone_id as int],
                vm_cmdq_size == CMDQ_PAGE_SIZE * vm_page_num, real_size == CMDQ_PAGE_SIZE * CMDQ_PAGES_NUM,
                cmd_size == batch_bytes(origin_readr as int, writer as int, vm_cmdq_size as int), cmd_num * 32 == cmd_size,
                vm_cmdq_addr == zone_addr + ring_offset(origin_readr + i*32, vm_cmdq_size as int),
                real_cmdq_addr == self.phy_addr + ring_offset(self.readr + i*32, real_size as int),
                records.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] records[k]).valid(
                    zone_addr + ring_offset(origin_readr + k*32, vm_cmdq_size as int),
                    self.phy_addr + ring_offset(self.readr + k*32, real_size as int)),
        {
            assert(vm_cmdq_addr == command_source(zone_addr, origin_readr, i as int, vm_cmdq_size as int));
            let (v, Ghost(source)) = read_command(vm_cmdq_addr);
            let (new_cmd, Ghost(lpi_calls), Ghost(physical_id)) = self.analyze_cmd(v);
            let Ghost(writes) = write_command(real_cmdq_addr, new_cmd);
            proof {
                records = records.push(ItsCommandWrite { source, destination: real_cmdq_addr,
                    input: v, output: new_cmd, physical_id, lpi_calls, writes });
            }
            vm_cmdq_addr += PER_CMD_BYTES;
            vm_cmdq_addr = ring_ptr_update(vm_cmdq_addr - zone_addr, vm_page_num) + zone_addr;
            real_cmdq_addr += PER_CMD_BYTES;
            real_cmdq_addr = ring_ptr_update(real_cmdq_addr - self.phy_addr, CMDQ_PAGES_NUM) + self.phy_addr;
        }
        self.writer += cmd_size;
        self.writer = ring_ptr_update(self.writer, CMDQ_PAGES_NUM);
        let event = publish_writer(self.writer);
        wait_for_creadr_match(&mut self.readr, self.writer);
        self.update_creadr_verified(zone_id, writer);
        Ghost((records, event@))
    }
}

fn analyze_cmd_verified(
    value: [u64; 4],
    code: usize,
    phys_id_32: u32,
    domain: u8,
    vbus: u8,
    vdevice: u8,
    vfunction: u8,
    bdf: Bdf,
) -> (r: ([u64; 4], Ghost<Seq<u64>>))
    requires
        cmd_pre_ok(value),
        code == (value[0] & 0xff) as usize,
    ensures
        r.0[1] == value[1],
        r.0[3] == value[3],
        cmd_rewrites_bdf(code) ==> r.0[0] == (value[0] & 0xffffffff)
            | ((phys_id_32 as u64) << 32),
        !cmd_rewrites_bdf(code) ==> r.0[0] == value[0],
        cmd_rewrites_icid(code) ==> r.0[2] == (value[2] & !0xffffu64)
            | (spec_vicid_to_icid(value[2] & 0xffff, current_zone_cpuset_bitmap()) & 0xffff),
        code == ITS_CMD_MAPD ==> r.0[2] == (value[2] & !0x000fffffffffff00u64)
            | spec_gpm_translate(value[2] & 0x000fffffffffff00),
        !cmd_rewrites_icid(code) && code != ITS_CMD_MAPD ==> r.0[2] == value[2],
        code == ITS_CMD_MAPI ==> r.1@.len() == 1
            && r.1@[0] == (value[1] & 0xffffffff) - 8192,
        code == ITS_CMD_MAPTI ==> r.1@.len() == 1
            && r.1@[0] == (value[1] >> 32) - 8192,
        code != ITS_CMD_MAPI && code != ITS_CMD_MAPTI ==> r.1@.len() == 0,
{
    proof {
        assert forall|word: u64| word & 0xffffffff <= u32::MAX as u64 && word >> 32 <= u32::MAX as u64 by {
            assert(word & 0xffffffff <= u32::MAX as u64 && word >> 32 <= u32::MAX as u64) by(bit_vector);
        }
    }
    let mut new_cmd = value.clone();
    let binding = this_zone();
    let zone = binding.read();
    let cpuset_bitmap = zone.cpu_set().bitmap;
    proof {
        axiom_current_zone_cpuset_tie(cpuset_bitmap);
    }
    let cmd0_tmp = (value[0] & 0xffffffff) | ((phys_id_32 as u64) << 32);
    let ghost mut lpi_calls: Seq<u64> = Seq::empty();

    match code {
        ITS_CMD_MAPI => {
            new_cmd[0] = cmd0_tmp;

            let event = value[1] & 0xffffffff;
            let vicid = value[2] & 0xffff;
            let icid = vicid_to_icid_checked(vicid, cpuset_bitmap);
            set_cmd2_icid_verified(&mut new_cmd[2], icid);
            let Ghost(lpi) = enable_one_lpi((event - 8192) as _);
            proof {
                lpi_calls = lpi_calls.push(lpi as u64);
            }
            debug!(
                "MAPI cmd, for vbdf {:#x}:{:#x}:{:#x}:{:#x} -> {:#x}:{:#x}:{:#x}:{:#x}, event = intid = {:#x} -> vicid {:#x} (icid {:#x})",
                domain, vbus, vdevice, vfunction,
                bdf.domain, bdf.bus, bdf.device, bdf.function,
                event,
                vicid,
                icid
            );
        }
        ITS_CMD_MAPD => {
            new_cmd[0] = cmd0_tmp;

            let itt_base = value[2] & 0x000fffffffffff00;
            let phys_itt_base = itt_gpa_to_hpa(itt_base);
            new_cmd[2] &= !0x000fffffffffff00u64;
            new_cmd[2] |= phys_itt_base as u64;
            debug!(
                "MAPD cmd, set ITT: {:#x} to vbdf {:#x}:{:#x}:{:#x}:{:#x} -> {:#x}:{:#x}:{:#x}:{:#x}",
                phys_itt_base,
                domain, vbus, vdevice, vfunction,
                bdf.domain, bdf.bus, bdf.device, bdf.function
            );
        }
        ITS_CMD_MAPTI => {
            new_cmd[0] = cmd0_tmp;
            let id = (value[0] & 0xffffffff00000000) >> 32;
            let event = value[1] & 0xffffffff;
            let intid = value[1] >> 32;
            let vicid = value[2] & 0xffff;
            let icid = vicid_to_icid_checked(vicid, cpuset_bitmap);
            set_cmd2_icid_verified(&mut new_cmd[2], icid);
            let Ghost(lpi) = enable_one_lpi((intid - 8192) as _);
            proof {
                lpi_calls = lpi_calls.push(lpi as u64);
            }

            msix_intercept_its(id, event, intid);
            debug!(
                "MAPTI cmd, for vbdf {:#x}:{:#x}:{:#x}:{:#x} -> {:#x}:{:#x}:{:#x}:{:#x}, event {:#x} -> vicid {:#x} (icid {:#x}) + intid {:#x}",
                domain, vbus, vdevice, vfunction,
                bdf.domain, bdf.bus, bdf.device, bdf.function,
                event,
                vicid,
                icid,
                intid
            );
        }
        ITS_CMD_MAPC => {
            let vicid = value[2] & 0xffff;
            let icid = vicid_to_icid_checked(vicid, cpuset_bitmap);
            set_cmd2_icid_verified(&mut new_cmd[2], icid);
            let rd_base = (value[2] >> 16) & 0x7ffffffff;
            debug!(
                "MAPC cmd, vicid {:#x} (icid {:#x}) -> redist {:#x}",
                vicid, icid, rd_base
            );
        }
        ITS_CMD_SYNC => {
            debug!("SYNC cmd");
        }
        ITS_CMD_CLEAR => {
            new_cmd[0] = cmd0_tmp;
            debug!("CLEAR cmd");
        }
        ITS_CMD_DISCARD => {
            new_cmd[0] = cmd0_tmp;
            debug!("DISCARD cmd");
        }
        ITS_CMD_INT => {
            new_cmd[0] = cmd0_tmp;
            debug!("INT cmd");
        }
        ITS_CMD_INV => {
            new_cmd[0] = cmd0_tmp;
            debug!("INV cmd");
        }
        ITS_CMD_INVALL => {
            debug!("INVALL cmd");
        }
        ITS_CMD_MOVI => {
            new_cmd[0] = cmd0_tmp;

            let vicid = value[2] & 0xffff;
            let icid = vicid_to_icid_checked(vicid, cpuset_bitmap);
            set_cmd2_icid_verified(&mut new_cmd[2], icid);
            debug!(
                "MOVI, for vbdf {:#x}:{:#x}:{:#x}:{:#x} -> {:#x}:{:#x}:{:#x}:{:#x}, new vicid({}) -> icid({})",
                domain, vbus, vdevice, vfunction,
                bdf.domain, bdf.bus, bdf.device, bdf.function,
                vicid,
                icid
            );
        }
        _ => {
            debug!("other cmd, code: 0x{:x}", code);
        }
    }

    (new_cmd, Ghost(lpi_calls))
}

}

impl Cmdq {
    fn new() -> Self {
        let f = Frame::new_contiguous_with_base(
            CMDQ_PAGES_NUM,
            CMDQ_PAGES_NUM.trailing_zeros() as usize,
        )
        .unwrap();
        let r = Self {
            phy_addr: f.start_paddr(),
            readr: 0,
            writer: 0,
            frame: f,
            phy_base_list: [0; MAX_ZONE_NUM],
            cbaser_list: [0; MAX_ZONE_NUM],
            creadr_list: [0; MAX_ZONE_NUM],
            cwriter_list: [0; MAX_ZONE_NUM],
            cmdq_page_num: [0; MAX_ZONE_NUM],
        };
        r.init_real_cbaser();
        r
    }

    fn reset_vm(&mut self, zone_id: usize) {
        assert!(zone_id < MAX_ZONE_NUM, "Invalid zone id!");
        self.cbaser_list[zone_id] = 0;
        self.creadr_list[zone_id] = 0;
        self.cwriter_list[zone_id] = 0;
        self.cmdq_page_num[zone_id] = 0;
    }

    fn init_real_cbaser(&self) {
        let reg = host_gits_base() + GITS_CBASER;
        let writer = host_gits_base() + GITS_CWRITER;
        let mut val = 0xb800000000000400 | self.phy_addr;
        val = val | (CMDQ_PAGES_NUM - 1);
        let ctrl = host_gits_base() + GITS_CTRL;
        unsafe {
            let origin_ctrl = ptr::read_volatile(ctrl as *mut u32);
            ptr::write_volatile(ctrl as *mut u32, origin_ctrl & 0xfffffffeu32);
            ptr::write_volatile(reg as *mut u64, val as u64);
            ptr::write_volatile(writer as *mut u64, 0 as u64);
        }
    }

    fn set_cbaser(&mut self, zone_id: usize, value: usize) {
        assert!(zone_id < MAX_ZONE_NUM, "Invalid zone id!");

        self.set_cbaser_store_verified(zone_id, value);
        let gpa_base = value & 0xffffffffff000;
        unsafe {
            let _phy_base = match this_zone().read().gpm().page_table_query(gpa_base) {
                Ok(p) => self.phy_base_list[zone_id] = p.0,
                _ => {}
            };
        }
        self.set_cmdq_page_num_verified(zone_id, value);
        debug!(
            "zone_id: {}, cmdq base: {:#x}, page num: {}",
            zone_id, self.phy_base_list[zone_id], self.cmdq_page_num[zone_id]
        );
    }

    fn read_baser(&self, zone_id: usize) -> usize {
        assert!(zone_id < MAX_ZONE_NUM, "Invalid zone id!");

        self.read_baser_verified(zone_id)
    }

    fn set_cwriter(&mut self, zone_id: usize, value: usize) {
        assert!(zone_id < MAX_ZONE_NUM, "Invalid zone id!");
        if value == self.creadr_list[zone_id] {

            debug!("ignore first write");
        } else {
            self.insert_cmd(zone_id, value);
        }

        self.set_cwriter_store_verified(zone_id, value)
    }

    fn read_cwriter(&mut self, zone_id: usize) -> usize {
        assert!(zone_id < MAX_ZONE_NUM, "Invalid zone id!");

        self.read_cwriter_verified(zone_id)
    }

    fn read_creadr(&mut self, zone_id: usize) -> usize {
        assert!(zone_id < MAX_ZONE_NUM, "Invalid zone id!");

        self.read_creadr_verified(zone_id)
    }

}

static DT_LIST: RwLock<Vec<Arc<RwLock<DeviceTable>>>> = RwLock::new(vec![]);

static CMDQ: Once<Mutex<Cmdq>> = Once::new();

static CT_LIST: RwLock<Vec<Arc<RwLock<CollectionTable>>>> = RwLock::new(vec![]);

pub fn gits_init() {
    CMDQ.call_once(|| Mutex::new(Cmdq::new()));
    dt_list_init();
    ct_list_init();
}

fn dt_list_init() {
    info!("Virtual Device Tables init!");
    let mut list = DT_LIST.write();
    if list.is_empty() {
        for _ in 0..MAX_ZONE_NUM {
            list.push(Arc::new(RwLock::new(DeviceTable::new())));
        }
    }
}

fn ct_list_init() {
    info!("Virtual Collection Tables init!");
    let mut list = CT_LIST.write();
    if list.is_empty() {
        for _ in 0..MAX_ZONE_NUM {
            list.push(Arc::new(RwLock::new(CollectionTable::new())));
        }
    }
}

fn get_dt(zone_id: usize) -> Arc<RwLock<DeviceTable>> {
    assert!(zone_id < MAX_ZONE_NUM, "Invalid zone_id for DeviceTable!");
    let list = DT_LIST.read();
    list[zone_id].clone()
}

fn get_ct(zone_id: usize) -> Arc<RwLock<CollectionTable>> {
    assert!(
        zone_id < MAX_ZONE_NUM,
        "Invalid zone_id for CollectionTable!"
    );
    let list = CT_LIST.read();
    list[zone_id].clone()
}

pub fn set_cbaser(value: usize, zone_id: usize) {
    let mut cmdq = CMDQ.get().unwrap().lock();
    cmdq.set_cbaser(zone_id, value);
}

pub fn read_cbaser(zone_id: usize) -> usize {
    let cmdq = CMDQ.get().unwrap().lock();
    cmdq.read_baser(zone_id)
}

pub fn set_cwriter(value: usize, zone_id: usize) {
    let mut cmdq = CMDQ.get().unwrap().lock();
    cmdq.set_cwriter(zone_id, value);
}

pub fn read_cwriter(zone_id: usize) -> usize {
    let mut cmdq = CMDQ.get().unwrap().lock();
    cmdq.read_cwriter(zone_id)
}

pub fn read_creadr(zone_id: usize) -> usize {
    let mut cmdq = CMDQ.get().unwrap().lock();
    cmdq.read_creadr(zone_id)
}

pub fn read_dt_baser(zone_id: usize) -> usize {
    let binding = get_dt(zone_id);
    let dt = binding.read();
    dt.read_baser()
}

pub fn set_dt_baser(value: usize, zone_id: usize) {
    let binding = get_dt(zone_id);
    let mut dt = binding.write();
    dt.set_baser(value);
}

pub fn read_ct_baser(zone_id: usize) -> usize {
    let binding = get_ct(zone_id);
    let ct = binding.read();
    ct.read_baser()
}

pub fn set_ct_baser(value: usize, zone_id: usize) {
    let binding = get_ct(zone_id);
    let mut ct = binding.write();
    ct.set_baser(value);
}

pub fn gits_reset(zone_id: usize) {
    let mut cmdq = CMDQ.get().unwrap().lock();
    cmdq.reset_vm(zone_id);
    let dt_binding = get_dt(zone_id);
    let mut dt = dt_binding.write();
    dt.set_baser(0);
    let ct_binding = get_ct(zone_id);
    let mut ct = ct_binding.write();
    ct.set_baser(0);
}
