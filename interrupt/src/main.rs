#![allow(unused_attributes)]
#![no_std]

#[macro_use]
extern crate alloc;

macro_rules! trace { ($($t:tt)*) => {{}} }
macro_rules! debug { ($($t:tt)*) => {{}} }
macro_rules! info { ($($t:tt)*) => {{}} }
macro_rules! warn { ($($t:tt)*) => {{}} }
macro_rules! error { ($($t:tt)*) => {{}} }

pub mod arch;
pub mod config;
pub mod consts;
pub mod cpu_data;
pub mod device;
pub mod error;
pub mod event;
pub mod fp02_sub4_harness;
pub mod hypercall;
pub mod memory;
pub mod pci;
#[path = "../hvisor-src/verus/mod.rs"]
pub mod verus;
pub mod platform;
pub mod zone;

fn main() {}
