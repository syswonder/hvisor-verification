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
use crate::arch::zone::HvArchZoneConfig;
use crate::config::HvZoneConfig;
use crate::zone::Zone;

#[cfg(target_arch = "loongarch64")]
pub fn handle_virtio_irq_event() {
    ls7a2000::sync_guest_irqs();
}

#[cfg(not(target_arch = "loongarch64"))]
pub fn handle_virtio_irq_event() {
    crate::device::virtio_trampoline::handle_virtio_irq();
}

#[cfg(all(irq_gicv2, target_arch = "aarch64"))]
pub mod gicv2;
#[cfg(all(irq_gicv2, target_arch = "aarch64"))]
pub use gicv2::{
    gic::inject_irq, gicd::set_ispender, percpu_init, primary_init_early, primary_init_late,
    vgic::set_sgi_irq,
};

#[cfg(all(irq_gicv3, target_arch = "aarch64"))]
pub mod gicv3;
#[cfg(all(irq_gicv3, target_arch = "aarch64"))]
pub use gicv3::{
    gicd::set_ispender, inject_irq, percpu_init, primary_init_early, primary_init_late,
};

#[cfg(all(target_arch = "aarch64", irq_gicv3))]
pub use gicv3::gicv3_handle_irq_el1 as gic_handle_irq;

#[cfg(all(target_arch = "aarch64", not(irq_gicv3)))]
pub fn gic_handle_irq() {
    #[cfg(irq_gicv2)]
    gicv2::gic::gicv2_handle_irq();
}

#[cfg(target_arch = "aarch64")]
pub fn gic_send_event(cpu_id: u64, sgi_num: u64) {
    #[cfg(irq_gicv3)]
    {

        let _ = gicv3::gic_send_event_verified(cpu_id, sgi_num);
    }
    #[cfg(irq_gicv2)]
    {
        let sgi_id: u64 = sgi_num;
        let target_list: u64 = 1 << cpu_id;
        set_sgi_irq(sgi_id as usize, target_list as usize, 0);
    }
}

impl Zone {
    pub fn virqc_init(&mut self, _config: &HvZoneConfig) {
        #[cfg(all(plic, target_arch = "riscv64"))]
        {
            self.vplic_init(_config);
        }
        #[cfg(all(aia, target_arch = "riscv64"))]
        {
            self.vaplic_init(_config);
            self.vimsic_init(_config);
        }
    }

    pub fn mmio_init(&mut self, hv_config: &HvArchZoneConfig) {
        #[cfg(all(irq_gicv2, target_arch = "aarch64"))]
        {
            self.vgicv2_mmio_init(hv_config);
            self.vgicv2_remap_init(hv_config);
        }
        #[cfg(all(irq_gicv3, target_arch = "aarch64"))]
        {
            self.vgicv3_mmio_init(hv_config);
        }
        #[cfg(all(plic, target_arch = "riscv64"))]
        {
            self.vplic_mmio_init(hv_config);
        }
        #[cfg(all(aia, target_arch = "riscv64"))]
        {
            self.vaplic_mmio_init(hv_config);
        }
        #[cfg(all(hypervisor_v0_6, target_arch = "riscv64"))]
        {
            #[cfg(sifive_ccache)]
            self.virtual_sifive_ccache_mmio_init();
            #[cfg(eic7700_sysreg)]
            self.virtual_syscon_mmio_init();
        }
        #[cfg(target_arch = "x86_64")]
        {
            self.ioapic_mmio_init(hv_config);

        }
    }
}

#[cfg(all(aclint, target_arch = "riscv64"))]
pub mod aclint;

#[cfg(all(plic, target_arch = "riscv64"))]
pub mod plic;

#[cfg(all(plic, target_arch = "riscv64"))]
pub use plic::{inject_irq, percpu_init, primary_init_late};

#[cfg(all(aia, target_arch = "riscv64"))]
pub mod aia;

#[cfg(all(aia, target_arch = "riscv64"))]
pub use aia::{host_aplic, inject_irq, percpu_init, primary_init_late};

#[cfg(target_arch = "riscv64")]
pub fn primary_init_early() {

    #[cfg(plic)]
    plic::primary_init_early();
    #[cfg(aia)]
    aia::primary_init_early();
    #[cfg(aclint)]
    aclint::aclint_init(crate::platform::ACLINT_SSWI_BASE);
}

#[cfg(target_arch = "loongarch64")]
pub mod ls7a2000;

#[cfg(target_arch = "x86_64")]
pub mod pic;

#[cfg(target_arch = "loongarch64")]
pub use ls7a2000::{inject_irq, percpu_init, primary_init_early, primary_init_late};

#[cfg(target_arch = "x86_64")]
pub use pic::{inject_irq, inject_vector, percpu_init, primary_init_early, primary_init_late};
