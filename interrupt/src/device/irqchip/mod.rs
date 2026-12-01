#[path = "../../../hvisor-src/device/irqchip/gicv3/mod.rs"]
pub mod gicv3;

pub use gicv3::{gicv3_handle_irq_el1 as gic_handle_irq, inject_irq};
