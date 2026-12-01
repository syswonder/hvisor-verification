use crate::arch::aarch64::{cpu_model::GeneralRegisters, trap, trap_model::*};
use vstd::prelude::*;

mod boundary {
    use super::*;

    verus! {

    pub(super) struct TrapExit<'a> {
        regs: &'a mut GeneralRegisters,
        entry: Ghost<u64>,
        returned: Ghost<bool>,
    }

    impl<'a> TrapExit<'a> {
        pub(super) closed spec fn reason(&self) -> u64 { self.entry@ }
        pub(super) closed spec fn handler_returned(&self) -> bool { self.returned@ }

        pub(super) fn new(regs: &'a mut GeneralRegisters) -> (out: Self)
            ensures out.reason() == old(regs).exit_reason, !out.handler_returned(),
        {
            let entry = Ghost(regs.exit_reason);
            Self { regs, entry, returned: Ghost(false) }
        }

        #[verifier::external_body]
        pub(super) fn handle_irq(self) -> (out: Self)
            requires self.reason() == ExceptionType::EXIT_REASON_EL1_IRQ ||
                     self.reason() == ExceptionType::EXIT_REASON_EL1_AARCH32_IRQ,
                     !self.handler_returned(),
            ensures out.reason() == self.reason(), out.handler_returned(),
        {
            trap::irqchip_handle_irq1();
            Self { returned: Ghost(true), ..self }
        }

        #[verifier::external_body]
        pub(super) fn handle_sync(self) -> (out: Self)
            requires self.reason() == ExceptionType::EXIT_REASON_EL1_ABORT ||
                     self.reason() == ExceptionType::EXIT_REASON_EL1_AARCH32_ABORT,
                     !self.handler_returned(),
            ensures out.reason() == self.reason(), out.handler_returned(),
        {
            trap::arch_handle_trap_el1(self.regs);
            Self { returned: Ghost(true), ..self }
        }

        #[verifier::external_body]
        pub(super) fn el2_abort(self) -> !
            requires self.reason() == ExceptionType::EXIT_REASON_EL2_ABORT,
        {
            trap::arch_handle_trap_el2(self.regs)
        }

        #[verifier::external_body]
        pub(super) fn el2_irq(self) -> !
            requires self.reason() == ExceptionType::EXIT_REASON_EL2_IRQ,
        {
            trap::irqchip_handle_irq2()
        }

        #[verifier::external_body]
        pub(super) fn unknown(self, reason: u64) -> !
            requires reason == self.reason(), !valid_exit_reason(reason),
        {
            trap::arch_dump_exit(reason)
        }

        #[verifier::external_body]
        pub(super) fn resume(self, entry: Ghost<u64>) -> !
            requires self.handler_returned(), self.reason() == entry@,
                     exit_dispatch_target(entry@) == 1 || exit_dispatch_target(entry@) == 2,
        {
            unsafe { trap::vmreturn(self.regs as *const _ as usize) }
        }
    }

    }
}

verus! {

pub fn arch_handle_exit_verified(regs: &mut GeneralRegisters) -> ! {
    let reason = regs.exit_reason;
    let frame = boundary::TrapExit::new(regs);
    let handled = match exit_dispatch_target_exec(reason) {
        1 => frame.handle_irq(),
        2 => frame.handle_sync(),
        3 => frame.el2_abort(),
        4 => frame.el2_irq(),
        _ => frame.unknown(reason),
    };
    handled.resume(Ghost(reason))
}

}
