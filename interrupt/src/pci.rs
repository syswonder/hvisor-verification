use vstd::prelude::*;

pub mod msix {

    use vstd::prelude::*;

    verus! {

    #[derive(Debug)]
    pub struct MsixTableEntry {
        pub msg_data: u32,
    }

    impl MsixTableEntry {

        pub fn get_msg_data(&self) -> u32 {
            self.msg_data
        }
    }

    pub trait MsixBackend: core::fmt::Debug + Sync + Send {
        fn activate_irq(&self, device_id: usize, vector: &MsixTableEntry);
        fn enable(&mut self);
        fn disable(&mut self);
    }

    }
}

pub mod pci_struct {

    use vstd::prelude::*;

    verus! {

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Bdf {
        pub domain: u8,
        pub bus: u8,
        pub device: u8,
        pub function: u8,
    }

    impl Bdf {
        pub fn new(domain: u8, bus: u8, device: u8, function: u8) -> Self {
            Self {
                domain,
                bus,
                device,
                function,
            }
        }
    }

    pub struct VirtualPciConfigSpaceReadGuard;

    impl VirtualPciConfigSpaceReadGuard {

        #[verifier::external_body]
        pub fn get_bdf(&self) -> Bdf {
            unimplemented!()
        }
    }

    pub struct ArcRwLockVirtualPciConfigSpace;

    impl ArcRwLockVirtualPciConfigSpace {

        #[verifier::external_body]
        pub fn read(&self) -> VirtualPciConfigSpaceReadGuard {
            unimplemented!()
        }
    }

    pub struct VirtualRootComplex;

    impl VirtualRootComplex {

        #[verifier::external_body]
        pub fn get(&self, _bdf: &Bdf) -> Option<&ArcRwLockVirtualPciConfigSpace> {
            unimplemented!()
        }
    }

    }
}
