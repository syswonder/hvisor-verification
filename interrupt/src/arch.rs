use vstd::prelude::*;

pub mod aarch64 {
    pub mod sysreg {

        use vstd::prelude::*;

        verus! {

        #[verifier::external_body]
        pub fn sysreg_read(_name: &str) -> (r: u64)
            ensures
                r == crate::verus::hw::sysreg_view(_name@),
        {
            unimplemented!()
        }

        #[verifier::external_body]
        pub fn sysreg_write(_name: &str, _val: u64) {
            unimplemented!()
        }

        #[verifier::external_body]
        pub unsafe fn smc_arg1_call(_arg0: i64) -> i64 {
            unimplemented!()
        }

        }

        macro_rules! read_sysreg {
            ($name:ident) => {
                $crate::arch::aarch64::sysreg::sysreg_read(::core::stringify!($name))
            };
        }
        pub(crate) use read_sysreg;

        macro_rules! write_sysreg {
            ($name:ident, $value:expr) => {{
                let v: u64 = $value;
                $crate::arch::aarch64::sysreg::sysreg_write(::core::stringify!($name), v)
            }};
        }
        pub(crate) use write_sysreg;

        macro_rules! smc_arg1 {
            ($value:expr) => {{
                unsafe { $crate::arch::aarch64::sysreg::smc_arg1_call($value as i64) }
            }};
        }
        pub(crate) use smc_arg1;
    }
}

pub mod cpu {

    use vstd::prelude::*;

    verus! {

    #[verifier::external_body]
    pub fn this_cpu_id() -> (r: usize)
        ensures
            r as int == crate::verus::context::current_cpu(),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    pub fn cpuid_to_mpidr_affinity(_cpuid: u64) -> (r: (u64, u64, u64, u64))
        ensures
            r == crate::verus::context::spec_mpidr_affinity(_cpuid),
    {
        unimplemented!()
    }

    }
}

pub mod zone {

    use vstd::prelude::*;

    verus! {

    #[derive(Debug, Clone)]
    pub enum GicConfig {
        Gicv2(Gicv2Config),
        Gicv3(Gicv3Config),
    }

    #[repr(C)]
    #[derive(Debug, Clone)]
    pub struct Gicv2Config {
        pub gicd_base: usize,
        pub gicd_size: usize,
        pub gicc_base: usize,
        pub gicc_size: usize,
        pub gicc_offset: usize,
        pub gich_base: usize,
        pub gich_size: usize,
        pub gicv_base: usize,
        pub gicv_size: usize,
    }

    #[repr(C)]
    #[derive(Debug, Clone)]
    pub struct Gicv3Config {
        pub gicd_base: usize,
        pub gicd_size: usize,
        pub gicr_base: usize,
        pub gicr_size: usize,
        pub gits_base: usize,
        pub gits_size: usize,
    }

    #[repr(C)]
    #[derive(Debug, Clone)]
    pub struct HvArchZoneConfig {
        pub is_aarch32: u8,
        pub gic_config: GicConfig,
    }

    }
}
