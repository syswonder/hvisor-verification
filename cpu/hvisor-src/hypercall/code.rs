// Copyright (c) 2025 Syswonder
// hvisor is licensed under Mulan PSL v2.
// You can use this software according to the terms and conditions of the Mulan PSL v2.
// You may obtain a copy of Mulan PSL v2 at:
//     http://license.coscl.org.cn/MulanPSL2
// THIS SOFTWARE IS PROVIDED ON AN "AS IS" BASIS, WITHOUT WARRANTIES OF ANY KIND, EITHER
// EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO NON-INFRINGEMENT, MERCHANTABILITY OR
// FIT FOR A PARTICULAR PURPOSE.
// See the Mulan PSL v2 for more details.
use vstd::prelude::*;

verus! {

#[derive(Debug, Eq, PartialEq, Copy, Clone)]
pub enum HyperCallCode {
    HvVirtioInit,
    HvVirtioInjectIrq,
    HvVirtioGetIrq,
    HvZoneStart,
    HvZoneShutdown,
    HvZoneList,
    HvClearInjectIrq,
    HvIvcInfo,
    HvConfigCheck,
    HvVirtioPCI,
    HvZoneSetBootMode,
    HvGetEcamBase,
}

pub open spec fn hypercall_code_to_u64_spec(code: HyperCallCode) -> u64 {
    match code {
        HyperCallCode::HvVirtioInit => 0,
        HyperCallCode::HvVirtioInjectIrq => 1,
        HyperCallCode::HvZoneStart => 2,
        HyperCallCode::HvZoneShutdown => 3,
        HyperCallCode::HvZoneList => 4,
        HyperCallCode::HvIvcInfo => 5,
        HyperCallCode::HvConfigCheck => 6,
        HyperCallCode::HvVirtioPCI => 7,
        HyperCallCode::HvZoneSetBootMode => 8,
        HyperCallCode::HvGetEcamBase => 9,
        HyperCallCode::HvClearInjectIrq => 11,
        HyperCallCode::HvVirtioGetIrq => 86,
    }
}

pub open spec fn is_valid_hypercall_code(v: u64) -> bool {
    v == 0 || v == 1 || v == 2 || v == 3 || v == 4 || v == 5 || v == 6
        || v == 7 || v == 8 || v == 9 || v == 11 || v == 86
}

pub open spec fn u64_to_hypercall_code(v: u64) -> HyperCallCode
    recommends is_valid_hypercall_code(v)
{
    if v == 0 {
        HyperCallCode::HvVirtioInit
    } else if v == 1 {
        HyperCallCode::HvVirtioInjectIrq
    } else if v == 86 {
        HyperCallCode::HvVirtioGetIrq
    } else if v == 2 {
        HyperCallCode::HvZoneStart
    } else if v == 3 {
        HyperCallCode::HvZoneShutdown
    } else if v == 4 {
        HyperCallCode::HvZoneList
    } else if v == 11 {
        HyperCallCode::HvClearInjectIrq
    } else if v == 5 {
        HyperCallCode::HvIvcInfo
    } else if v == 6 {
        HyperCallCode::HvConfigCheck
    } else if v == 7 {
        HyperCallCode::HvVirtioPCI
    } else if v == 8 {
        HyperCallCode::HvZoneSetBootMode
    } else {
        HyperCallCode::HvGetEcamBase
    }
}

pub fn hypercall_code_to_u64(code: HyperCallCode) -> (r: u64)
    ensures
        r == hypercall_code_to_u64_spec(code),
{
    match code {
        HyperCallCode::HvVirtioInit => 0,
        HyperCallCode::HvVirtioInjectIrq => 1,
        HyperCallCode::HvZoneStart => 2,
        HyperCallCode::HvZoneShutdown => 3,
        HyperCallCode::HvZoneList => 4,
        HyperCallCode::HvIvcInfo => 5,
        HyperCallCode::HvConfigCheck => 6,
        HyperCallCode::HvVirtioPCI => 7,
        HyperCallCode::HvZoneSetBootMode => 8,
        HyperCallCode::HvGetEcamBase => 9,
        HyperCallCode::HvClearInjectIrq => 11,
        HyperCallCode::HvVirtioGetIrq => 86,
    }
}

pub fn try_from_u64(v: u64) -> (r: Option<HyperCallCode>)
    ensures
        is_valid_hypercall_code(v) ==> r == Some(u64_to_hypercall_code(v)),
        !is_valid_hypercall_code(v) ==> r.is_none(),
        r.is_none() ==> !is_valid_hypercall_code(v),
        r.is_some() ==> hypercall_code_to_u64_spec(r.unwrap()) == v,
{
    if v == 0 {
        Some(HyperCallCode::HvVirtioInit)
    } else if v == 1 {
        Some(HyperCallCode::HvVirtioInjectIrq)
    } else if v == 86 {
        Some(HyperCallCode::HvVirtioGetIrq)
    } else if v == 2 {
        Some(HyperCallCode::HvZoneStart)
    } else if v == 3 {
        Some(HyperCallCode::HvZoneShutdown)
    } else if v == 4 {
        Some(HyperCallCode::HvZoneList)
    } else if v == 11 {
        Some(HyperCallCode::HvClearInjectIrq)
    } else if v == 5 {
        Some(HyperCallCode::HvIvcInfo)
    } else if v == 6 {
        Some(HyperCallCode::HvConfigCheck)
    } else if v == 7 {
        Some(HyperCallCode::HvVirtioPCI)
    } else if v == 8 {
        Some(HyperCallCode::HvZoneSetBootMode)
    } else if v == 9 {
        Some(HyperCallCode::HvGetEcamBase)
    } else {
        None
    }
}

pub open spec fn requires_root_zone(code: HyperCallCode) -> bool {
    match code {
        HyperCallCode::HvVirtioInit
        | HyperCallCode::HvVirtioInjectIrq
        | HyperCallCode::HvZoneStart
        | HyperCallCode::HvZoneShutdown
        | HyperCallCode::HvClearInjectIrq
        | HyperCallCode::HvVirtioPCI
        | HyperCallCode::HvZoneSetBootMode => true,
        HyperCallCode::HvZoneList
        | HyperCallCode::HvIvcInfo
        | HyperCallCode::HvConfigCheck
        | HyperCallCode::HvGetEcamBase
        | HyperCallCode::HvVirtioGetIrq => false,
    }
}

pub fn requires_root_zone_exec(code: HyperCallCode) -> (r: bool)
    ensures
        r == requires_root_zone(code),
{
    match code {
        HyperCallCode::HvVirtioInit
        | HyperCallCode::HvVirtioInjectIrq
        | HyperCallCode::HvZoneStart
        | HyperCallCode::HvZoneShutdown
        | HyperCallCode::HvClearInjectIrq
        | HyperCallCode::HvVirtioPCI
        | HyperCallCode::HvZoneSetBootMode => true,
        HyperCallCode::HvZoneList
        | HyperCallCode::HvIvcInfo
        | HyperCallCode::HvConfigCheck
        | HyperCallCode::HvGetEcamBase
        | HyperCallCode::HvVirtioGetIrq => false,
    }
}

pub open spec fn hypercall_dispatch_target(code: HyperCallCode) -> u64 {
    match code {
        HyperCallCode::HvVirtioInit => 1,
        HyperCallCode::HvVirtioInjectIrq => 2,
        HyperCallCode::HvVirtioGetIrq => 3,
        HyperCallCode::HvZoneStart => 4,
        HyperCallCode::HvZoneShutdown => 5,
        HyperCallCode::HvZoneList => 6,
        HyperCallCode::HvClearInjectIrq => 7,
        HyperCallCode::HvIvcInfo => 8,
        HyperCallCode::HvConfigCheck => 9,
        HyperCallCode::HvVirtioPCI => 10,
        HyperCallCode::HvZoneSetBootMode => 11,
        HyperCallCode::HvGetEcamBase => 12,
    }
}

proof fn lemma_hypercall_codes_unique()
    ensures
        forall|a: HyperCallCode, b: HyperCallCode|
            a != b ==> hypercall_code_to_u64_spec(a) != hypercall_code_to_u64_spec(b),
{}

proof fn lemma_round_trip()
    ensures
        forall|v: u64| is_valid_hypercall_code(v) ==>
            hypercall_code_to_u64_spec(u64_to_hypercall_code(v)) == v,
{}

proof fn lemma_inverse_round_trip()
    ensures
        forall|c: HyperCallCode|
            u64_to_hypercall_code(hypercall_code_to_u64_spec(c)) == c,
{}

proof fn lemma_dispatch_targets_unique()
    ensures
        forall|a: HyperCallCode, b: HyperCallCode|
            a != b ==> hypercall_dispatch_target(a) != hypercall_dispatch_target(b),
        forall|c: HyperCallCode| hypercall_dispatch_target(c) >= 1 && hypercall_dispatch_target(c) <= 12,
{}

proof fn lemma_root_permission_classification()
    ensures
        requires_root_zone(HyperCallCode::HvVirtioInit),
        requires_root_zone(HyperCallCode::HvVirtioInjectIrq),
        requires_root_zone(HyperCallCode::HvZoneStart),
        requires_root_zone(HyperCallCode::HvZoneShutdown),
        requires_root_zone(HyperCallCode::HvClearInjectIrq),
        requires_root_zone(HyperCallCode::HvVirtioPCI),
        requires_root_zone(HyperCallCode::HvZoneSetBootMode),
        !requires_root_zone(HyperCallCode::HvZoneList),
        !requires_root_zone(HyperCallCode::HvIvcInfo),
        !requires_root_zone(HyperCallCode::HvConfigCheck),
        !requires_root_zone(HyperCallCode::HvGetEcamBase),
        !requires_root_zone(HyperCallCode::HvVirtioGetIrq),
{}

proof fn lemma_concrete_values()
    ensures
        hypercall_code_to_u64_spec(HyperCallCode::HvVirtioInit) == 0,
        hypercall_code_to_u64_spec(HyperCallCode::HvVirtioInjectIrq) == 1,
        hypercall_code_to_u64_spec(HyperCallCode::HvZoneStart) == 2,
        hypercall_code_to_u64_spec(HyperCallCode::HvZoneShutdown) == 3,
        hypercall_code_to_u64_spec(HyperCallCode::HvZoneList) == 4,
        hypercall_code_to_u64_spec(HyperCallCode::HvIvcInfo) == 5,
        hypercall_code_to_u64_spec(HyperCallCode::HvConfigCheck) == 6,
        hypercall_code_to_u64_spec(HyperCallCode::HvVirtioPCI) == 7,
        hypercall_code_to_u64_spec(HyperCallCode::HvZoneSetBootMode) == 8,
        hypercall_code_to_u64_spec(HyperCallCode::HvGetEcamBase) == 9,
        hypercall_code_to_u64_spec(HyperCallCode::HvClearInjectIrq) == 11,
        hypercall_code_to_u64_spec(HyperCallCode::HvVirtioGetIrq) == 86,
{}

}

impl HyperCallCode {
    pub fn try_from(value: u64) -> Result<Self, ()> {
        try_from_u64(value).ok_or(())
    }
}
