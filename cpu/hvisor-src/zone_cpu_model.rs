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

pub open spec fn cpu_maps_wf(g2p: Seq<Option<usize>>, p2g: Seq<Option<usize>>) -> bool {
    g2p.len() == p2g.len()
        && (forall|i: int|
            0 <= i < g2p.len() && g2p[i].is_some() ==>
                0 <= g2p[i].unwrap() < p2g.len()
                    && p2g[g2p[i].unwrap() as int] == Some(i as usize))
        && (forall|i: int|
            0 <= i < p2g.len() && p2g[i].is_some() ==>
                0 <= p2g[i].unwrap() < g2p.len()
                    && g2p[p2g[i].unwrap() as int] == Some(i as usize))
}

pub open spec fn map_cpu_spec(
    g2p: Seq<Option<usize>>,
    p2g: Seq<Option<usize>>,
    guest: usize,
    phys: usize,
) -> (Seq<Option<usize>>, Seq<Option<usize>>)
    recommends
        guest < g2p.len(),
        phys < p2g.len(),
        cpu_maps_wf(g2p, p2g),
{
    let cleared_p2g = if g2p[guest as int].is_some()
        && p2g[g2p[guest as int].unwrap() as int] == Some(guest) {
        p2g.update(g2p[guest as int].unwrap() as int, None)
    } else {
        p2g
    };
    let cleared_g2p = if p2g[phys as int].is_some()
        && g2p[p2g[phys as int].unwrap() as int] == Some(phys) {
        g2p.update(p2g[phys as int].unwrap() as int, None)
    } else {
        g2p
    };
    (
        cleared_g2p.update(guest as int, Some(phys)),
        cleared_p2g.update(phys as int, Some(guest)),
    )
}

pub fn map_cpu_verified(
    g2p: &mut [Option<usize>],
    p2g: &mut [Option<usize>],
    guest: usize,
    phys: usize,
)
    requires
        old(g2p).len() == old(p2g).len(),
        guest >= old(g2p).len() || phys >= old(p2g).len() || cpu_maps_wf(old(g2p)@, old(p2g)@),
    ensures
        guest >= old(g2p).len() || phys >= old(p2g).len() ==>
            final(g2p)@ == old(g2p)@ && final(p2g)@ == old(p2g)@,
        guest < old(g2p).len() && phys < old(p2g).len() ==>
            final(g2p)@ == map_cpu_spec(old(g2p)@, old(p2g)@, guest, phys).0
                && final(p2g)@ == map_cpu_spec(old(g2p)@, old(p2g)@, guest, phys).1,
        guest < old(g2p).len() && phys < old(p2g).len() ==>
            final(g2p)@[guest as int] == Some(phys)
                && final(p2g)@[phys as int] == Some(guest),
        guest < old(g2p).len() && phys < old(p2g).len() ==>
            cpu_maps_wf(final(g2p)@, final(p2g)@),
{
    if guest >= g2p.len() || phys >= p2g.len() {
        return;
    }
    if let Some(old_phys_cpu) = g2p[guest] {
        if p2g[old_phys_cpu] == Some(guest) {
            p2g[old_phys_cpu] = None;
        }
    }
    if let Some(old_guest_cpu) = p2g[phys] {
        if g2p[old_guest_cpu] == Some(phys) {
            g2p[old_guest_cpu] = None;
        }
    }
    g2p[guest] = Some(phys);
    p2g[phys] = Some(guest);
}

proof fn lemma_cpu_maps_injective(g2p: Seq<Option<usize>>, p2g: Seq<Option<usize>>)
    requires
        cpu_maps_wf(g2p, p2g),
        g2p.len() <= usize::MAX,
    ensures
        forall|i: int, j: int, phys: usize|
            0 <= i < g2p.len() && 0 <= j < g2p.len()
                && g2p[i] == Some(phys) && g2p[j] == Some(phys) ==> i == j,
        forall|i: int, j: int, guest: usize|
            0 <= i < p2g.len() && 0 <= j < p2g.len()
                && p2g[i] == Some(guest) && p2g[j] == Some(guest) ==> i == j,
{
    assert forall|i: int, j: int, phys: usize|
        0 <= i < g2p.len() && 0 <= j < g2p.len()
            && g2p[i] == Some(phys) && g2p[j] == Some(phys) implies i == j by {
        assert(0 <= g2p[i].unwrap() < p2g.len());
        assert(0 <= g2p[j].unwrap() < p2g.len());
        assert(p2g[g2p[i].unwrap() as int] == Some(i as usize));
        assert(p2g[g2p[j].unwrap() as int] == Some(j as usize));
        assert(i as usize == j as usize);
        assert(i as usize as int == i);
        assert(j as usize as int == j);
    }
    assert forall|i: int, j: int, guest: usize|
        0 <= i < p2g.len() && 0 <= j < p2g.len()
            && p2g[i] == Some(guest) && p2g[j] == Some(guest) implies i == j by {
        assert(0 <= p2g[i].unwrap() < g2p.len());
        assert(0 <= p2g[j].unwrap() < g2p.len());
        assert(g2p[p2g[i].unwrap() as int] == Some(i as usize));
        assert(g2p[p2g[j].unwrap() as int] == Some(j as usize));
        assert(i as usize == j as usize);
        assert(i as usize as int == i);
        assert(j as usize as int == j);
    }
}

}
