#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Standalone Contextual-DAG Builder for Choiceless ZF(j) + Reinhardt and ZF(j) + DC_chain + Reinhardt.

Embeds the MIT-licensed ZF171 register-machine DAG skeleton (James Chang, TreeData.lean)
so offline verification requires zero external repository files.
"""

from __future__ import annotations

import math
import random
from collections import Counter
from typing import Dict, List, Optional, Sequence, Tuple

from cdag_vm import DAGBuilder, DAGPrim, DAGTree
from calculus_rdc import StackEmit

# MIT-licensed ZF171 DAG node table (James Chang, TreeData.lean).
_ZF171_NODES = [('L', 'dec', 5, 0), ('L', 'dec', 6, 0), ('L', 'continueTo', -1, 2), ('N', 1, 2), ('L', 'breakTo', -1, 1), ('N', 3, 4), ('N', 0, 5), ('N', 6, 1), ('L', 'continueTo', -1, 1), ('N', 0, 8), ('N', 9, 5), ('N', 7, 10), ('L', 'halt', -1, 0), ('N', 11, 12), ('L', 'dec', 2, 0), ('L', 'incContinue', 7, 2), ('N', 1, 15), ('L', 'dec', 7, 0), ('L', 'incContinue', 6, 1), ('N', 17, 18), ('N', 16, 19), ('L', 'incContinue', 6, 2), ('N', 20, 21), ('N', 14, 22), ('L', 'incContinue', 2, 1), ('N', 17, 24), ('N', 23, 25), ('L', 'incContinue', 5, 1), ('N', 1, 27), ('N', 26, 28), ('N', 13, 29), ('L', 'dec', 8, 0), ('N', 31, 4), ('L', 'dec', 0, 0), ('L', 'inc', 7, 0), ('N', 34, 21), ('N', 33, 35), ('L', 'inc', 0, 0), ('L', 'decCont1', 6, 0), ('N', 37, 38), ('N', 36, 39), ('N', 32, 40), ('N', 31, 22), ('L', 'incContinue', 8, 1), ('N', 17, 43), ('N', 42, 44), ('L', 'incContinue', 3, 1), ('N', 1, 46), ('N', 45, 47), ('N', 41, 48), ('L', 'dec', 3, 0), ('N', 14, 18), ('L', 'inc', 1, 0), ('L', 'dec', 1, 0), ('N', 53, 18), ('N', 16, 54), ('N', 55, 38), ('N', 52, 56), ('N', 57, 25), ('N', 51, 58), ('N', 52, 21), ('N', 0, 60), ('N', 61, 28), ('N', 59, 62), ('L', 'dec', 4, 0), ('N', 64, 60), ('L', 'incContinue', 4, 1), ('N', 1, 66), ('N', 65, 67), ('N', 59, 68), ('N', 52, 52), ('N', 70, 70), ('L', 'decCont1', 7, 0), ('N', 71, 72), ('N', 57, 73), ('N', 26, 74), ('N', 69, 75), ('N', 76, 52), ('N', 63, 77), ('N', 45, 28), ('N', 78, 79), ('N', 50, 60), ('N', 81, 47), ('N', 59, 82), ('N', 83, 76), ('N', 45, 67), ('N', 85, 76), ('N', 84, 86), ('N', 83, 75), ('N', 69, 88), ('N', 63, 88), ('N', 63, 75), ('N', 91, 52), ('N', 92, 52), ('N', 69, 93), ('N', 75, 94), ('N', 75, 95), ('N', 52, 75), ('N', 52, 97), ('N', 59, 98), ('N', 92, 99), ('N', 52, 100), ('N', 52, 77), ('N', 90, 102), ('N', 101, 103), ('N', 88, 97), ('N', 83, 100), ('N', 105, 106), ('N', 78, 107), ('N', 69, 100), ('N', 92, 109), ('N', 76, 110), ('N', 96, 94), ('N', 83, 112), ('N', 83, 93), ('N', 98, 88), ('N', 115, 52), ('N', 84, 116), ('N', 90, 70), ('N', 89, 116), ('N', 118, 119), ('N', 117, 120), ('N', 114, 121), ('N', 99, 95), ('N', 123, 97), ('N', 75, 100), ('N', 125, 75), ('N', 114, 126), ('N', 83, 127), ('N', 128, 92), ('N', 83, 129), ('N', 83, 120), ('N', 130, 131), ('N', 75, 77), ('N', 133, 127), ('N', 99, 134), ('N', 133, 135), ('N', 130, 136), ('N', 75, 99), ('L', 'inc', 7, 0), ('N', 139, 21), ('N', 50, 140), ('N', 138, 141), ('L', 'clrDec', 1, 0), ('N', 11, 143), ('N', 144, 19), ('N', 64, 27), ('N', 146, 11), ('N', 145, 147), ('N', 142, 148), ('N', 105, 149), ('N', 137, 150), ('N', 132, 151), ('N', 124, 152), ('N', 122, 153), ('N', 105, 154), ('N', 113, 155), ('N', 111, 156), ('N', 108, 157), ('N', 104, 158), ('N', 96, 159), ('N', 90, 160), ('N', 89, 161), ('N', 87, 162), ('N', 80, 163), ('N', 50, 164), ('N', 11, 69), ('N', 54, 166), ('N', 86, 167), ('N', 165, 168), ('L', 'continueTo', -1, 3), ('N', 169, 170), ('N', 50, 171), ('N', 54, 62), ('N', 172, 173), ('N', 49, 174), ('N', 175, 21), ('N', 30, 176)]


def load_embedded_zf171_dag() -> DAGTree:
    from cdag_vm.ir import DAGNode
    nodes = []
    for idx, item in enumerate(_ZF171_NODES):
        if item[0] == "L":
            nodes.append(DAGNode(nid=idx, size=1, leaf=DAGPrim(item[1], item[2], item[3])))
        else:
            l, r = item[1], item[2]
            nodes.append(DAGNode(nid=idx, size=nodes[l].size + nodes[r].size, left=l, right=r))
    return DAGTree(nodes=nodes, root_id=len(nodes) - 1, num_regs=9)


ZF171_PERM = [6, 2, 0, 4, 5, 7, 8, 1, 3]


# ---------------------------------------------------------------------------
# 1. Base ZF171 / zf_173 Control Infrastructure with MUL6P6 opI (+1 DAG Node)
# ---------------------------------------------------------------------------

def init_base_builder(use_zf171_refill: bool = True) -> Tuple[DAGBuilder, Dict[str, int], Dict[str, int]]:
    """Copy ZF171's (or zf_173's) exact control/macro nodes into a fresh hash-consed
    DAGBuilder, upgrading `dagNd_71` (t += 4) -> `t += 6` inside `dagNd_73` (opI = MUL6P6)!
    """
    src_dag = load_embedded_zf171_dag()
    b = DAGBuilder(9)
    old_to_new: Dict[int, int] = {}

    needed_src = set(range(0, 87)) | {
        139, 140, 141, 143, 144, 145, 146, 147, 148, 166, 167, 168, 170, 173
    }

    def copy_node(oid: int) -> int:
        if oid in old_to_new:
            return old_to_new[oid]
        nd = src_dag.nodes[oid]
        if nd.is_leaf:
            nid = b.leaf(nd.leaf)
        elif oid == 73:
            # UPGRADE MUL4P4 -> MUL6P6 (+1 internal DAG node: inc6 = node(inc4, inc2))!
            inc2 = copy_node(70)
            inc4 = copy_node(71)
            inc6 = b.node(inc4, inc2)
            dec7 = copy_node(72)
            nid = b.node(inc6, dec7)
        else:
            nid = b.node(copy_node(nd.left), copy_node(nd.right))
        old_to_new[oid] = nid
        return nid

    for oid in sorted(needed_src):
        copy_node(oid)

    atom_nids = {
        "inc1": old_to_new[52],
        "inc2": old_to_new[70],
        "inc4": old_to_new[71],
        "p0": old_to_new[59],
        "ph": old_to_new[63],
        "pd": old_to_new[69],
        "pa": old_to_new[83],
        "opI": old_to_new[75],
        "unpH": old_to_new[79],
        "a7Head": old_to_new[86],
        "aToT": old_to_new[141],
        "gate": old_to_new[148],
    }
    ctrl_nids = {
        "shift_blk": old_to_new[30],
        "refill_dec": old_to_new[49],
        "dec_a": old_to_new[50],
        "mp_blk": old_to_new[168],
        "cont3": old_to_new[170],
        "shift_prep": old_to_new[173],
        "inc_cont_s1_2": old_to_new[21],
    }
    return b, atom_nids, ctrl_nids


# ---------------------------------------------------------------------------
# 2. Exact v9 `ZF(j) + DC + Reinhardt` DAG Builder
# ---------------------------------------------------------------------------

def get_trial_g_order(combine_p: bool, trial: int, rng_seed: int = 777) -> List[str]:
    base_g = (["pmem", "pimpall"] if combine_p else ["pmem", "pimp", "pall"]) + [
        "a34j", "jfun", "vmq", "vmj", "a34q", "ext", "found", "jtot", "jnontriv"
    ]
    rng = random.Random(rng_seed)
    og = list(base_g)
    for tr in range(trial + 1):
        og = list(base_g)
        if tr > 0:
            rng.shuffle(og)
    return og


def build_reinhardt_dc_dag(
    dc_mode: str = "chain",         # "chain" (64-node DC_chain), "trans", "none"
    g_order: Optional[Sequence[str]] = None,
    use_a34j_1: bool = False,       # False = full 2-sided A34J; True = 1st-arg A34J (quotient J̄)
    combine_p: bool = True,         # True = P-ImpAll combined; False = P-Imp & P-All separate
    use_zf171_refill: bool = True,
    seed: int = 31,
    perturb_mode: Optional[str] = None,  # None | "inject_elem_dc" | "inject_ax_main"
) -> Tuple[DAGTree, List[str]]:
    """Build the compact, homeGuard-verified Contextual-DAG for `ZF(j) + DC + Reinhardt`.

    If `perturb_mode` is set (for Killer Positive-Halt Smoke Tests in C99):
      - `"inject_elem_dc"`: replaces `ax_elem_dc` body with emitting `cI(2, 1) = 48` on `w`
        and `cF = 2` (⊥) into `t` (testing literal `tag=1` -> `SHIFT` -> `MP(1)` -> `SHIFT` HALT in C99!).
      - `"inject_ax_main"`: replaces `ax_main` body with emitting `cI(2, 1) = 48` on `w`
        and `cF = 2` (⊥) into `t` (testing literal `tag>=3` -> `SHIFT` -> `MP(1)` -> `SHIFT` HALT in C99!).
    """
    b, atom_nids, ctrl = init_base_builder(use_zf171_refill=use_zf171_refill)

    opQ = b.node(atom_nids["opI"], atom_nids["inc1"])
    wrap_loop = b.while_dec(4, b.seq([atom_nids["pd"], atom_nids["inc2"], opQ]))
    copy_a_to_d = b.seq([
        b.node(b.dec(3), b.node(b.inc(4), b.leaf(DAGPrim("incContinue", 6, 2)))),
        b.while_dec(6, b.inc(3)),  # hash-consed with dagNd_47!
    ])
    atom_nids["wrap_ge2"] = b.seq([copy_a_to_d, wrap_loop])
    atom_nids["move_d_to_a"] = b.while_dec(4, b.inc(3))
    atom_nids["clr_a"] = b.clr(3)
    atom_nids["clr_d"] = b.clr(4)
    atom_nids["clr_h"] = b.clr(5)
    atom_nids["inc_a"] = b.inc(3)
    atom_nids["inc_d"] = b.inc(4)
    atom_nids["inc_h"] = b.inc(5)

    def g_pmem(e): e.emit_M("d", "h"); e.push_const(0); e.op_P()
    def g_pimp(e):
        e.push_d(); e.push_const(0); e.op_P(); e.push_h(); e.push_const(0); e.op_P()
        e.push_d(); e.push_h(); e.op_I(); e.push_const(0); e.op_P(); e.op_I(); e.op_I()
    def g_pall(e):
        e.push_d(); e.push_const(0); e.op_P()
        e.push_d(); e.push_h(); e.op_Q(); e.push_const(0); e.op_P(); e.op_I()
    def g_pimpall(e):
        e.push_d(); e.push_const(0); e.op_P()
        e.push_d(); e.push_h(); e.op_Q(); e.push_const(0); e.op_P()
        e.push_h(); e.push_const(0); e.op_P()
        e.push_d(); e.push_h(); e.op_I(); e.push_const(0); e.op_P()
        e.op_I(); e.neg(); e.op_I(); e.neg(); e.op_I()
    def g_a34j(e):
        if use_a34j_1:
            e.emit_J("d", "a"); e.emit_J("h", "a"); e.op_I(); e.neg(); e.emit_E("d", "h"); e.op_I()
        else:
            e.emit_J("d", "a"); e.emit_J("h", "a"); e.op_I()
            e.emit_J("a", "d"); e.emit_J("a", "h"); e.op_I(); e.neg()
            e.op_I(); e.emit_E("d", "h"); e.op_I()
    def g_jfun(e): e.emit_J("a", "d"); e.emit_J("a", "h"); e.emit_E("d", "h"); e.neg(); e.op_I(); e.op_I()
    def g_vmq(e): e.emit_M("d", "h"); e.emit_M("d", "h"); e.push_a(); e.op_Q(); e.op_I()
    def g_vmj(e): e.emit_J("d", "h"); e.emit_J("d", "h"); e.push_a(); e.op_Q(); e.op_I()
    def g_a34q(e):
        e.emit_M("a", "h"); e.emit_M("a", "d"); e.op_I(); e.push_a(); e.op_Q()
        e.emit_M("h", "a"); e.emit_M("d", "a"); e.op_I(); e.push_a(); e.op_Q(); e.neg()
        e.op_I(); e.emit_E("d", "h"); e.op_I()
    def g_ext(e):
        e.emit_SubQ("a", "d", "h"); e.emit_SubQ("a", "h", "d")
        e.emit_E("d", "h"); e.neg(); e.op_I(); e.op_I()
    def g_found(e):
        e.emit_M("h", "a"); e.neg(); e.emit_M("d", "a"); e.op_I(); e.push_a(); e.op_Q()
        e.emit_M("d", "h"); e.op_I(); e.push_h(); e.op_Q()
        e.emit_M("d", "h"); e.push_h(); e.op_Q(); e.op_I()
    def g_jtot(e): e.emit_J("d", "a"); e.neg(); e.push_a(); e.op_Q(); e.neg()
    def g_jnontriv(e):
        e.emit_J("a", "d"); e.emit_E("a", "d"); e.neg(); e.op_I()
        e.push_d(); e.op_Q(); e.push_a(); e.op_Q(); e.neg()

    g_map = {
        "pmem": g_pmem, "pimp": g_pimp, "pall": g_pall, "pimpall": g_pimpall,
        "a34j": g_a34j, "jfun": g_jfun, "vmq": g_vmq, "vmj": g_vmj,
        "a34q": g_a34q, "ext": g_ext, "found": g_found, "jtot": g_jtot, "jnontriv": g_jnontriv,
    }
    if g_order is None:
        g_order = get_trial_g_order(combine_p, seed)
    g_order_list = list(g_order)

    # Stream 1: `ax_main` (tag >= 3)
    if perturb_mode == "inject_ax_main":
        # Smoke-test perturbation: emit cI(2, 1) [= 48] into h and cF [= 2] into t (d=0),
        # so [AX_MAIN, MP(1), SHIFT] (pl=462!) executes literal tag>=3 -> MP -> HALT in C99!
        atom_nids["move_t_to_h"] = b.while_dec(1, b.inc(5))
        e = StackEmit()
        e.raw("clr_a", "clr_d", "clr_h")
        e.push_const(2); e.push_const(1); e.op_I()   # t = cI(2, 1) = 48
        e.raw("move_t_to_h")                         # h = 48, t = 0
        e.raw("inc1", "inc1")                        # t = 2 (⊥)!
        toks_main = e.toks
        append_gate = False
    else:
        e = StackEmit()
        e.raw("ph", "pd", "opI", "inc1", "unpH", "pa", "pd", "opI", "a7Head", "pd", "pa", "opI", "ph", "pa", "opI", "opI", "opI")
        e.emit_E("d", "h"); e.push_h(); e.op_Q(); e.neg()
        e.push_h(); e.push_a(); e.op_Q(); e.push_d(); e.op_Q()
        e.push_h(); e.push_d(); e.op_Q(); e.push_a(); e.op_Q(); e.op_I()
        e.push_a(); e.push_h(); e.op_Q(); e.neg(); e.push_d(); e.op_I(); e.push_h(); e.op_Q()
        e.push_d(); e.push_h(); e.op_Q(); e.neg(); e.push_a(); e.op_I(); e.op_I()
        for gk in g_order_list:
            g_map[gk](e)
        e.emit_HB(); e.push_a(); e.emit_SubQ("a", "d", "h"); e.emit_HB()
        e.op_I(); e.push_d(); e.op_Q(); e.neg(); e.op_I(); e.push_d(); e.op_Q()
        e.emit_M("a", "h"); e.op_I(); e.push_h(); e.op_Q()
        e.neg(); e.op_I(); e.push_a(); e.op_Q()
        for _ in range(len(g_order_list)): e.op_I()
        e.neg(); e.raw("aToT")
        toks_main = e.toks
        append_gate = True

    # Stream 2: `ax_elem_dc` (tag == 1)
    if perturb_mode == "inject_elem_dc":
        # Smoke-test perturbation: emit cI(2, 1) [= 48] into h and cF [= 2] into t (d=0),
        # so [AX_ELEM_DC, MP(1), SHIFT] (pl=405!) executes literal tag=1 -> MP -> HALT in C99!
        atom_nids["move_t_to_h"] = b.while_dec(1, b.inc(5))
        e2 = StackEmit()
        e2.raw("clr_a", "clr_d", "clr_h")
        e2.push_const(2); e2.push_const(1); e2.op_I()  # t = cI(2, 1) = 48
        e2.raw("move_t_to_h")                          # h = 48, t = 0
        e2.raw("inc1", "inc1")                         # t = 2 (⊥)!
        toks_edc = e2.toks
    else:
        e2 = StackEmit()
        e2.raw("move_d_to_a", "clr_h", "inc_h")
        e2.push_a(); e2.push_const(0); e2.op_P()
        e2.push_a(); e2.raw("wrap_ge2")
        e2.emit_J("d", "a")
        e2.push_h(); e2.push_a(); e2.raw("inc1"); e2.op_J()
        e2.push_a(); e2.raw("wrap_ge2"); e2.neg()
        e2.emit_E("a", "d"); e2.neg()
        e2.push_h(); e2.push_a(); e2.raw("inc1"); e2.op_E()
        e2.op_I(); e2.op_I(); e2.push_h(); e2.op_Q(); e2.push_d(); e2.op_Q()
        e2.op_I(); e2.op_I(); e2.op_I(); e2.op_I()

        if dc_mode == "trans":
            e2.raw("clr_a", "inc_a", "inc_d", "inc_d", "inc_h", "inc_h")
            e2.emit_M(0, "d"); e2.emit_M("a", "d"); e2.op_I(); e2.push_d(); e2.op_Q()
            e2.emit_M("d", "h"); e2.emit_E("d", "h")
            e2.emit_M("a", "d"); e2.neg()
            e2.emit_M("h", "d"); e2.emit_M("a", "h")
            e2.op_I(); e2.op_I(); e2.op_I(); e2.op_I()
            e2.push_h(); e2.op_Q(); e2.push_d(); e2.op_Q()
            e2.emit_M("h", "d"); e2.emit_M("a", "h"); e2.op_I(); e2.push_h(); e2.op_Q()
            e2.emit_M("a", "d"); e2.op_I(); e2.push_d(); e2.op_Q()
            e2.emit_M("a", "d"); e2.push_d(); e2.op_Q()
            e2.op_I(); e2.op_I(); e2.op_I(); e2.push_a(); e2.op_Q()
            e2.emit_SubQ("a", "h", "d"); e2.neg()
            e2.emit_M("d", "h"); e2.neg()
            e2.emit_M(0, "d")
            e2.op_I(); e2.op_I()
            e2.push_h(); e2.op_Q(); e2.push_d(); e2.op_Q()
            e2.raw("clr_a")
            e2.emit_M("h", "d"); e2.emit_M("a", "h"); e2.op_I(); e2.push_h(); e2.op_Q()
            e2.emit_M("a", "d"); e2.op_I(); e2.push_d(); e2.op_Q()
            e2.emit_M("a", "d"); e2.push_d(); e2.op_Q()
            e2.op_I(); e2.op_I(); e2.op_I(); e2.raw("clr_d", "clr_h")
        elif dc_mode == "chain":
            e2.raw("clr_a", "inc_d", "inc_d", "inc_h", "inc_h")
            e2.emit_M(0, "d"); e2.emit_M(1, "d"); e2.op_I(); e2.push_d(); e2.op_Q()
            e2.emit_SubQ("a", "h", "d"); e2.neg()
            e2.emit_SubQ("a", "d", "h"); e2.neg()
            e2.emit_M(1, "h"); e2.neg(); e2.emit_M(1, "d")
            e2.op_I(); e2.op_I(); e2.op_I(); e2.push_h(); e2.op_Q(); e2.push_d(); e2.op_Q()
            e2.emit_SubQ("a", "h", "d"); e2.neg()
            e2.emit_M(1, "h"); e2.op_I(); e2.push_h(); e2.op_Q()
            e2.emit_M(1, "d"); e2.op_I(); e2.push_d(); e2.op_Q()
            e2.emit_M(1, "d"); e2.push_d(); e2.op_Q()
            e2.op_I(); e2.op_I(); e2.op_I(); e2.push_const(1); e2.op_Q()
            e2.raw("inc_a")
            e2.emit_SubQ("a", "d", "h"); e2.emit_SubQ("a", "h", "d")
            e2.op_I(); e2.neg()
            e2.emit_M(0, "h"); e2.op_I(); e2.push_h(); e2.op_Q()
            e2.emit_M(0, "d"); e2.op_I(); e2.push_d(); e2.op_Q()
            e2.emit_M(0, "d"); e2.push_d(); e2.op_Q()
            e2.op_I(); e2.op_I(); e2.raw("clr_a", "clr_d", "clr_h")
        else:
            e2.raw("clr_a", "clr_h")
        toks_edc = e2.toks

    def fuse(toks):
        seq = []; i = 0
        while i < len(toks):
            if toks[i] == "inc1":
                r = 0
                while i + r < len(toks) and toks[i + r] == "inc1": r += 1
                j = i + r
                while r >= 4: seq.append(atom_nids["inc4"]); r -= 4
                while r >= 2: seq.append(atom_nids["inc2"]); r -= 2
                while r >= 1: seq.append(atom_nids["inc1"]); r -= 1
                i = j
            else:
                seq.append(atom_nids[toks[i]]); i += 1
        return seq

    no_right_inc = {atom_nids["inc_a"], atom_nids["inc_d"], atom_nids["inc_h"]}
    l0_cache = {}
    def get_l0(nid):
        if nid in l0_cache: return l0_cache[nid]
        nd = b.nodes[nid]
        if nd.is_leaf: res = frozenset()
        else: res = frozenset([0] + [k + 1 for k in get_l0(nd.left)])
        l0_cache[nid] = res
        return res

    rng = random.Random(seed)
    seqs = [fuse(toks_main), fuse(toks_edc)]
    while True:
        counts = Counter()
        for seq in seqs:
            last_pos = {}
            for j in range(len(seq) - 1):
                pair = (seq[j], seq[j + 1])
                if pair[1] in no_right_inc: continue
                if 5 in get_l0(pair[0]): continue
                if last_pos.get(pair, -2) == j - 1: continue
                counts[pair] += 1; last_pos[pair] = j
        best_pair = None; best_score = (0, 0)
        for pair, cnt in counts.items():
            already = 1 if pair in b._node_map else 0
            if cnt < 2 and not already: continue
            mx = max(get_l0(pair[0]), default=-1)
            noise = rng.random() * 0.9 if seed else 0.0
            sc = (cnt + 1000 * already + noise, -mx)
            if sc > best_score: best_score = sc; best_pair = pair
        if best_pair is None: break
        merged = b.node(best_pair[0], best_pair[1])
        new_seqs = []
        for seq in seqs:
            nxt = []; j = 0
            while j < len(seq):
                if j + 1 < len(seq) and (seq[j], seq[j + 1]) == best_pair:
                    nxt.append(merged); j += 2
                else:
                    nxt.append(seq[j]); j += 1
            new_seqs.append(nxt)
        seqs = new_seqs

    def safe_sqrt_seq(items):
        arr = list(items)
        changed = True
        while changed:
            changed = False
            for i in range(len(arr) - 1):
                if 5 in get_l0(arr[i]):
                    if i > 0 and 4 not in get_l0(arr[i - 1]) and 5 not in get_l0(arr[i - 1]) and arr[i] not in no_right_inc:
                        arr[i - 1:i + 1] = [b.node(arr[i - 1], arr[i])]
                        changed = True; break
                    else:
                        nd = b.nodes[arr[i]]
                        arr[i:i + 1] = [nd.left, nd.right]
                        changed = True; break
        if len(arr) <= 12: return b.seq(arr)
        target = max(6, int(math.isqrt(len(arr))))
        chunks = []; cur_ch = [arr[0]]
        for x in arr[1:]:
            sL_x = get_l0(x)
            if len(cur_ch) >= target and all(r <= 3 for r in sL_x) and cur_ch[-1] not in no_right_inc:
                chunks.append(b.seq(cur_ch)); cur_ch = [x]
            else:
                cur_ch.append(x)
        chunks.append(b.seq(cur_ch))
        res_chunks = []
        for ci, ch in enumerate(chunks):
            if ci < len(chunks) - 1 and 5 in get_l0(ch):
                nd = b.nodes[ch]
                res_chunks.extend([nd.left, nd.right])
            else:
                res_chunks.append(ch)
        return b.seq(res_chunks)

    s_main = seqs[0] + ([atom_nids["gate"]] if append_gate else [b.break_to(1)])
    ax_main_blk = safe_sqrt_seq(s_main)
    ax_edc_blk = safe_sqrt_seq(seqs[1])

    # Zero-extra-helper 4-command dispatch using `breakTo(1)` (already in ZF171!):
    n165 = b.node(ctrl["dec_a"], ax_main_blk)
    n169 = b.node(n165, ctrl["mp_blk"])
    n169_brk = b.node(n169, b.break_to(1))
    n_inner = b.node(ctrl["dec_a"], n169_brk)
    n_mid = b.node(n_inner, ax_edc_blk)
    n171 = b.node(n_mid, ctrl["cont3"])
    n172 = b.node(ctrl["dec_a"], n171)
    n174 = b.node(n172, ctrl["shift_prep"])
    n175 = b.node(ctrl["refill_dec"], n174)
    n176 = b.node(n175, ctrl["inc_cont_s1_2"])
    root = b.node(ctrl["shift_blk"], n176)

    dag = b.build(root).compact()
    ok, viols = dag.check_home_guard_invariant()
    if not (ok):
        raise RuntimeError(f"homeGuard violation: {viols[:5]}")
    return dag, g_order_list


# ---------------------------------------------------------------------------
# 3. 3-State Rado BB(3) Blank-Tape Self-Booter (State 0 = BB(3) State A!)
# ---------------------------------------------------------------------------

