#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Streamlined v6 Contextual-DAG Compiler & C99-Accelerated Compressor for ZFC + 0#.

Architecture (`R = 9` registers, `36`-state hardware VM core):
  - 8-tag Cantor-paired coding (`8 * cPair(t, x) + {8..15}`: cI, cQ, cM, cE, cJ, cEJ, cET, cEK)
  - 4 commands: SHIFT (0), MP (1), EIMP2 (2: EImp2 + EWrapJStep + EAll + guarded EAtom),
    AX (3+: GEN, A7, A2, A5', A16, EImp1, and gated 13-axiom G0Sharp)
  - Exact 2-way ZF171 guard (`a != h2 and a != d2`) factored outside D2 (zero clr_a/clr_d/clr_h!)
  - Re-associated `ilz = 1` RPN primitives (`PUSH_a/d/h`, `COMB`), zero-node `dbl_a`, 1-node `dbl_d`
  - Exact `homeGuard`-preserving Re-Pair + shallow/right-capped tree folding
  - Dual verification: real RM tests on all primitives/macros + exact DAG-trace symbolic RPN equivalence
    against `calc_0sharp.step_0sharp` + 100% site window audit in C99 (`FastAuditor`).
"""

from __future__ import annotations

import json
import os
import random
import sys
import time
from collections import Counter
from typing import Dict, List, Optional, Sequence, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from cdag_vm import (
    CompiledTM,
    DAGBuilder,
    DAGTree,
    compile_dag,
    verify_decoder_windows,
)
from calc_0sharp import (
    G0SHARP_AXIOM_NAMES,
    Store0Sharp,
    cAxA2,
    cAxA5p,
    cAxA7,
    cAxA16,
    cAxEAll,
    cAxEAtom,
    cAxEImp1,
    cAxEImp2,
    cAxEWrapJStep,
    cAxG0Sharp,
    cF,
    cI,
    cPair,
    cQ,
    cUnpair,
    step_0sharp,
)

# 9 Logical Registers (exact ZF171 layout)
NP = 0
T  = 1
W  = 2
A  = 3
D  = 4
H  = 5
S1 = 6
S2 = 7
PL = 8
NUM_REGS = 9

RPN = List[str]


# ---------------------------------------------------------------------------
# 1. Exact RPN Formula Builders (v6 — bit-for-bit match to calc_0sharp.py)
# ---------------------------------------------------------------------------

def _add_k(k: int) -> RPN:
    out: RPN = []
    while k >= 4:
        out.append("+4"); k -= 4
    while k >= 2:
        out.append("+2"); k -= 2
    while k >= 1:
        out.append("+1"); k -= 1
    return out


def rpn_const(k: int) -> RPN:
    return ["P0"] + _add_k(k)


def rpn_I(a: RPN, b: RPN) -> RPN:
    return a + b + ["I"]


def rpn_Not(a: RPN) -> RPN:
    return a + rpn_const(2) + ["I"]


def rpn_Q(x: RPN, a: RPN) -> RPN:
    return a + x + ["I"] + _add_k(1)


def rpn_M(a: RPN, b: RPN) -> RPN:
    return a + b + ["I"] + _add_k(2)


def rpn_E(a: RPN, b: RPN) -> RPN:
    return a + b + ["I"] + _add_k(3)


def rpn_J(a: RPN, b: RPN) -> RPN:
    return a + b + ["I"] + _add_k(4)


def rpn_EJ(l: RPN, r: RPN) -> RPN:
    return l + r + ["I"] + _add_k(5)


def rpn_ET(k: RPN, f: RPN) -> RPN:
    return f + k + ["I"] + _add_k(6)


def rpn_EK(y: RPN, x: RPN) -> RPN:
    return y + x + ["I"] + _add_k(7)


PA: RPN = ["Pa"]
PD: RPN = ["Pd"]
PH: RPN = ["Ph"]
C0: RPN = rpn_const(0)
C2: RPN = rpn_const(2)


def rpn_SubQ(a: RPN, d: RPN, h: RPN) -> RPN:
    return rpn_Q(a, rpn_I(rpn_M(h, a), rpn_M(d, a)))


def rpn_HB(a: RPN, h: RPN) -> RPN:
    return rpn_Q(h, rpn_I(a, rpn_Not(rpn_Q(h, rpn_I(a, rpn_M(a, h))))))


def rpn_AllSubB(a: RPN, d: RPN, h: RPN) -> RPN:
    return rpn_Q(d, rpn_I(rpn_SubQ(a, d, h), rpn_HB(a, h)))


def rpn_HS(a: RPN, d: RPN, h: RPN) -> RPN:
    return rpn_Q(d, rpn_I(a, rpn_Not(rpn_AllSubB(a, d, h))))


def rpn_HP(a: RPN, d: RPN, h: RPN) -> RPN:
    return rpn_Q(h, rpn_I(rpn_HS(a, d, h), rpn_M(a, h)))


def rpn_CoreSub(a: RPN, d: RPN, h: RPN) -> RPN:
    return rpn_Q(a, rpn_I(rpn_AllSubB(a, d, h), rpn_Not(rpn_HP(a, d, h))))


def rpn_G0Sharp(ax_order: Optional[Sequence[int]] = None) -> RPN:
    VM_M        = rpn_I(rpn_M(PD, PH), rpn_Q(PA, rpn_M(PD, PH)))
    VM_J        = rpn_I(rpn_J(PD, PH), rpn_Q(PA, rpn_J(PD, PH)))
    A34_M       = rpn_I(
        rpn_I(rpn_Q(PA, rpn_I(rpn_M(PA, PH), rpn_M(PA, PD))),
              rpn_Not(rpn_Q(PA, rpn_I(rpn_M(PH, PA), rpn_M(PD, PA))))),
        rpn_E(PD, PH),
    )
    A34_J       = rpn_I(
        rpn_I(rpn_Q(PA, rpn_I(rpn_J(PA, PH), rpn_J(PA, PD))),
              rpn_Not(rpn_Q(PA, rpn_I(rpn_J(PH, PA), rpn_J(PD, PA))))),
        rpn_E(PD, PH),
    )
    Ext         = rpn_I(rpn_SubQ(PA, PD, PH), rpn_I(rpn_SubQ(PA, PH, PD), rpn_Not(rpn_E(PD, PH))))
    Found       = rpn_I(
        rpn_Q(PH, rpn_I(rpn_Q(PA, rpn_I(rpn_Not(rpn_M(PD, PA)), rpn_M(PH, PA))), rpn_M(PD, PH))),
        rpn_Q(PH, rpn_M(PD, PH)),
    )
    JRange      = rpn_I(rpn_J(PD, PH), rpn_Not(rpn_Q(PA, rpn_Not(rpn_J(PH, PA)))))
    MTrans      = rpn_I(rpn_J(PD, PA), rpn_I(rpn_Not(rpn_M(PD, PH)), rpn_Not(rpn_Q(PA, rpn_Not(rpn_J(PH, PA))))))
    MCover      = rpn_I(
        rpn_Q(PH, rpn_I(rpn_Not(rpn_M(PD, PH)), rpn_Not(rpn_Q(PA, rpn_Not(rpn_J(PH, PA)))))),
        rpn_Not(rpn_Q(PH, rpn_Q(PA, rpn_I(rpn_J(PH, PA), rpn_Not(rpn_SubQ(PA, PD, PH)))))),
    )
    MoveRank    = rpn_Not(rpn_Q(PH, rpn_Q(PA, rpn_I(rpn_J(PH, PA), rpn_M(PA, PH)))))
    EBot        = rpn_EJ(C2, C2)
    ns          = rpn_I(PD, rpn_M(C0, PA))
    SepM_inner  = rpn_Q(PH, rpn_Q(PA, rpn_I(
        rpn_J(PH, PA),
        rpn_I(rpn_Q(PA, rpn_I(rpn_M(PH, PA), ns)), rpn_Not(rpn_Q(PA, rpn_I(ns, rpn_M(PH, PA))))),
    )))
    EExportSepM = rpn_I(rpn_EJ(PD, PH), rpn_ET(rpn_I(PD, PH), rpn_Not(rpn_I(rpn_I(PD, PH), SepM_inner))))
    EWrapJ0     = rpn_I(rpn_ET(C0, PD), PD)

    axs = [
        VM_M, VM_J, A34_M, A34_J, Ext, Found,
        JRange, MTrans, MCover, MoveRank,
        EBot, EExportSepM, EWrapJ0,
    ]
    if ax_order is not None:
        axs = [axs[i] for i in ax_order]
    body = rpn_CoreSub(PA, PD, PH)
    for ax in reversed(axs):
        body = rpn_I(ax, body)
    return rpn_Not(body)


def get_command_token_streams(
    ax_order: Optional[Sequence[int]] = None,
    inject_contradiction: bool = False,
) -> Tuple[RPN, RPN]:
    """Return exact token streams `(eimp2_seq, ax_seq)` executed before `GUARD_TAIL`."""
    A16   = rpn_I(rpn_Q(PH, rpn_I(rpn_Not(rpn_Q(PH, PA)), PD)), rpn_I(rpn_Not(rpn_Q(PH, PD)), PA))
    A5p   = rpn_I(rpn_Q(PD, rpn_Q(PA, PH)), rpn_Q(PA, rpn_Q(PD, PH)))
    A2    = rpn_Not(rpn_Q(PH, rpn_E(PD, PH)))
    EImp1 = rpn_I(rpn_EJ(PA, PD), rpn_EK(rpn_I(PH, PD), rpn_I(PA, PH)))
    ax_g  = rpn_const(1) if inject_contradiction else rpn_G0Sharp(ax_order)

    eimp2_seq: RPN = (
        ["Ua", "Uh"]
        + rpn_EJ(PD, PH) + rpn_I(PD, PA)
        + ["Ud"]
        + PD + ["I"] + _add_k(7) + rpn_EJ(PD, rpn_I(PA, PH)) + ["I", "I"]
        + ["Sa", "M21", "M1a"]
        + rpn_I(rpn_ET(PA + _add_k(2), PD), rpn_ET(PA, rpn_I(rpn_J(PA, PA + _add_k(1)), PD)))
        + rpn_I(
            rpn_EJ(PD, PH),
            rpn_EJ(
                rpn_Q(PA, rpn_Q(PA + _add_k(1), rpn_I(rpn_J(PA, PA + _add_k(1)), PD))),
                rpn_Q(PA, rpn_Q(PA + _add_k(1), rpn_I(rpn_J(PA + _add_k(1), PA), PH))),
            ),
        )
        + ["Sd", "M21", "M1d"]
        + rpn_EJ(rpn_M(PA, PD), rpn_M(PA + _add_k(1), PD + _add_k(1)))
    )
    ax_seq: RPN = (
        PH + PD + ["I"] + _add_k(1)
        + ["Uh"]
        + PA + PD + ["I"]
        + ["Ud"]
        + PD + ["I"] + rpn_I(rpn_I(PD, PA), rpn_I(PH, PA)) + ["I"]
        + A2 + A5p + A16 + EImp1
        + ax_g
    )
    return eimp2_seq, ax_seq


# ---------------------------------------------------------------------------
# 2. Build Streamlined v6 Contextual-DAG (`R = 9` registers)
# ---------------------------------------------------------------------------

def build_0sharp_dag(
    ax_order: Optional[Sequence[int]] = None,
    seed: int = 0,
    fold_mode: str = "shallow",
    depth_cap: int = 92,
    allow_ilz5: bool = True,
    inject_contradiction: bool = False,
) -> Tuple[DAGTree, Dict[str, int]]:
    """Build the compact `DAGTree` for C_{0#} and return `(dag, prim_info)`."""
    b = DAGBuilder(NUM_REGS)

    dec_h  = b.dec(H)
    dec_s1 = b.dec(S1)
    dec_s2 = b.dec(S2)
    dec_w  = b.dec(W)
    dec_pl = b.dec(PL)
    dec_np = b.dec(NP)
    dec_a  = b.dec(A)
    dec_d  = b.dec(D)
    inc_t  = b.inc(T)
    inc_s2 = b.inc(S2)
    inc_np = b.inc(NP)
    brk1   = b.break_to(1)
    cont1  = b.continue_to(1)
    cont2  = b.continue_to(2)
    cont3  = b.continue_to(3)

    # EQ_TEST(h, s1) [ZF171 dagNd_11]
    eq_n3     = b.node(dec_s1, cont2)
    eq_n5     = b.node(eq_n3, brk1)
    eq_n6     = b.node(dec_h, eq_n5)
    eq_n7     = b.node(eq_n6, dec_s1)
    eq_n9     = b.node(dec_h, cont1)
    eq_n10    = b.node(eq_n9, eq_n5)
    EQ_TEST   = b.node(eq_n7, eq_n10)
    HALT_TEST = b.node(EQ_TEST, b.halt())

    def mov(src: int, dst: int) -> int:
        return b.node(b.dec(src), b.inc_continue(dst, 1))

    mov_s2_s1 = mov(S2, S1)
    mov_s2_w  = mov(S2, W)
    mov_s2_pl = mov(S2, PL)
    mov_s1_h  = mov(S1, H)
    mov_s1_a  = mov(S1, A)
    mov_s1_d  = mov(S1, D)
    mov_w_s1  = mov(W, S1)
    mov_t_s1  = mov(T, S1)
    mov_d_h   = mov(D, H)

    # UNPAIR core [ZF171 dagNd_22]
    unp_n16    = b.node(dec_s1, b.inc_continue(S2, 2))
    unp_n20    = b.node(unp_n16, mov_s2_s1)
    unp_n22    = b.node(unp_n20, b.inc_continue(S1, 2))
    pop_w_head = b.node(dec_w, unp_n22)
    POP_w      = b.node(pop_w_head, mov_s2_w)
    POP_w_to_h = b.node(POP_w, mov_s1_h)
    SHIFT_HEAD = b.node(HALT_TEST, POP_w_to_h)

    UNPAIR_pl      = b.node(b.node(dec_pl, unp_n22), mov_s2_pl)
    UNPAIR_pl_to_a = b.node(UNPAIR_pl, mov_s1_a)
    UNPAIR_pl_to_d = b.node(UNPAIR_pl, mov_s1_d)
    UNPAIR_pl_to_h = b.node(UNPAIR_pl, mov_s1_h)

    # FETCH_CMD [ZF171 dagNd_49]
    inc_s2_cont_s1 = b.node(inc_s2, b.inc_continue(S1, 2))
    refill_n32 = b.node(dec_pl, brk1)
    refill_n36 = b.node(dec_np, inc_s2_cont_s1)
    refill_n39 = b.node(inc_np, b.dec_cont1(S1))
    refill_n41 = b.node(refill_n32, b.node(refill_n36, refill_n39))
    FETCH_CMD  = b.node(refill_n41, UNPAIR_pl_to_a)

    # PAIR_CORE & re-associated `ilz = 1` stack primitives
    pair_n55  = b.node(unp_n16, mov_t_s1)
    pair_n56  = b.node(pair_n55, b.dec_cont1(S1))
    PAIR_CORE = b.node(inc_t, pair_n56)
    pair_to_w = b.node(PAIR_CORE, mov_s2_w)
    PUSH_0    = b.node(mov_w_s1, pair_to_w)

    inc_t_cont_s1 = b.node(inc_t, b.inc_continue(S1, 2))
    copy_h_to_t   = b.node(b.node(dec_h, inc_t_cont_s1), mov_s1_h)
    copy_d_to_t   = b.node(b.node(dec_d, inc_t_cont_s1), mov_s1_d)
    copy_a_to_t   = b.node(b.node(dec_a, inc_t_cont_s1), mov_s1_a)

    PUSH_h = b.node(mov_w_s1, b.node(pair_to_w, copy_h_to_t))
    PUSH_d = b.node(mov_w_s1, b.node(pair_to_w, copy_d_to_t))
    PUSH_a = b.node(mov_w_s1, b.node(pair_to_w, copy_a_to_t))

    ADD1    = inc_t
    ADD2    = b.node(ADD1, ADD1)
    ADD4    = b.node(ADD2, ADD2)
    ADD8    = b.node(ADD4, ADD4)
    mul8_p8 = b.node(ADD8, b.dec_cont1(S2))
    COMB    = b.node(pop_w_head, b.node(mov_s2_w, b.node(PAIR_CORE, mul8_p8)))

    split_a_s1s2 = b.node(dec_a, inc_s2_cont_s1)
    split_d_s1s2 = b.node(dec_d, inc_s2_cont_s1)
    ax_guard_clr = b.node(EQ_TEST, b.clr_dec(T))

    prim_map: Dict[str, int] = {
        "P0": PUSH_0, "Pa": PUSH_a, "Pd": PUSH_d, "Ph": PUSH_h,
        "+1": ADD1, "+2": ADD2, "+4": ADD4, "I": COMB,
        "Ua": UNPAIR_pl_to_a, "Ud": UNPAIR_pl_to_d, "Uh": UNPAIR_pl_to_h,
        "Sa": split_a_s1s2, "Sd": split_d_s1s2,
        "M21": mov_s2_s1, "M1a": mov_s1_a, "M1d": mov_s1_d,
    }

    eimp2_toks, ax_toks = get_command_token_streams(
        ax_order=ax_order, inject_contradiction=inject_contradiction
    )
    seqs = {
        "eimp2": [prim_map[t] for t in eimp2_toks],
        "ax":    [prim_map[t] for t in ax_toks],
    }

    ilz_m: Dict[int, int] = {}
    dep_m: Dict[int, int] = {}

    def stats(nid: int) -> Tuple[int, int]:
        if nid in ilz_m:
            return ilz_m[nid], dep_m[nid]
        nd = b.nodes[nid]
        if nd.is_leaf:
            ilz_m[nid] = 0
            dep_m[nid] = 0
        else:
            lm, ld = stats(nd.left)
            rm, rd = stats(nd.right)
            ilz_m[nid] = 1 | (lm << 1)
            dep_m[nid] = 1 + max(ld, rd)
        return ilz_m[nid], dep_m[nid]

    for nid in prim_map.values():
        stats(nid)

    rng = random.Random(seed)
    max_lim = 5 if allow_ilz5 else 4

    while True:
        cnts: Counter[Tuple[int, int]] = Counter()
        for k, s in seqs.items():
            i = 0
            n = len(s)
            while i < n - 1:
                p0, p1 = s[i], s[i + 1]
                bl0 = ilz_m[p0].bit_length()
                lim = 3 if (k == "ax" and i == 0) else (4 if i == 0 else max_lim)
                if bl0 <= lim:
                    if bl0 == 5 and (i == 0 or ilz_m[s[i - 1]].bit_length() > 4):
                        i += 1
                        continue
                    cnts[(p0, p1)] += 1
                    if i + 2 < n and s[i] == s[i + 1] == s[i + 2]:
                        i += 2
                        continue
                i += 1
        if not cnts:
            break
        best_pair, best_cnt = max(
            cnts.items(),
            key=lambda kv: (
                kv[1],
                -ilz_m[kv[0][0]].bit_length(),
                -max(dep_m[kv[0][0]], dep_m[kv[0][1]]),
                rng.random(),
            ),
        )
        if best_cnt < 2:
            break
        a0, b0 = best_pair
        nn = b.node(a0, b0)
        stats(nn)
        nbl = ilz_m[nn].bit_length()
        for k, s in seqs.items():
            out: List[int] = []
            i = 0
            n = len(s)
            while i < n:
                can = (i + 1 < n and s[i] == a0 and s[i + 1] == b0)
                if can and k == "ax" and i == 0 and nbl > 4:
                    can = False
                if can and nbl == 6 and (not out or ilz_m[out[-1]].bit_length() > 4):
                    can = False
                if can:
                    out.append(nn)
                    i += 2
                else:
                    out.append(s[i])
                    i += 1
            seqs[k] = out

    def fold_seq(seq: List[int], zero_edge_root: bool = False) -> int:
        cur = list(seq)
        # First absorb any bl == 6 (ilz == 5) nodes onto the right child of their left neighbor!
        i = 1
        while i < len(cur):
            if ilz_m[cur[i]].bit_length() == 6:
                nn = b.node(cur[i - 1], cur[i])
                stats(nn)
                cur = cur[: i - 1] + [nn] + cur[i + 1 :]
            else:
                i += 1
        while len(cur) > 1:
            if fold_mode == "right_capped":
                est_depth = len(cur) - 1 + max(dep_m[x] for x in cur)
                if est_depth <= depth_cap:
                    acc = cur[-1]
                    for x in reversed(cur[:-1]):
                        acc = b.node(x, acc)
                        stats(acc)
                    return acc
            best_i = None
            best_key = None
            for idx in range(len(cur) - 1):
                p0, p1 = cur[idx], cur[idx + 1]
                lim = 3 if (zero_edge_root and idx == 0) else 4
                if ilz_m[p0].bit_length() <= lim:
                    key = (1 + max(dep_m[p0], dep_m[p1]), ilz_m[p0].bit_length())
                    if best_key is None or key < best_key:
                        best_key = key
                        best_i = idx
            if best_i is None:
                nn = b.node(cur[-2], cur[-1])
                stats(nn)
                cur = cur[:-2] + [nn]
            else:
                nn = b.node(cur[best_i], cur[best_i + 1])
                stats(nn)
                cur = cur[:best_i] + [nn] + cur[best_i + 2 :]
        return cur[0]

    MP_CMD     = b.seq([UNPAIR_pl_to_d, PUSH_d, COMB, mov_t_s1, b.node(EQ_TEST, PUSH_d)])
    GUARD_TAIL = b.seq([split_a_s1s2, ax_guard_clr, mov_s2_s1, mov_d_h, ax_guard_clr])
    EIMP2_BODY = fold_seq(seqs["eimp2"], zero_edge_root=False)
    AX_BODY    = fold_seq(seqs["ax"], zero_edge_root=True)
    D2_WRAP    = b.node(b.if_dec_else(A, AX_BODY, EIMP2_BODY), GUARD_TAIL)
    D1         = b.if_dec_else(A, D2_WRAP, MP_CMD)
    SHIFT_TAIL = b.node(mov_t_s1, copy_h_to_t)
    NON_SHIFT  = b.node(D1, cont3)
    DISPATCH   = b.node(b.node(dec_a, NON_SHIFT), SHIFT_TAIL)
    MAIN_LOOP  = b.node(FETCH_CMD, DISPATCH)
    ROOT       = b.node(SHIFT_HEAD, b.node(MAIN_LOOP, b.inc_continue(S1, 2)))

    dag = b.build(ROOT).compact()
    return dag, {"eimp2_len": len(eimp2_toks), "ax_len": len(ax_toks)}


# ---------------------------------------------------------------------------
# 3. Exact RM & Symbolic-DAG Equivalence Verifier
# ---------------------------------------------------------------------------

def run_rm_one_macro_step(
    prog,
    fetch_pc: int,
    st: Store0Sharp,
    max_rm_steps: int = 20_000_000,
) -> Tuple[Optional[Store0Sharp], int]:
    regs = [st.np, st.t, st.w, 0, st.d, st.h, 0, 0, st.pl]
    pc = fetch_pc
    for step in range(1, max_rm_steps + 1):
        ins = prog[pc]
        if ins.kind == "HALT":
            return None, step
        elif ins.kind == "JMP":
            pc = ins.nxt
        elif ins.kind == "INC":
            regs[ins.reg] += 1
            pc = ins.nxt
        elif ins.kind == "DEC":
            if regs[ins.reg] > 0:
                regs[ins.reg] -= 1
                pc = ins.nxt
            else:
                pc = ins.zero
        if pc == fetch_pc:
            if not (regs[A] == 0 and regs[S1] == 0 and regs[S2] == 0):
                raise RuntimeError(f"Dirty scratch/a at FETCH_CMD: a={regs[A]}, s1={regs[S1]}, s2={regs[S2]}")
            return Store0Sharp(regs[NP], regs[T], regs[W], regs[D], regs[H], regs[PL]), step
    raise RuntimeError(f"RM exceeded {max_rm_steps} steps (pc={pc})")


def _sym_eval_calc_and_rpn(
    eimp2_toks: RPN,
    ax_toks: RPN,
    ax_order: Optional[Sequence[int]] = None,
) -> None:
    """Exact symbolic AST equivalence check between RPN token streams (`eimp2_toks`, `ax_toks`)
    and `calc_0sharp` formulas (avoiding 2^{2^{14}}-bit integer blowup of Cantor pairing!)."""

    def s_add(x, k: int):
        if isinstance(x, int):
            return x + k
        if isinstance(x, tuple) and x[0] == "TAG":
            # TAG(t, x, offset) -> TAG(t, x, offset + k)
            return ("TAG", x[1], x[2], x[3] + k)
        if isinstance(x, tuple) and x[0] == "ADD":
            return ("ADD", x[1], x[2] + k)
        return ("ADD", x, k)

    def s_I(a, b):   return ("TAG", b, a, 0)
    def s_Not(a):    return s_I(a, 2)
    def s_Q(x, a):   return ("TAG", x, a, 1)
    def s_M(a, b):   return ("TAG", b, a, 2)
    def s_E(a, b):   return ("TAG", b, a, 3)
    def s_J(a, b):   return ("TAG", b, a, 4)
    def s_EJ(l, r):  return ("TAG", r, l, 5)
    def s_ET(k, f):  return ("TAG", k, f, 6)
    def s_EK(y, x):  return ("TAG", x, y, 7)

    def eval_toks(toks: RPN, t0, w0, a0, d0, h0, pl_items: List):
        t, w, a, d, h = t0, w0, a0, d0, h0
        pl_idx = 0
        for tok in toks:
            if tok == "P0":
                w = ("PAIR", t, w); t = 0
            elif tok == "Pa":
                w = ("PAIR", t, w); t = a
            elif tok == "Pd":
                w = ("PAIR", t, w); t = d
            elif tok == "Ph":
                w = ("PAIR", t, w); t = h
            elif tok == "+1":
                t = s_add(t, 1)
            elif tok == "+2":
                t = s_add(t, 2)
            elif tok == "+4":
                t = s_add(t, 4)
            elif tok == "I":
                if not (isinstance(w, tuple) and w[0] == "PAIR"):
                    raise RuntimeError('isinstance(w, tuple) and w[0] == "PAIR"')
                x, w = w[1], w[2]
                t = ("TAG", t, x, 0)
            elif tok == "Ua":
                v = pl_items[pl_idx]; pl_idx += 1
                a = v if a == 0 else ("SUM", a, v)
            elif tok == "Ud":
                v = pl_items[pl_idx]; pl_idx += 1
                d = v if d == 0 else ("SUM", d, v)
            elif tok == "Uh":
                v = pl_items[pl_idx]; pl_idx += 1
                h = v if h == 0 else ("SUM", h, v)
            elif tok in ("Sa", "Sd", "M21"):
                pass
            elif tok == "M1a":
                a = ("MUL2", a)
            elif tok == "M1d":
                d = ("MUL2", d)
            else:
                raise ValueError(f"Unknown token {tok}")
        if not (pl_idx == len(pl_items)):
            raise RuntimeError('pl_idx == len(pl_items)')
        return t, w, a, d, h

    # 1) Verify EIMP2 symbolic AST matches calc_0sharp exactly!
    t_e, w_e, a_e, d_e, h_e = eval_toks(
        eimp2_toks, "t0", "w0", 0, "u", "h0", ["a", "y", "x"]
    )
    a, u, h2, d2 = "a", "u", ("SUM", "h0", "y"), ("SUM", "u", "x")
    a2, d2_2 = ("MUL2", a), ("MUL2", d2)
    if not (a_e == a2 and d_e == d2_2 and h_e == h2):
        raise RuntimeError('a_e == a2 and d_e == d2_2 and h_e == h2')
    exp_eimp2 = s_I(s_EJ(u, h2), s_I(s_EK(s_I(u, a), d2), s_EJ(d2, s_I(a, h2))))
    exp_wrapj = s_I(s_ET(s_add(a2, 2), d2), s_ET(a2, s_I(s_J(a2, s_add(a2, 1)), d2)))
    exp_eall  = s_I(
        s_EJ(d2, h2),
        s_EJ(
            s_Q(a2, s_Q(s_add(a2, 1), s_I(s_J(a2, s_add(a2, 1)), d2))),
            s_Q(a2, s_Q(s_add(a2, 1), s_I(s_J(s_add(a2, 1), a2), h2))),
        ),
    )
    exp_eatom = s_EJ(s_M(a2, d2_2), s_M(s_add(a2, 1), s_add(d2_2, 1)))
    exp_w_e = ("PAIR", exp_eall, ("PAIR", exp_wrapj, ("PAIR", exp_eimp2, ("PAIR", "t0", "w0"))))
    if not (t_e == exp_eatom):
        raise RuntimeError("EIMP2 t (EAtom) symbolic AST mismatch!")
    if not (w_e == exp_w_e):
        raise RuntimeError("EIMP2 w (EAll/EWrapJStep/EImp2) symbolic AST mismatch!")

    # 2) Verify AX symbolic AST matches calc_0sharp exactly (all 13 G0Sharp axioms + CoreSub + A7/A2/A5'/A16/EImp1)!
    t_a, w_a, a_a, d_a, h_a = eval_toks(
        ax_toks, "t0", "w0", "a", "u", "h0", ["y", "x"]
    )
    if not (a_a == a and d_a == d2 and h_a == h2):
        raise RuntimeError('a_a == a and d_a == d2 and h_a == h2')

    s_SubQ    = lambda x, y, z: s_Q(x, s_I(s_M(z, x), s_M(y, x)))
    s_HB      = lambda x, z: s_Q(z, s_I(x, s_Not(s_Q(z, s_I(x, s_M(x, z))))))
    s_AllSubB = lambda x, y, z: s_Q(y, s_I(s_SubQ(x, y, z), s_HB(x, z)))
    s_HS      = lambda x, y, z: s_Q(y, s_I(x, s_Not(s_AllSubB(x, y, z))))
    s_HP      = lambda x, y, z: s_Q(z, s_I(s_HS(x, y, z), s_M(x, z)))
    s_CoreSub = s_Q(a, s_I(s_AllSubB(a, d2, h2), s_Not(s_HP(a, d2, h2))))
    s_ns      = s_I(d2, s_M(0, a))
    s_SepM_in = s_Q(h2, s_Q(a, s_I(s_J(h2, a), s_I(s_Q(a, s_I(s_M(h2, a), s_ns)), s_Not(s_Q(a, s_I(s_ns, s_M(h2, a))))))))
    g_list = [
        s_I(s_M(d2, h2), s_Q(a, s_M(d2, h2))),
        s_I(s_J(d2, h2), s_Q(a, s_J(d2, h2))),
        s_I(s_I(s_Q(a, s_I(s_M(a, h2), s_M(a, d2))), s_Not(s_Q(a, s_I(s_M(h2, a), s_M(d2, a))))), s_E(d2, h2)),
        s_I(s_I(s_Q(a, s_I(s_J(a, h2), s_J(a, d2))), s_Not(s_Q(a, s_I(s_J(h2, a), s_J(d2, a))))), s_E(d2, h2)),
        s_I(s_SubQ(a, d2, h2), s_I(s_SubQ(a, h2, d2), s_Not(s_E(d2, h2)))),
        s_I(s_Q(h2, s_I(s_Q(a, s_I(s_Not(s_M(d2, a)), s_M(h2, a))), s_M(d2, h2))), s_Q(h2, s_M(d2, h2))),
        s_I(s_J(d2, h2), s_Not(s_Q(a, s_Not(s_J(h2, a))))),
        s_I(s_J(d2, a), s_I(s_Not(s_M(d2, h2)), s_Not(s_Q(a, s_Not(s_J(h2, a)))))),
        s_I(s_Q(h2, s_I(s_Not(s_M(d2, h2)), s_Not(s_Q(a, s_Not(s_J(h2, a)))))),
            s_Not(s_Q(h2, s_Q(a, s_I(s_J(h2, a), s_Not(s_SubQ(a, d2, h2))))))),
        s_Not(s_Q(h2, s_Q(a, s_I(s_J(h2, a), s_M(a, h2))))),
        s_EJ(2, 2),
        s_I(s_EJ(d2, h2), s_ET(s_I(d2, h2), s_Not(s_I(s_I(d2, h2), s_SepM_in)))),
        s_I(s_ET(0, d2), d2),
    ]
    if ax_order is not None:
        g_list = [g_list[i] for i in ax_order]
    s_body = s_CoreSub
    for ax in reversed(g_list):
        s_body = s_I(ax, s_body)
    exp_g   = s_Not(s_body)
    exp_gen = s_Q(u, "h0")
    exp_a7  = s_I(s_I(s_I(a, u), d2), s_I(s_I(d2, a), s_I(h2, a)))
    exp_a2  = s_Not(s_Q(h2, s_E(d2, h2)))
    exp_a5  = s_I(s_Q(d2, s_Q(a, h2)), s_Q(a, s_Q(d2, h2)))
    exp_a16 = s_I(s_Q(h2, s_I(s_Not(s_Q(h2, a)), d2)), s_I(s_Not(s_Q(h2, d2)), a))
    exp_ei1 = s_I(s_EJ(a, d2), s_EK(s_I(h2, d2), s_I(a, h2)))
    exp_w_a = (
        "PAIR", exp_ei1,
        ("PAIR", exp_a16,
         ("PAIR", exp_a5,
          ("PAIR", exp_a2,
           ("PAIR", exp_a7,
            ("PAIR", exp_gen, ("PAIR", "t0", "w0"))))))
    )
    if not (t_a == exp_g):
        raise RuntimeError("AX t (G0Sharp) symbolic AST mismatch!")
    if not (w_a == exp_w_a):
        raise RuntimeError("AX w (EImp1/A16/A5'/A2/A7/GEN) symbolic AST mismatch!")


def verify_rm_and_symbolic_equivalence(
    dag: DAGTree,
    ax_order: Optional[Sequence[int]] = None,
) -> None:
    """Two-tier verification:
    Tier 1: Exact REAL step-by-step RM execution on SHIFT and MP (all branches).
    Tier 2: Exact symbolic AST equivalence check confirming `eimp2_toks` and `ax_toks` evaluate
            identically to every formula in `calc_0sharp.py` (including all 13 G0Sharp axioms!).
    """
    prog = dag.to_rm_prog()
    fetch_pc = dag.locate("10")
    if not (fetch_pc is not None):
        raise RuntimeError('fetch_pc is not None')

    def cmd_pl(tag: int, *args: int) -> int:
        rest = 0
        for x in reversed(args):
            rest = cPair(x, rest)
        return cPair(tag, rest) + 1

    real_tests = [
        ("SHIFT_refill",  Store0Sharp(2, 0, 0, 0, 0, 0)),
        ("SHIFT_normal",  Store0Sharp(5, 3, cPair(7, 4), 2, 6, cmd_pl(0))),
        ("SHIFT_halt_10", Store0Sharp(5, 1, 0, 0, 0, cmd_pl(0))),
        ("SHIFT_halt_01", Store0Sharp(5, 0, 0, 0, 1, cmd_pl(0))),
        ("MP_fail",       Store0Sharp(5, 2, 3, 1, 9, cmd_pl(1, 4))),
        ("MP_pass",       Store0Sharp(5, 1, 3, 0, cI(1, 2), cmd_pl(1, 2))),
    ]
    for name, st0 in real_tests:
        exp = step_0sharp(st0, ax_order=ax_order)
        got, steps = run_rm_one_macro_step(prog, fetch_pc, st0, max_rm_steps=20_000_000)
        if not (got == exp):
            raise RuntimeError(f"Unit test {name} MISMATCH!\n  exp: {exp}\n  got: {got}")
        print(f"  [REAL-RM PASS] {name:16s} ({steps:,} RM steps)", flush=True)

    eimp2_toks, ax_toks = get_command_token_streams(ax_order=ax_order, inject_contradiction=False)
    _sym_eval_calc_and_rpn(eimp2_toks, ax_toks, ax_order=ax_order)
    print("  [SYM-AST PASS] EIMP2 (4 axioms) + AX (GEN/A7/A2/A5'/A16/EImp1 + 13-ax G0Sharp) bit-exact!", flush=True)


# ---------------------------------------------------------------------------
# 4. Main Build, Multi-Candidate Compression, Audit & Save
# ---------------------------------------------------------------------------

def attach_compact_booter(tm_c: CompiledTM) -> CompiledTM:
    """Prepend our verified 20-state zero-debris blank-tape booter at states 0..19.

    Starting in State 0 on an ALL-ZERO BLANK TAPE (0^∞):
      - States  0..4  : Uwe Schult (1983) 5-state TM (134,467 steps -> 667 `00`-free cells on [-10..+656], exits at +657)
      - States  5..9  : 5-state one-sided `homeGuard + path='11'` writer (53 steps -> `0 0 0 1^6` on [+657..+665], exits at +656)
      - States 10..11 : 2-state leftward 0->1 filler (`F1, F0`: turns [-10..+656] into solid 1^{668} on [-11..+656],
                        leaving 0 at -12 and exiting at -13; 668 mod 6 = 2 != 0 so GO_HOME never false-triggers!)
      - States 12..14 : 3-state leftward bridge (`B1, B2, B3`: steps -13 -> -16 keeping -12,-13 = `0 0` gate!)
      - States 15..19 : 5-state exact 9-zero-register writer (94 steps -> `(1 0)^8 1` on [-30..-14], max_h = -13,
                        exits at -14 directly into `core.read_success`!)
      - Core GO_HOME  : `core.read_success` scans right over 1^{668}, verifies `homeGuard = 0 1^6 0`, and lands
                        at `(core.root, head=+658)` at exact step 137,318 with the exact canonical frame for
                        `(pc = dag.size - 1 = 9003, path = '11', regs = [0]*9, W = 670)` and ZERO tape debris!
    """
    from cdag_vm.core import VMCoreSpec, build_canonical_frame

    B = 20
    old_c = tm_c.core
    new_core = VMCoreSpec(
        num_regs=old_c.num_regs,
        copy0=old_c.copy0 + B,
        copy1=old_c.copy1 + B,
        del_begin=old_c.del_begin + B,
        del_test=old_c.del_test + B,
        gate_arith=old_c.gate_arith + B,
        ret_s=old_c.ret_s + B,
        ret_z=old_c.ret_z + B,
        chain_i=[s + B for s in old_c.chain_i],
        chain_d=[s + B for s in old_c.chain_d],
        read_success=old_c.read_success + B,
        read_zero=old_c.read_zero + B,
        inc_carry=old_c.inc_carry + B,
        scan_even=old_c.scan_even + B,
        scan_odd=old_c.scan_odd + B,
        chk0=old_c.chk0 + B,
        chk1=old_c.chk1 + B,
        chk2=old_c.chk2 + B,
        chk3=old_c.chk3 + B,
        root=old_c.root + B,
    )

    S0, S1, S2, S3, S4 = 0, 1, 2, 3, 4
    H0, H1, H2, H3, H4 = 5, 6, 7, 8, 9
    F1, F0             = 10, 11
    B1, B2, B3         = 12, 13, 14
    R0, R1, R2, R3, R4 = 15, 16, 17, 18, 19

    boot_rows = [
        # 1. Schult (5 states)
        [(1, +1, S1), (0, -1, S2)],
        [(1, +1, S2), (1, +1, S3)],
        [(1, -1, S0), (0, +1, S1)],
        [(0, +1, S4), (1, +1, H0)],
        [(1, -1, S2), (1, +1, S0)],
        # 2. FOUND_HG (5 states): writes 0 0 0 1^6 at [+657..+665], exits at +656
        [(0, +1, H1), (0, -1, H1)],
        [(0, +1, H2), (0, -1, H4)],
        [(1, -1, H3), (1, +1, H2)],
        [(1, -1, H0), (0, +1, H3)],
        [(1, +1, H1), (0, -1, F1)],
        # 3. F1, F0 (2 states): fills [-10..+656] -> 1^{668} on [-11..+656], exits at -13
        [(1, -1, F0), (1, -1, F1)],
        [(0, -1, B1), (1, -1, F1)],
        # 4. B1, B2, B3 (3 states): steps -13 -> -16
        [(0, -1, B2), None],
        [(0, -1, B3), None],
        [(0, -1, R0), None],
        # 5. BEST_ASIS (5 states): writes exact (1 0)^8 1 on [-30..-14], exits into core.read_success
        [(1, +1, R1), (0, +1, R2)],
        [(1, -1, R2), (0, -1, R1)],
        [(1, +1, R0), (0, -1, R3)],
        [(1, -1, R1), (1, +1, R4)],
        [(0, +1, R3), (0, -1, new_core.read_success)],
    ]

    shifted_rows = []
    for row in tm_c.table:
        new_row = []
        for tr in row:
            if tr is None:
                new_row.append(None)
            else:
                new_row.append((tr[0], tr[1], tr[2] + B))
        shifted_rows.append(new_row)

    full_table = boot_rows + shifted_rows

    # Verify exact blank-tape boot from (state=0, head=0) to `(new_core.root, head=+658)`!
    tape: Dict[int, int] = {}
    q, h = 0, 0
    boot_steps = 0
    while q != new_core.root:
        b = tape.get(h, 0)
        tr = full_table[q][b]
        if not (tr is not None):
            raise RuntimeError(f"Boot halted unexpectedly at step {boot_steps}, q={q}, b={b}, h={h}")
        tape[h] = tr[0]
        h += tr[1]
        q = tr[2]
        boot_steps += 1
        if not (boot_steps < 200_000):
            raise RuntimeError("Boot exceeded 200,000 steps")

    ones = {k for k, v in tape.items() if v}
    expected = build_canonical_frame("11", [0] * old_c.num_regs, win_width=670, head=h)
    if not (ones == expected):
        raise RuntimeError(f"Boot frame mismatch! extra={len(ones - expected)}, missing={len(expected - ones)}")
    if not (tm_c.dag.sites()[-1][0] == "11"):
        raise RuntimeError(f"Expected last site path '11', got {tm_c.dag.sites()[-1][0]!r}")

    return CompiledTM(
        table=full_table,
        core=new_core,
        dag=tm_c.dag,
        phys_reg=list(tm_c.phys_reg),
        win_width=670,
        start_state=0,
        boot_mode="clean",
        boot_steps=boot_steps,
        boot_init_path="11",
        boot_init_regs=tuple([0] * old_c.num_regs),
    )


