#!/usr/bin/env python3
"""Standalone Contextual-DAG Builder for the V_{2h} Rank-Reflection ZFC Diagonalizer.

Embeds the 178-node zf_173 register-machine DAG skeleton derived from the MIT-licensed
`TreeData.lean` (`C_NEQ + G_B2` Hilbert calculus) so offline verification requires zero
external files.
"""

from __future__ import annotations

from typing import Dict, List, Sequence, Tuple

from cdag_vm import DAGBuilder, DAGPrim, DAGTree

# Embedded MIT-licensed zf_173 DAG node table (James Chang & Google LLC, TreeData.lean).
_ZF173_NODES = [('L', 'dec', 5, 0), ('L', 'dec', 6, 0), ('L', 'continueTo', -1, 2), ('N', 1, 2), ('L', 'breakTo', -1, 1), ('N', 3, 4), ('N', 0, 5), ('N', 6, 1), ('L', 'continueTo', -1, 1), ('N', 0, 8), ('N', 9, 5), ('N', 7, 10), ('L', 'halt', -1, 0), ('N', 11, 12), ('L', 'dec', 2, 0), ('L', 'incContinue', 7, 2), ('N', 1, 15), ('L', 'dec', 7, 0), ('L', 'incContinue', 6, 1), ('N', 17, 18), ('N', 16, 19), ('L', 'incContinue', 6, 2), ('N', 20, 21), ('N', 14, 22), ('L', 'incContinue', 2, 1), ('N', 17, 24), ('N', 23, 25), ('L', 'incContinue', 5, 1), ('N', 1, 27), ('N', 26, 28), ('N', 13, 29), ('L', 'dec', 8, 0), ('N', 31, 4), ('L', 'dec', 0, 0), ('L', 'inc', 8, 0), ('N', 34, 21), ('N', 33, 35), ('L', 'inc', 0, 0), ('L', 'decCont1', 6, 0), ('N', 37, 38), ('N', 36, 39), ('N', 32, 40), ('N', 31, 22), ('L', 'incContinue', 8, 1), ('N', 17, 43), ('N', 42, 44), ('L', 'incContinue', 3, 1), ('N', 1, 46), ('N', 45, 47), ('N', 41, 48), ('L', 'dec', 3, 0), ('N', 14, 18), ('L', 'inc', 1, 0), ('L', 'dec', 1, 0), ('N', 53, 18), ('N', 16, 54), ('N', 55, 38), ('N', 52, 56), ('N', 57, 25), ('N', 51, 58), ('N', 52, 21), ('N', 0, 60), ('N', 61, 28), ('N', 59, 62), ('L', 'dec', 4, 0), ('N', 64, 60), ('L', 'incContinue', 4, 1), ('N', 1, 66), ('N', 65, 67), ('N', 59, 68), ('N', 52, 52), ('N', 70, 70), ('L', 'decCont1', 7, 0), ('N', 71, 72), ('N', 57, 73), ('N', 26, 74), ('N', 69, 75), ('N', 76, 52), ('N', 63, 77), ('N', 45, 28), ('N', 78, 79), ('N', 50, 60), ('N', 81, 47), ('N', 59, 82), ('N', 83, 76), ('N', 45, 67), ('N', 85, 76), ('N', 84, 86), ('N', 83, 75), ('N', 69, 88), ('N', 63, 88), ('N', 63, 75), ('N', 91, 52), ('N', 92, 52), ('N', 69, 93), ('N', 75, 94), ('N', 75, 95), ('N', 52, 75), ('N', 52, 97), ('N', 59, 98), ('N', 92, 99), ('N', 52, 100), ('N', 52, 77), ('N', 90, 102), ('N', 101, 103), ('N', 88, 97), ('N', 83, 100), ('N', 105, 106), ('N', 78, 107), ('N', 69, 100), ('N', 92, 109), ('N', 76, 110), ('N', 96, 94), ('N', 83, 112), ('N', 83, 93), ('N', 98, 88), ('N', 115, 52), ('N', 84, 116), ('N', 90, 70), ('N', 89, 116), ('N', 118, 119), ('N', 117, 120), ('N', 114, 121), ('N', 99, 95), ('N', 123, 97), ('N', 75, 100), ('N', 125, 75), ('N', 114, 126), ('N', 83, 127), ('N', 128, 92), ('N', 83, 129), ('N', 83, 120), ('N', 130, 131), ('N', 75, 77), ('N', 133, 127), ('N', 99, 134), ('N', 133, 135), ('N', 130, 136), ('N', 75, 99), ('L', 'inc', 7, 0), ('N', 139, 21), ('N', 50, 140), ('N', 138, 141), ('L', 'clrDec', 1, 0), ('N', 11, 143), ('N', 144, 19), ('N', 64, 27), ('N', 146, 11), ('N', 145, 147), ('N', 142, 148), ('N', 105, 149), ('N', 137, 150), ('N', 132, 151), ('N', 124, 152), ('N', 122, 153), ('N', 105, 154), ('N', 113, 155), ('N', 111, 156), ('N', 108, 157), ('N', 104, 158), ('N', 96, 159), ('N', 90, 160), ('N', 89, 161), ('N', 87, 162), ('N', 80, 163), ('N', 50, 164), ('N', 11, 69), ('N', 54, 166), ('N', 86, 167), ('N', 165, 168), ('L', 'continueTo', -1, 3), ('N', 169, 170), ('N', 50, 171), ('N', 54, 62), ('N', 172, 173), ('N', 49, 174), ('N', 175, 21), ('N', 30, 176)]
_ZF173_PERM = [6, 2, 0, 4, 5, 7, 8, 1, 3]


def load_embedded_zf173_dag() -> Tuple[DAGTree, List[int]]:
    from cdag_vm.ir import DAGNode
    nodes = []
    for idx, item in enumerate(_ZF173_NODES):
        if item[0] == "L":
            nodes.append(DAGNode(nid=idx, size=1, leaf=DAGPrim(item[1], item[2], item[3])))
        else:
            l, r = item[1], item[2]
            nodes.append(DAGNode(nid=idx, size=nodes[l].size + nodes[r].size, left=l, right=r))
    return DAGTree(nodes=nodes, root_id=len(nodes) - 1, num_regs=9), list(_ZF173_PERM)


# 14 logical registers:
#   0..8 : zf_173 register bank (np, t, w, a, d, h, s1, s2, pl)
#   9..13: clk (outer clock), n (current D-value & accumulator), phi (generated Delta_0),
#          m (var bound in gen_delta0 / search counter in search_vh), sav (code/h/theorem temp)
R_NP, R_T, R_W, R_A, R_D, R_H, R_S1, R_S2, R_PL, R_CLK, R_N, R_PHI, R_M, R_SAV = range(14)
NUM_REGS = 14


class ZFCRankReflBuilder:
    """Hash-consed Contextual-DAG builder for the V_{2h} Rank-Reflection ZFC Diagonalizer."""

    def __init__(self) -> None:
        self.b = DAGBuilder(NUM_REGS)
        self.zf_dag, self.zf_perm = load_embedded_zf173_dag()
        self._zf_memo: Dict[int, int] = {}
        self._init_primitives()

    def imp(self, nid: int) -> int:
        if nid in self._zf_memo:
            return self._zf_memo[nid]
        nd = self.zf_dag.nodes[nid]
        res = (
            self.b.leaf(nd.leaf)
            if nd.is_leaf
            else self.b.node(self.imp(nd.left), self.imp(nd.right))
        )
        self._zf_memo[nid] = res
        return res

    def lz(self, nid: int) -> int:
        """Leading left-edge ('0') depth from `nid` to its leftmost leaf."""
        d = 0
        while not self.b.nodes[nid].is_leaf:
            nid = self.b.nodes[nid].left
            d += 1
        return d

    def seq_hg(self, items: Sequence[int]) -> int:
        """homeGuard-safe sequential composition: folds any item with leading
        0-depth >= 5 onto a '1'-edge with its predecessor."""
        buf: List[int] = []
        for x in items:
            if self.lz(x) >= 5 and buf:
                buf.append(self.b.node(buf.pop(), x))
            else:
                buf.append(x)
        return self.b.seq(buf)

    def fast_move_add2(self, src: int, dst1: int, dst2: int) -> int:
        """2-node move_add2: dst1 += src; dst2 += src; src := 0."""
        return self.b.node(
            self.b.dec(src),
            self.b.node(self.b.inc(dst1), self.b.inc_continue(dst2, 2)),
        )

    def fast_copy_add(self, src: int, dst: int) -> int:
        """4-node copy_add: dst += src (preserves src; tmp = R_S1 == 0)."""
        return self.b.node(
            self.fast_move_add2(src, dst, R_S1),
            self.b.move_add(R_S1, src),
        )

    def _init_primitives(self) -> None:
        b = self.b
        # Reused zf_173 subtrees
        self.N_EQ_H_S1 = self.imp(11)       # if h == s1: NORM else BRK1 (clears h, s1)
        self.N_POP_W = self.imp(26)         # (s1, w) := cUnpair(w)
        self.N_POP_W_TO_H = self.imp(29)    # h += fst(w); w := snd(w)
        self.N_POP_PL_TO_A = self.imp(48)   # a += fst(pl); pl := snd(pl)
        self.N_PUSH_T = self.imp(59)        # w := cPair(t, w); t := 0
        self.N_T_P2 = self.imp(70)          # t += 2
        self.N_T_P4 = self.imp(71)          # t += 4
        self.N_MKI = self.imp(75)           # t := cI(pop_w, t)
        self.N_MKQ_D = self.imp(77)         # t := cQ(d, t)
        self.N_MKQ_H = self.imp(92)         # t := cQ(h, t)
        self.N_MKM_DH = self.imp(94)        # push_t; t := cM(d, h) = (v_h notin v_d)
        self.N_MKNOT = self.imp(99)         # t := cI(t, cF)
        self.N_MKM_AH = self.imp(114)       # push_t; t := cM(a, h) = (v_h notin v_a)
        self.N_A34_TAIL = self.imp(117)     # completes N114 -> A34_LEFT(a, d, h)
        self.N_MKM_HA = self.imp(118)       # push_t; t := cM(h, a) = (v_a notin v_h)
        self.N_SUBQ = self.imp(120)         # push_t; t := cSubQ(a, d, h) = (d <= h, bound a)
        self.N_MKI_Q_H_NOT = self.imp(125)  # N_MKI; N_MKQ_H; N_MKNOT = ~forall h. (pop_w -> t)
        self.N_MKI_Q_D = self.imp(133)      # N_MKI; N_MKQ_D = forall d. (pop_w -> t)
        self.N_MV_D_H = self.imp(146)       # move_add(d -> h)
        self.N_AX_GATE = self.imp(169)      # dec(a); AX; else MP
        self.N_MV_T_S1 = self.imp(54)       # move_add(t -> s1)
        self.N_MV_S1_D = self.imp(67)       # move_add(s1 -> d)
        self.N_CLR_H = self.imp(9)          # clr(h)

        # Compact clears & shared CSE subtrees
        self.N_CLR_T = b.clr(R_T)
        self.N_PUSH_CF = b.node(self.N_PUSH_T, self.N_T_P2)
        self.N_COPY_PHI_T = self.fast_copy_add(R_PHI, R_T)
        self.N_DH_I_QH = self.seq_hg([self.N_MKM_DH, self.N_MKI, self.N_MKQ_H])
        self.N_PREP_CMP = b.node(self.N_MV_T_S1, b.move_add(R_SAV, R_H))

    def build_proof_runner(self) -> int:
        b = self.b
        shift_body = self.seq_hg([self.N_CLR_T, b.move_add(R_H, R_T), self.N_POP_W_TO_H])
        cmd_step = self.seq_hg([
            b.inc(R_PL),
            self.N_POP_PL_TO_A,
            b.if_dec_else(R_A, self.N_AX_GATE, shift_body),
        ])
        return b.node(
            b.node(
                b.node(b.while_dec(R_PL, cmd_step), b.clr_dec(R_W)),
                b.clr_dec(R_D),
            ),
            b.clr_dec(R_H),
        )

    def build_ext(self) -> int:
        """Build Ext = forall 0,1. Sub(2,0,1) -> Sub(2,1,0) -> (forall 2. 0notin2 -> 1notin2)."""
        b = self.b
        return self.seq_hg([
            b.inc(R_A), b.inc(R_A), b.inc(R_H), self.N_SUBQ,
            b.inc(R_D), b.dec(R_H), self.N_SUBQ,
            self.N_MKM_AH, self.N_A34_TAIL,
            self.N_MKI, self.N_MKI_Q_D,
            b.node(self.N_MKQ_H, b.clr_dec(R_A)),
            b.clr_dec(R_D),
        ])

    def build_hf0(self) -> int:
        """Build 4-variable HF**(0) on top of T = Ext (A=D=H=0 -> A=D=H=0)."""
        b = self.b
        return self.seq_hg([
            b.inc(R_D), b.inc(R_D), b.inc(R_D), self.N_MKM_DH,
            b.dec(R_D), b.inc(R_H), self.N_SUBQ, self.N_MKNOT,
            b.inc(R_H), self.N_MKM_AH, self.N_MKI_Q_D,
            b.inc(R_D), b.dec(R_H), self.N_MKM_DH, self.N_MKI, self.N_MKI, self.N_MKQ_H,
            b.dec(R_H), self.N_MKQ_H,
            self.N_MKM_DH, b.inc(R_H), self.N_DH_I_QH,
            self.N_MKI_Q_D, b.dec(R_H), b.clr_dec(R_D),
        ])

    def build_wrap_tail(self) -> int:
        """Given W = (Ext, 0) and T = P (A=D=H=0), build Ext -> ~forall 0. (P -> phi) in T."""
        return self.seq_hg([self.N_PUSH_T, self.N_COPY_PHI_T, self.N_MKI_Q_H_NOT, self.N_MKI])

    def build_want_hf(self) -> int:
        return self.seq_hg([self.build_ext(), self.build_hf0(), self.build_wrap_tail()])

    def build_want_vh(self) -> int:
        """Given PL = h and T = W = A = D = H = 0, build Ext -> ~forall 0. (InV_{2h}(0) -> phi) in T."""
        b = self.b
        inv_step = self.seq_hg([
            self.N_MKNOT, self.N_MKM_HA, self.N_MKI_Q_D,
            self.N_MKNOT, self.N_DH_I_QH,
        ])
        return self.seq_hg([
            self.build_ext(),
            self.N_PUSH_CF,
            b.inc(R_H),
            b.while_dec(R_PL, inv_step),
            self.N_CLR_H,
            self.build_wrap_tail(),
        ])

    def build_gen_delta0(self) -> int:
        """5-command guaranteed-Delta_0 generator with fresh subset closure Close_M."""
        b = self.b
        cmd_bq = self.seq_hg([
            self.fast_copy_add(R_D, R_H),
            b.inc(R_H),
            b.inc(R_M),
            self.N_DH_I_QH,
            b.clr_dec(R_H),
        ])
        cmd_set_dh = self.seq_hg([
            self.N_CLR_H,
            self.N_MV_D_H,
            self.fast_move_add2(R_A, R_M, R_S1),
            self.N_MV_S1_D,
        ])
        gen_step = self.seq_hg([
            b.inc(R_PL),
            self.N_POP_PL_TO_A,
            b.if_dec_else(
                R_A,
                b.if_dec_else(
                    R_A,
                    b.if_dec_else(
                        R_A,
                        b.if_dec_else(R_A, cmd_set_dh, cmd_bq),
                        self.N_MKM_DH,
                    ),
                    self.N_MKI,
                ),
                self.N_PUSH_CF,
            ),
        ])
        close_step = self.seq_hg([
            b.inc(R_D),
            self.N_MKNOT,
            self.N_SUBQ,
            self.N_MKNOT,
            self.N_MKI_Q_D,
        ])
        return self.seq_hg([
            self.N_T_P2,
            b.node(b.while_dec(R_PL, gen_step), b.clr_dec(R_D)),
            self.N_CLR_H,
            self.fast_copy_add(R_M, R_A),
            b.inc(R_A),
            b.node(b.while_dec(R_M, close_step), b.clr_dec(R_D)),
            b.node(b.move_add(R_T, R_PHI), b.clr_dec(R_A)),
            b.clr_dec(R_W),
        ])

    def build_clock(self, clock_mode: str = "flagship") -> int:
        """Doubly-nested tetration super-clock initializer:
          - 'flagship': Let f(t) = cI(0, t) = 2t^2 + 2t + 4 and h(t) = f^{f(t)}(0).
            Starting from regs = [0]*14:
              1. N_T_P4               -> T = 4
              2. body = N_MKI; step_sav -> T = f(4) = 44 -> T = f^{44}(0)
              3. move_add(R_T, R_CLK) -> CLK = f^{44}(0), T = 0
              4. while_dec(R_CLK, body) -> T = h^{f^{44}(0)}(0), CLK = 0
              5. move_add(R_T, R_CLK) -> CLK = B' = h^{f^{44}(0)}(0), all other 13 regs = 0.
            Since h(t) = f^{f(t)}(0) > 2^{2^t} and h(0) = f^4(0) > 2 ↑↑ 4,
            B' = h^{f^{44}(0)}(0) > 2 ↑↑ (2 * f^{44}(0) + 2) > 2 ↑↑ (2^{2^{44}}) >> 2 ↑↑ (2^{65536}).
          - 'smoke_1' / 'smoke_2': identical N_T_P4 + N_MKI warm-up (expands W: 28 -> 75 > 74),
            then clears T and sets R_CLK := B.
        """
        b = self.b
        if clock_mode == "flagship":
            step_sav = b.node(b.move_add(R_T, R_SAV), b.while_dec(R_SAV, self.N_MKI))
            body = b.node(self.N_MKI, step_sav)
            mv_clk = b.move_add(R_T, R_CLK)
            return self.seq_hg([
                self.N_T_P4,
                body,
                mv_clk,
                b.while_dec(R_CLK, body),
                mv_clk,
            ])
        if clock_mode.startswith("smoke_"):
            B = int(clock_mode.split("_")[1])
            return self.seq_hg([
                self.N_T_P4,
                self.N_MKI,
                self.N_CLR_T,
                b.add_const(R_CLK, B),
            ])
        raise ValueError(f"Unknown clock_mode: {clock_mode}")

    def build_full(self, clock_mode: str = "flagship") -> DAGTree:
        b = self.b
        pr = self.build_proof_runner()
        want_hf = self.build_want_hf()
        want_vh = self.build_want_vh()
        gen_delta0 = self.build_gen_delta0()
        init_clock = self.build_clock(clock_mode)

        unpair_pl_pr = self.seq_hg([
            self.N_POP_PL_TO_A,
            b.move_add(R_PL, R_SAV),
            b.move_add(R_A, R_PL),
            pr,
        ])
        swap_sav_pl_t = self.seq_hg([
            b.move_add(R_SAV, R_PL),
            b.move_add(R_T, R_SAV),
        ])

        search_step = self.seq_hg([
            b.inc(R_N),
            self.fast_copy_add(R_M, R_PL),
            unpair_pl_pr,
            swap_sav_pl_t,
            want_vh,
            b.inc(R_M),
            b.inc(R_M),
            self.N_PREP_CMP,
            b.node(self.N_EQ_H_S1, b.clr_dec(R_M)),
        ])
        search_vh = self.seq_hg([b.inc(R_M), b.while_dec(R_M, search_step)])

        check_and_run = self.seq_hg([
            b.inc(R_T),
            swap_sav_pl_t,
            gen_delta0,
            want_hf,
            self.N_PREP_CMP,
            b.node(self.N_EQ_H_S1, search_vh),
            b.clr_dec(R_PHI),
        ])
        inner_step = self.seq_hg([
            self.fast_copy_add(R_NP, R_PL),
            unpair_pl_pr,
            b.if_dec_else(R_T, check_and_run, b.clr_dec(R_SAV)),
        ])
        outer_step = self.seq_hg([
            self.fast_copy_add(R_N, R_NP),
            b.inc(R_NP),
            b.inc(R_N),
            b.while_dec(R_NP, inner_step),
        ])
        main = self.seq_hg([
            init_clock,
            b.while_dec(R_CLK, outer_step),
            b.halt(),
        ])
        return b.build(main).compact()
