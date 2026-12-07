#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Standalone end-to-end verifier for BB(359) LimBox (System F_omega), BB(381) MetaBox (System F_4),
BB(385) MetaBox-CoC (lambda-C, (*, Box)), and BB(389) Slim_Om_w(0) literal 0^inf -> HALT witness.

Python 3 stdlib only (automatically compiles temporary C simulators via cc/gcc when available,
leaving zero build residue; pass --pure-python-all to force pure Python simulation).

Verifies four independent pillars:
  1. 54-state Delta_2_EFB window contract (73/73 windows in pure Python) and exact bit-for-bit
     embedding inside all 4 total tables (unique halt at (Q_boot + 6, 0)).
  2. Dual mechanical type-checking in System F_omega and CoC (lambda-C PTS) kernels, negative
     soundness rejections, erasure equality, genuine CoC (*, Box) check, and small-input probes.
  3. Universal U_BLC_K (859 Delta_2 symbols) semantics and exact bit-for-bit target payload
     recomputation matching every machine.
  4. Literal blank-tape simulation from 0^inf at state 0 verifying exact D0:0 handoff (zero
     debris, zero dead-slot touches) on all 4 machines and full 0^inf -> HALT (0 ones) on BB(389).
"""
from __future__ import annotations

from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import system_fw_coc as sfw
from system_fw_coc import (
    STAR, K_1, K_2, TVar, TApp,
    arr, forall, tabs, Var, Lam, App, app, tlam, tapp,
    typecheck_fw, fw_term_to_coc, typecheck_and_erase_coc,
    erase_fw, encode_blc, norm_lambda, decode_cnat, eval_d2_cnat,
    CExpr, C_STAR, C_BOX, CVar, CLam, CApp, c_arr, typecheck_coc,
    UTerm, UVar, UAbs, UApp, CTerm, CComb, CVarC, CAppC,
    D_C, K_D, I_D, S_D, d_s1, d2_polish, reduce_d2_whnf,
)

C5_DEC = {"00": ".", "11": "0", "10": "1", "01": "#"}

KI_D = CAppC(D_C, CAppC(D_C, CAppC(D_C, D_C)))
DK_D = CAppC(D_C, K_D)
C_S = CComb("S")
C_K = CComb("K")
C_I = CComb("I")
C_KI = CComb("KI")
C_D = CComb("0")
M_c = CAppC(CAppC(C_S, C_I), C_I)


# ---------------------------------------------------------------------------
# Embedded C simulators (compiled in a TemporaryDirectory when cc/gcc exists)
# ---------------------------------------------------------------------------

SIM_BOOT_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef struct { uint8_t w; int8_t d; int16_t nq; } Tr;

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    FILE *f = fopen(argv[1], "r");
    if (!f) return 2;
    int Q;
    if (fscanf(f, "%d", &Q) != 1) return 2;
    Tr *T = calloc((size_t)Q * 2, sizeof(Tr));
    for (int q = 0; q < Q; q++)
        for (int s = 0; s < 2; s++) {
            int w, d, nq;
            if (fscanf(f, "%d %d %d", &w, &d, &nq) != 3) return 2;
            T[q * 2 + s] = (Tr){(uint8_t)w, (int8_t)d, (int16_t)nq};
        }
    fclose(f);

    FILE *wf = fopen(argv[2], "r");
    if (!wf) return 2;
    fseek(wf, 0, SEEK_END);
    long wlen = ftell(wf);
    fseek(wf, 0, SEEK_SET);
    char *want = calloc((size_t)wlen + 1, 1);
    if (fread(want, 1, (size_t)wlen, wf) != (size_t)wlen) return 2;
    fclose(wf);
    while (wlen > 0 && (want[wlen - 1] == '\n' || want[wlen - 1] == '\r')) want[--wlen] = 0;

    uint64_t max_steps = (argc >= 4) ? strtoull(argv[3], NULL, 10) : 500000000ULL;
    size_t cap = 1 << 20;
    uint8_t *tape = calloc(cap, 1);
    size_t h = cap / 2, lo = h, hi = h;
    int q = 0;
    for (uint64_t step = 1; step <= max_steps; step++) {
        uint8_t cur = tape[h];
        Tr tr = T[q * 2 + cur];
        if (tr.nq == -99) {
            printf("UNDEF step=%llu q=%d s=%d\n", (unsigned long long)step, q, cur);
            return 1;
        }
        tape[h] = tr.w;
        if (h < lo) lo = h;
        if (h > hi) hi = h;
        h += tr.d;
        if (h < 16 || h >= cap - 16) { printf("OOB\n"); return 1; }
        if (tr.nq == -2) {
            size_t mn = cap, mx = 0;
            for (size_t i = lo; i <= hi; i++) if (tape[i]) { if (i < mn) mn = i; if (i > mx) mx = i; }
            if (mn < h) { printf("DEBRIS_LEFT mn=%zu h=%zu\n", mn, h); return 1; }
            size_t end = ((mx - h) % 2 == 0) ? (mx + 1) : mx;
            size_t nsym = (end - h + 1) / 2;
            char *got = calloc(nsym + 1, 1);
            for (size_t i = 0; i < nsym; i++) {
                uint8_t b0 = tape[h + 2 * i], b1 = tape[h + 2 * i + 1];
                if (b0 == 1 && b1 == 1) got[i] = '0';
                else if (b0 == 1 && b1 == 0) got[i] = '1';
                else { printf("BAD_CELL at %zu: %d%d\n", i, b0, b1); return 1; }
            }
            char *p = got;
            while (*p == '1') p++;
            if (strcmp(p, want) == 0) {
                printf("OK step=%llu syms=%zu stripped=%zu\n", (unsigned long long)step, nsym, strlen(p));
                return 0;
            }
            printf("MISMATCH step=%llu got_len=%zu want_len=%ld\n", (unsigned long long)step, strlen(p), wlen);
            return 1;
        }
        q = tr.nq;
    }
    printf("LIMIT step=%llu\n", (unsigned long long)max_steps);
    return 1;
}
"""

SIM_BIN_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

typedef struct { uint8_t w; int8_t d; int16_t nq; } Tr;

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    FILE *f = fopen(argv[1], "r");
    if (!f) return 2;
    int Q;
    if (fscanf(f, "%d", &Q) != 1) return 2;
    Tr *T = calloc((size_t)Q * 2, sizeof(Tr));
    for (int q = 0; q < Q; q++)
        for (int s = 0; s < 2; s++) {
            int w, d, nq;
            if (fscanf(f, "%d %d %d", &w, &d, &nq) != 3) return 2;
            T[q * 2 + s] = (Tr){(uint8_t)w, (int8_t)d, (int16_t)nq};
        }
    fclose(f);
    uint64_t max_steps = (argc >= 3) ? strtoull(argv[2], NULL, 10) : 350000000ULL;
    size_t cap = 1 << 22;
    uint8_t *tape = calloc(cap, 1);
    size_t h = cap / 2, lo = h, hi = h;
    int q = 0;
    uint64_t ones = 0;
    for (uint64_t step = 1; step <= max_steps; step++) {
        uint8_t cur = tape[h];
        Tr tr = T[q * 2 + cur];
        if (tr.nq == -99) {
            printf("UNDEF step=%llu q=%d s=%d\n", (unsigned long long)step, q, cur);
            return 1;
        }
        if (tr.w != cur) {
            tape[h] = tr.w;
            ones += tr.w ? 1 : -1;
        }
        h += tr.d;
        if (h < lo) lo = h;
        if (h > hi) hi = h;
        if (h < 16 || h >= cap - 16) { printf("OOB\n"); return 1; }
        if (tr.nq == -1) {
            printf("HALT step=%llu ones=%llu span=%zu\n", (unsigned long long)step, (unsigned long long)ones, hi - lo + 1);
            return 0;
        }
        q = tr.nq;
    }
    printf("LIMIT step=%llu ones=%llu\n", (unsigned long long)max_steps, (unsigned long long)ones);
    return 1;
}
"""


# ---------------------------------------------------------------------------
# Delta_2 Combinator Compiler, CSE, and Universal BLC Interpreter U_BLC_K
# ---------------------------------------------------------------------------

def lam(v, body):
    return ("L", v, body)


def ap(*xs):
    r = xs[0]
    for x in xs[1:]:
        r = ("A", r, x)
    return r


def vr(v):
    return ("V", v)


def C(x: CTerm):
    return ("C", x)


def b_if(b_var, on0, on1):
    return ap(C(C_D), b_var, on0, on1)


def Y_fast(f_e):
    return ap(C(M_c), ap(C(C_S), ap(C(C_K), f_e), C(M_c)))


def mk_K(x: CTerm) -> CTerm:
    return C_KI if x == C_I else CAppC(C_K, x)


def mk_S(a: CTerm, b: CTerm) -> CTerm:
    if a == C_K:
        return C_I
    if a == C_KI or a == CAppC(C_K, C_I):
        return b
    if isinstance(a, CAppC) and a.fn == C_K and b == C_I:
        return a.arg
    if isinstance(a, CAppC) and a.fn == C_K and isinstance(b, CAppC) and b.fn == C_K:
        return mk_K(CAppC(a.arg, b.arg))
    if isinstance(a, CAppC) and a.fn == C_K and b == C_KI:
        return mk_K(CAppC(a.arg, C_I))
    if isinstance(a, CAppC) and a.fn == C_K and isinstance(a.arg, CAppC) and a.arg.fn == C_K:
        return a.arg
    if isinstance(a, CAppC) and a.fn == C_K and a.arg == C_KI:
        return C_KI
    if isinstance(a, CAppC) and isinstance(a.fn, CAppC) and a.fn.fn == C_S and a.fn.arg == CAppC(C_K, C_K):
        return a.arg
    return CAppC(CAppC(C_S, a), b)


@lru_cache(maxsize=None)
def _has(t: CTerm, i: int) -> bool:
    if isinstance(t, CComb):
        return False
    if isinstance(t, CVarC):
        return t.idx == i
    return _has(t.fn, i) or _has(t.arg, i)


@lru_cache(maxsize=None)
def _dec(t: CTerm) -> CTerm:
    if isinstance(t, CComb):
        return t
    if isinstance(t, CVarC):
        return CVarC(t.idx - 1)
    return CAppC(_dec(t.fn), _dec(t.arg))


def abs_ski(body: CTerm) -> CTerm:
    if not _has(body, 0):
        return mk_K(_dec(body))
    if body == CVarC(0):
        return C_I
    assert isinstance(body, CAppC)
    f, g = body.fn, body.arg
    if not _has(f, 0) and g == CVarC(0):
        return _dec(f)
    if isinstance(f, CAppC) and not _has(f.fn, 0) and f.arg == CVarC(0):
        return mk_S(_dec(f.fn), abs_ski(g))
    if isinstance(g, CAppC) and not _has(g.fn, 0) and g.arg == CVarC(0):
        return mk_S(abs_ski(f), _dec(g.fn))
    return mk_S(abs_ski(f), abs_ski(g))


def u_to_ski(u: UTerm) -> CTerm:
    if isinstance(u, UVar):
        return CVarC(u.idx)
    if isinstance(u, UApp):
        return CAppC(u_to_ski(u.fn), u_to_ski(u.arg))
    assert isinstance(u, UAbs)
    if isinstance(u.body, UAbs) and u.body.body == UVar(1):
        return C_K
    if isinstance(u.body, UAbs) and u.body.body == UVar(0):
        return C_KI
    return abs_ski(u_to_ski(u.body))


@lru_cache(maxsize=None)
def d2_cost(t: CTerm) -> int:
    if isinstance(t, CComb):
        return {"S": 11, "K": 3, "I": 9, "KI": 7, "0": 1}[t.name]
    if isinstance(t, CVarC):
        return 1
    assert isinstance(t, CAppC)
    if t == CAppC(C_K, C_I) or t == CAppC(C_S, C_K):
        return 7
    if t == CAppC(CAppC(C_S, C_K), C_K):
        return 9
    if isinstance(t.fn, CComb) and t.fn.name == "S":
        return 4 + d2_cost(t.arg)
    if isinstance(t.fn, CAppC) and isinstance(t.fn.fn, CComb) and t.fn.fn.name == "S":
        if t.fn.arg == C_K:
            return 9
        return 5 + d2_cost(t.fn.arg) + d2_cost(t.arg)
    return 1 + d2_cost(t.fn) + d2_cost(t.arg)


def sk_to_d2(t: CTerm) -> CTerm:
    if isinstance(t, CComb):
        return {"S": S_D, "K": K_D, "I": I_D, "KI": KI_D, "0": D_C}[t.name]
    if isinstance(t, CVarC):
        return t
    assert isinstance(t, CAppC)
    if t == CAppC(C_K, C_I) or t == CAppC(C_S, C_K):
        return KI_D
    if t == CAppC(CAppC(C_S, C_K), C_K):
        return I_D
    if isinstance(t.fn, CComb) and t.fn.name == "S":
        return d_s1(sk_to_d2(t.arg))
    if isinstance(t.fn, CAppC) and isinstance(t.fn.fn, CComb) and t.fn.fn.name == "S":
        if t.fn.arg == C_K:
            return I_D
        return CAppC(d_s1(sk_to_d2(t.fn.arg)), sk_to_d2(t.arg))
    return CAppC(sk_to_d2(t.fn), sk_to_d2(t.arg))


@lru_cache(maxsize=None)
def abs_ski_opt(body: CTerm) -> CTerm:
    if not _has(body, 0):
        return mk_K(_dec(body))
    if body == CVarC(0):
        return C_I
    assert isinstance(body, CAppC)
    f, g = body.fn, body.arg
    if not _has(f, 0) and g == CVarC(0):
        return _dec(f)
    cands = []
    if isinstance(f, CAppC) and not _has(f.fn, 0) and f.arg == CVarC(0):
        cands.append(mk_S(_dec(f.fn), abs_ski_opt(g)))
    if isinstance(g, CAppC) and not _has(g.fn, 0) and g.arg == CVarC(0):
        cands.append(mk_S(abs_ski_opt(f), _dec(g.fn)))
    cands.append(mk_S(abs_ski_opt(f), abs_ski_opt(g)))
    if f == C_S:
        if g == CVarC(0):
            cands.append(mk_S(mk_K(C_D), C_D))
        else:
            cands.append(mk_S(mk_K(C_D), mk_S(mk_K(C_D), abs_ski_opt(g))))
    if isinstance(f, CAppC) and f.fn == C_S and _has(f.arg, 0):
        cands.append(mk_S(abs_ski_opt(CAppC(C_D, CAppC(C_D, f.arg))), abs_ski_opt(g)))
    return min(cands, key=d2_cost)


def compile_d2(e, env=()) -> CTerm:
    tag = e[0]
    if tag == "C":
        return e[1]
    if tag == "V":
        return CVarC(env.index(e[1]))
    if tag == "A":
        return CAppC(compile_d2(e[1], env), compile_d2(e[2], env))
    if tag == "L":
        return abs_ski_opt(compile_d2(e[2], (e[1],) + env))
    raise ValueError(e)


@lru_cache(maxsize=None)
def is_closed(t: CTerm) -> bool:
    if isinstance(t, CComb):
        return True
    if isinstance(t, CVarC):
        return False
    return is_closed(t.fn) and is_closed(t.arg)


def replace_sub(t: CTerm, target: CTerm, var: CTerm) -> tuple[CTerm, int]:
    if t == target:
        return var, 1
    if isinstance(t, (CComb, CVarC)):
        return t, 0
    f, cf = replace_sub(t.fn, target, var)
    a, ca = replace_sub(t.arg, target, var)
    if cf == 0 and ca == 0:
        return t, 0
    return CAppC(f, a), cf + ca


def try_lca_cse(root: CTerm, sub: CTerm) -> tuple[int, CTerm]:
    def walk(node: CTerm) -> tuple[int, CTerm, int]:
        if node == sub:
            return 1, node, 0
        if isinstance(node, (CComb, CVarC)):
            return 0, node, 0
        cf, nf, gf = walk(node.fn)
        ca, na, ga = walk(node.arg)
        tot = cf + ca
        if gf >= ga and gf > 0:
            bg, bn = gf, CAppC(nf, node.arg)
        elif ga > 0:
            bg, bn = ga, CAppC(node.fn, na)
        else:
            bg, bn = 0, node
        if cf > 0 and ca > 0:
            rep, _ = replace_sub(node, sub, CVarC(0))
            cand = CAppC(abs_ski_opt(rep), sub)
            g = d2_cost(node) - d2_cost(cand)
            if g > bg:
                bg, bn = g, cand
        return tot, bn, bg

    _, new_root, gain = walk(root)
    return gain, new_root


def cse_d2_fast(root: CTerm, min_cost: int = 7, max_rounds: int = 30) -> CTerm:
    cur = root
    for _ in range(max_rounds):
        cnt = Counter()

        def collect(t: CTerm):
            if is_closed(t):
                cnt[t] += 1
            if isinstance(t, CAppC):
                collect(t.fn)
                collect(t.arg)

        collect(cur)
        cands = [((c - 1) * d2_cost(sub), sub) for sub, c in cnt.items() if c >= 2 and d2_cost(sub) >= min_cost]
        cands.sort(key=lambda x: -x[0])
        best_g, best_t = 0, cur
        for _, sub in cands[:35]:
            g, nt = try_lca_cse(cur, sub)
            if g > best_g:
                best_g, best_t = g, nt
        if best_g <= 0:
            break
        cur = best_t
    return cur


def build_u_blc_k() -> CTerm:
    mk_ka = compile_d2(lam("b", lam("e", lam("x", ap(vr("b"), lam("f", ap(vr("f"), vr("x"), vr("e"))))))))
    v0_ka = compile_d2(lam("e", ap(vr("e"), C(C_K))))
    vs_ka = compile_d2(lam("a", lam("e", ap(vr("e"), ap(C(C_K), vr("a"))))))
    vl_Yc = compile_d2(Y_fast(lam("v", lam("f", lam("b",
        b_if(vr("b"), ap(vr("f"), C(v0_ka)), ap(vr("v"), lam("a", ap(vr("f"), ap(C(vs_ka), vr("a")))))))))))
    br0_std = lam("b2", ap(vr("r"), b_if(vr("b2"),
        lam("body", ap(vr("k"), ap(C(mk_ka), vr("body")))),
        lam("f", ap(vr("r"), lam("a", ap(vr("k"), ap(C(C_S), vr("f"), vr("a")))))))))
    p_ublc = lam("r", lam("k", lam("b", b_if(vr("b"), br0_std, ap(C(vl_Yc), vr("k"))))))
    top_ublc_K = ap(Y_fast(p_ublc), C(C_K))
    return sk_to_d2(cse_d2_fast(compile_d2(top_ublc_K)))


def target_d2_delta_interp(interp_d2_stripped: str, payload_bits: str) -> str:
    return interp_d2_stripped + "".join("0" if ch == "0" else "10100" for ch in payload_bits)


def align_blc_tight(blc: str, mod: int, extra_trail: int = 3) -> str:
    need = (-len(blc) - extra_trail) % mod
    if need == 0:
        return blc
    wraps = [
        (6, lambda s: "010010" + s),
        (8, lambda s: "0100" + s + "0010"),
        (10, lambda s: "0100" + s + "000010"),
        (11, lambda s: "0100" + s + "0000110"),
    ]
    best = {0: blc}
    for _ in range(3):
        for add, s in list(best.items()):
            for d, fn in wraps:
                na = add + d
                if na <= 28 and na not in best:
                    best[na] = fn(s)
    cands = [(add, s) for add, s in best.items() if add % mod == need]
    cands.sort(key=lambda x: x[0])
    return cands[0][1]


# ---------------------------------------------------------------------------
# Mechanically Typed System F_omega, System F_4, and CoC Championship Terms
# ---------------------------------------------------------------------------

def _cnat(n: int) -> sfw.Term:
    A = TVar("a")
    body: sfw.Term = Var("x")
    for _ in range(n):
        body = App(Var("f"), body)
    return tlam("a", Lam("f", arr(A, A), Lam("x", A, body)))


def close16(fn_tm: sfw.Term) -> sfw.Term:
    A = TVar("a")
    Nat = forall("a", arr(arr(A, A), A, A))
    t_v = Var("t")
    t2 = tlam("a", App(tapp(t_v, arr(A, A)), tapp(t_v, A)))
    t3 = tlam("a", App(tapp(t2, arr(A, A)), tapp(t_v, A)))
    return App(Lam("t", Nat, app(tapp(t3, Nat), fn_tm, t_v)), _cnat(2))


def build_slim_om_w():
    A, B, R, Ops, A_tc = TVar("a"), TVar("B"), TVar("R"), TVar("Ops"), TVar("A")
    Nat = forall("a", arr(arr(A, A), A, A))
    LimN = lambda Y: arr(arr(Nat, Y, Y), Y, Y)
    Pair = lambda U, V: forall("R", arr(arr(U, V, R), R))
    P_nat = forall("a", arr(LimN(A), A, A))
    TreeN = tabs("Ops", forall("B", arr(TApp(Ops, B), B, B)), K_1)
    CommN = tabs("Ops", forall("A", arr(forall("B", arr(TApp(A_tc, B), TApp(Ops, B))), TApp(Ops, TApp(TreeN, A_tc))), K_1), K_1)
    GetLim = tabs("Ops", forall("B", arr(TApp(Ops, B), LimN(B))), K_1)
    O_ty = TApp(TreeN, Ops)
    BoxN = forall("R", arr(forall("Ops", arr(O_ty, arr(O_ty, P_nat), TApp(CommN, Ops), TApp(GetLim, Ops), R), K_1), R))
    AddSup = tabs("Ops", tabs("B", Pair(TApp(Ops, B), arr(arr(O_ty, B), B)), STAR), K_1)
    Ops0 = tabs("B", LimN(B), STAR)
    O0 = TApp(TreeN, Ops0)
    z0 = tlam("B", Lam("L", LimN(B), App(Var("L"), Lam("_", Nat, Lam("x", B, Var("x"))))))
    ev0 = Lam("t", O0, Var("t"))
    gl0 = tlam("B", Lam("L", LimN(B), Var("L")))
    T_A = TApp(TreeN, A_tc)
    comm0 = tlam("A", Lam("get", forall("B", arr(TApp(A_tc, B), LimN(B))),
                Lam("H", arr(Nat, T_A, T_A), Lam("q", T_A,
                    tlam("B", Lam("a", TApp(A_tc, B),
                        App(App(tapp(Var("get"), B), Var("a")),
                            Lam("m", Nat,
                                App(tapp(app(tapp(Var("m"), T_A), App(Var("H"), Var("m")), Var("q")), B),
                                    Var("a"))))))))), K_1)
    base_box = tlam("R", Lam("k", forall("Ops", arr(O_ty, arr(O_ty, P_nat), TApp(CommN, Ops), TApp(GetLim, Ops), R), K_1),
                   app(tapp(Var("k"), Ops0), z0, ev0, comm0, gl0)))
    Ops_next = TApp(AddSup, Ops)
    O_next = TApp(TreeN, Ops_next)
    om_O = tlam("B", Lam("p", TApp(Ops_next, B), Lam("x", B,
               App(tapp(Var("p"), B),
                   Lam("ops", TApp(Ops, B), Lam("D", arr(arr(O_ty, B), B),
                       App(Var("D"), Lam("o", O_ty, app(tapp(Var("o"), B), Var("ops"), Var("x"))))))))))
    alg_O = App(tapp(Var("comm"), Ops), tlam("B", Lam("ops", TApp(Ops, B), Var("ops"))))
    lO_expr = App(tapp(Var("gl"), O_ty), alg_O)
    D_fix_O = Lam("f", arr(O_ty, O_ty), app(lO_expr, Lam("_", Nat, Var("f")), Var("z")))
    pair_alg = tlam("R", Lam("kp", arr(TApp(Ops, O_ty), arr(arr(O_ty, O_ty), O_ty), R), app(Var("kp"), alg_O, D_fix_O)))
    eval_next = Lam("q", O_next, App(Var("ev"), app(tapp(Var("q"), O_ty), pair_alg, Var("z"))))
    fst_get = tlam("B", Lam("a", TApp(A_tc, B),
                  App(tapp(App(tapp(Var("get"), B), Var("a")), TApp(Ops, B)),
                      Lam("ops", TApp(Ops, B), Lam("_", arr(arr(O_ty, B), B), Var("ops"))))))
    snd_comm = Lam("H", arr(O_ty, T_A),
                   tlam("B", Lam("a", TApp(A_tc, B), Lam("x", B,
                       App(tapp(App(tapp(Var("get"), B), Var("a")), B),
                           Lam("_", TApp(Ops, B), Lam("D", arr(arr(O_ty, B), B),
                               App(Var("D"), Lam("o", O_ty, app(tapp(App(Var("H"), Var("o")), B), Var("a"), Var("x")))))))))))
    comm_next = tlam("A", Lam("get", forall("B", arr(TApp(A_tc, B), TApp(Ops_next, B))),
                    tlam("R", Lam("kp", arr(TApp(Ops, T_A), arr(arr(O_ty, T_A), T_A), R),
                        app(Var("kp"), App(tapp(Var("comm"), A_tc), fst_get), snd_comm)))), K_1)
    gl_next = tlam("B", Lam("p", TApp(Ops_next, B),
                  App(tapp(Var("p"), LimN(B)),
                      Lam("ops", TApp(Ops, B), Lam("_", arr(arr(O_ty, B), B), App(tapp(Var("gl"), B), Var("ops")))))))
    next_box = Lam("bx", BoxN,
                   App(tapp(Var("bx"), BoxN),
                       tlam("Ops", Lam("z", O_ty, Lam("ev", arr(O_ty, P_nat), Lam("comm", TApp(CommN, Ops), Lam("gl", TApp(GetLim, Ops),
                           tlam("R", Lam("k", forall("Ops", arr(O_ty, arr(O_ty, P_nat), TApp(CommN, Ops), TApp(GetLim, Ops), R), K_1),
                               app(tapp(Var("k"), Ops_next), om_O, eval_next, comm_next, gl_next))))))), K_1)))
    run_box_k = tlam("Ops", Lam("z", O_ty, Lam("ev", arr(O_ty, P_nat), Lam("_c", TApp(CommN, Ops), Lam("_g", TApp(GetLim, Ops),
                     App(Var("ev"), Var("z")))))), K_1)
    run_box = Lam("bx", BoxN, App(tapp(Var("bx"), P_nat), run_box_k))
    m_pow_m = tlam("a", App(tapp(Var("m"), arr(A, A)), tapp(Var("m"), A)))
    L0 = Lam("h", arr(Nat, Nat, Nat), Lam("m", Nat, app(tapp(Var("m"), Nat), App(Var("h"), Var("m")), m_pow_m)))
    SUCC_F = Lam("n", Nat, tlam("a", Lam("f", arr(A, A), Lam("x", A, App(Var("f"), app(tapp(Var("n"), A), Var("f"), Var("x")))))))
    L0_succ = Lam("h", arr(Nat, Nat, Nat), Lam("m", Nat, app(tapp(Var("m"), Nat), App(Var("h"), Var("m")), App(SUCC_F, Var("m")))))
    F_slim_Om_w = Lam("n", Nat, app(tapp(App(tapp(app(tapp(Var("n"), BoxN), next_box, base_box), P_nat), run_box_k), Nat), L0, Var("n")))
    probe_k1 = app(tapp(App(run_box, App(next_box, base_box)), Nat), L0_succ, _cnat(1))
    return F_slim_Om_w, probe_k1


def build_championship_terms():
    A, B, R = TVar("a"), TVar("B"), TVar("R")
    Ops, A_tc, X, M_v = TVar("Ops"), TVar("A"), TVar("X"), TVar("M")
    Nat = forall("a", arr(arr(A, A), A, A))
    LimN = lambda Y: arr(arr(Nat, Y, Y), Y, Y)
    Pair = lambda U, V: forall("R", arr(arr(U, V, R), R))
    P_nat = forall("a", arr(LimN(A), A, A))

    m_pow_m = tlam("a", App(tapp(Var("m"), arr(A, A)), tapp(Var("m"), A)))
    L0 = Lam("h", arr(Nat, Nat, Nat), Lam("m", Nat, app(tapp(Var("m"), Nat), App(Var("h"), Var("m")), m_pow_m)))

    TreeN = tabs("Ops", forall("B", arr(LimN(B), TApp(Ops, B), B, B)), K_1)
    CommN = tabs("Ops", forall("A", arr(forall("B", arr(TApp(A_tc, B), TApp(Ops, B))),
                                        TApp(Ops, forall("B", arr(LimN(B), TApp(A_tc, B), B, B)))), K_1), K_1)
    O_ty = TApp(TreeN, Ops)
    BoxN = forall("R", arr(forall("Ops", arr(O_ty, arr(O_ty, P_nat), TApp(CommN, Ops), R), K_1), R))
    AddSup = tabs("Ops", tabs("B", Pair(TApp(Ops, B), arr(arr(O_ty, B), B)), STAR), K_1)
    Ops_next = TApp(AddSup, Ops)
    O_next = TApp(TreeN, Ops_next)
    T_A = forall("B", arr(LimN(B), TApp(A_tc, B), B, B))

    Unit = forall("R", arr(R, R))
    u_val = tlam("R", Lam("x", R, Var("x")))
    Ops0 = tabs("B", Unit, STAR)
    O0 = TApp(TreeN, Ops0)

    L_P = Lam("H", arr(Nat, P_nat, P_nat), Lam("q", P_nat,
              tlam("a", Lam("L", LimN(A),
                  App(Var("L"), Lam("m", Nat,
                      App(tapp(app(tapp(Var("m"), P_nat), App(Var("H"), Var("m")), Var("q")), A), Var("L"))))))))
    z0_P = tlam("a", Lam("L", LimN(A), Lam("x", A, Var("x"))))
    z0_box = tlam("B", Lam("L", LimN(B), Lam("_", Unit, App(Var("L"), Lam("_", Nat, Lam("x", B, Var("x")))))))
    comm0 = tlam("A", Lam("get", forall("B", arr(TApp(A_tc, B), TApp(Ops0, B))), u_val), K_1)
    eval0 = Lam("t", O0, tlam("a", Lam("L", LimN(A), app(tapp(Var("t"), A), Var("L"), u_val))))
    base_box = tlam("R", Lam("k", forall("Ops", arr(O_ty, arr(O_ty, P_nat), TApp(CommN, Ops), R), K_1),
                   app(tapp(Var("k"), Ops0), z0_box, eval0, comm0)))

    lim_O = Lam("H", arr(Nat, O_ty, O_ty), Lam("q", O_ty,
                tlam("B", Lam("L", LimN(B), Lam("ops", TApp(Ops, B),
                    App(Var("L"), Lam("m", Nat,
                        app(tapp(app(tapp(Var("m"), O_ty), App(Var("H"), Var("m")), Var("q")), B), Var("L"), Var("ops")))))))))
    om_O = tlam("B", Lam("L", LimN(B), Lam("p", TApp(Ops_next, B), Lam("x", B,
               App(tapp(Var("p"), B),
                   Lam("ops", TApp(Ops, B), Lam("D", arr(arr(O_ty, B), B),
                       App(Var("D"), Lam("o", O_ty, app(tapp(Var("o"), B), Var("L"), Var("ops"), Var("x")))))))))))
    alg_O = App(tapp(Var("comm"), Ops), tlam("B", Lam("ops", TApp(Ops, B), Var("ops"))))
    D_fix_O = Lam("f", arr(O_ty, O_ty), app(Var("lO"), Lam("_", Nat, Var("f")), Var("z")))
    pair_alg = tlam("R", Lam("kp", arr(TApp(Ops, O_ty), arr(arr(O_ty, O_ty), O_ty), R), app(Var("kp"), alg_O, D_fix_O)))
    eval_next = Lam("q", O_next, App(Var("ev"), app(tapp(Var("q"), O_ty), Var("lO"), pair_alg, Var("z"))))
    fst_g = tlam("B", Lam("a", TApp(A_tc, B),
                App(tapp(App(tapp(Var("get"), B), Var("a")), TApp(Ops, B)),
                    Lam("ops", TApp(Ops, B), Lam("_", arr(arr(O_ty, B), B), Var("ops"))))))
    snd_g = Lam("H", arr(O_ty, T_A),
                tlam("B", Lam("L", LimN(B), Lam("a", TApp(A_tc, B), Lam("x", B,
                    App(tapp(App(tapp(Var("get"), B), Var("a")), B),
                        Lam("_", TApp(Ops, B), Lam("D", arr(arr(O_ty, B), B),
                            App(Var("D"), Lam("o", O_ty, app(tapp(App(Var("H"), Var("o")), B), Var("L"), Var("a"), Var("x"))))))))))))
    comm_next = tlam("A", Lam("get", forall("B", arr(TApp(A_tc, B), TApp(Ops_next, B))),
                    tlam("R", Lam("kp", arr(TApp(Ops, T_A), arr(arr(O_ty, T_A), T_A), R),
                        app(Var("kp"), App(tapp(Var("comm"), A_tc), fst_g), snd_g)))), K_1)
    next_box = Lam("bx", BoxN,
                   App(tapp(Var("bx"), BoxN),
                       tlam("Ops", Lam("z", O_ty, Lam("ev", arr(O_ty, P_nat), Lam("comm", TApp(CommN, Ops),
                           App(Lam("lO", LimN(O_ty),
                                   tlam("R", Lam("k", forall("Ops", arr(O_ty, arr(O_ty, P_nat), TApp(CommN, Ops), R), K_1),
                                       app(tapp(Var("k"), Ops_next), om_O, eval_next, comm_next)))),
                               lim_O)))), K_1)))
    run_box_k = tlam("Ops", Lam("z", O_ty, Lam("ev", arr(O_ty, P_nat), Lam("_", TApp(CommN, Ops), App(Var("ev"), Var("z"))))), K_1)
    run_box = Lam("bx", BoxN, App(tapp(Var("bx"), P_nat), run_box_k))

    OpsB = tabs("B", arr(arr(BoxN, B), B), STAR)
    OB = TApp(TreeN, OpsB)
    commB = tlam("A", Lam("get", forall("B", arr(TApp(A_tc, B), TApp(OpsB, B))),
                Lam("f", arr(BoxN, T_A),
                    tlam("B", Lam("L", LimN(B), Lam("a", TApp(A_tc, B), Lam("x", B,
                        App(App(tapp(Var("get"), B), Var("a")),
                            Lam("bx", BoxN, app(tapp(App(Var("f"), Var("bx")), B), Var("L"), Var("a"), Var("x")))))))))), K_1)
    omegaB = tlam("B", Lam("L", LimN(B), Lam("D", arr(arr(BoxN, B), B), Lam("x", B,
                 App(Var("D"), Lam("bx", BoxN, app(tapp(App(Var("rb"), Var("bx")), B), Var("L"), Var("x"))))))))
    D_B = Lam("f", arr(BoxN, P_nat),
              app(Var("LP"),
                  Lam("m", Nat,
                      App(tapp(App(Var("f"),
                                   app(tapp(Var("m"), BoxN),
                                       Lam("b", BoxN, App(Var("nb"), app(Var("H"), Var("m"), Var("b")))),
                                       Var("q"))),
                               P_nat),
                          Var("LP"))),
                  z0_P))
    evalB = Lam("t", OB, app(tapp(Var("t"), P_nat), Var("LP"), D_B, z0_P))
    lim_Box = Lam("H", arr(Nat, BoxN, BoxN), Lam("q", BoxN,
                  tlam("R", Lam("k", forall("Ops", arr(O_ty, arr(O_ty, P_nat), TApp(CommN, Ops), R), K_1),
                      app(tapp(Var("k"), OpsB), omegaB, evalB, commB)))))

    super_step = Lam("b", BoxN, app(tapp(App(Var("rb"), Var("b")), BoxN), Var("lB"), Var("b")))
    L_BoxBox = Lam("H", arr(Nat, arr(BoxN, BoxN), arr(BoxN, BoxN)),
                   Lam("F", arr(BoxN, BoxN),
                       Lam("b", BoxN,
                           app(Var("lB"),
                               Lam("m", Nat, Lam("c", BoxN,
                                   app(tapp(Var("m"), arr(BoxN, BoxN)), App(Var("H"), Var("m")), Var("F"), Var("c")))),
                               Var("b")))))
    hyper_step = Lam("b", BoxN, app(tapp(App(Var("rb"), Var("b")), arr(BoxN, BoxN)), L_BoxBox, super_step, Var("b")))

    LimBox = forall("R", arr(forall("X", arr(LimN(X), X, arr(X, BoxN), R)), R))
    L_arr_X = Lam("H", arr(Nat, arr(X, X), arr(X, X)),
                  Lam("F", arr(X, X),
                      Lam("x", X,
                          app(Var("LX"),
                              Lam("m", Nat, Lam("c", X,
                                  app(tapp(Var("m"), arr(X, X)), App(Var("H"), Var("m")), Var("F"), Var("c")))),
                              Var("x")))))
    lift_limbox = Lam("lb", LimBox,
                      App(tapp(Var("lb"), LimBox),
                          tlam("X",
                              Lam("LX", LimN(X), Lam("x0", X, Lam("ev", arr(X, BoxN),
                                  tlam("R", Lam("k", forall("X", arr(LimN(X), X, arr(X, BoxN), R)),
                                      app(tapp(Var("k"), arr(X, X)),
                                          L_arr_X,
                                          Lam("x", X, app(tapp(App(Var("rb"), App(Var("ev"), Var("x"))), X), Var("LX"), Var("x"))),
                                          Lam("F", arr(X, X), App(Var("ev"), App(Var("F"), Var("x0")))))))))))))
    run_limbox_k_slim = tlam("X", Lam("_L", LimN(X), Lam("x0", X, Lam("ev", arr(X, BoxN), App(Var("rb"), App(Var("ev"), Var("x0")))))))
    base_limbox_of = lambda b_tm: tlam("R", Lam("k", forall("X", arr(LimN(X), X, arr(X, BoxN), R)),
                         app(tapp(Var("k"), BoxN), Var("lB"), b_tm, Lam("b", BoxN, Var("b")))))

    F_limbox = app(
        Lam("LP", LimN(P_nat),
            Lam("rb", arr(BoxN, P_nat),
                Lam("nb", arr(BoxN, BoxN),
                    App(Lam("lB", LimN(BoxN),
                            Lam("n", Nat,
                                app(tapp(App(tapp(app(tapp(Var("n"), LimBox), lift_limbox,
                                                      base_limbox_of(app(tapp(Var("n"), BoxN), Var("nb"), base_box))),
                                                  P_nat), run_limbox_k_slim),
                                         Nat), L0, Var("n")))),
                        lim_Box)))),
        L_P, run_box, next_box)

    limT_poly = tlam("Ops", lim_O, K_1)
    limT_ty = forall("Ops", LimN(O_ty), K_1)
    omT_poly = tlam("Ops", om_O, K_1)
    omT_ty = forall("Ops", O_next, K_1)
    commStep_poly = tlam("Ops", Lam("comm", TApp(CommN, Ops), comm_next), K_1)
    commStep_ty = forall("Ops", arr(TApp(CommN, Ops), TApp(CommN, Ops_next)), K_1)
    colStep_poly = tlam("Ops", Lam("z", O_ty, Lam("comm", TApp(CommN, Ops), Lam("q", O_next,
        App(Lam("lO", LimN(O_ty),
                app(tapp(Var("q"), O_ty), Var("lO"),
                    tlam("R", Lam("kp", arr(TApp(Ops, O_ty), arr(arr(O_ty, O_ty), O_ty), R),
                        app(Var("kp"),
                            App(tapp(Var("comm"), Ops), tlam("B", Lam("ops", TApp(Ops, B), Var("ops")))),
                            Lam("f", arr(O_ty, O_ty), app(Var("lO"), Lam("_", Nat, Var("f")), Var("z")))))),
                    Var("z"))),
            tapp(Var("lT"), Ops))))), K_1)
    colStep_ty = forall("Ops", arr(O_ty, TApp(CommN, Ops), O_next, O_ty), K_1)
    z0_poly = tlam("Ops", tlam("B", Lam("L", LimN(B), Lam("_", TApp(Ops, B),
                  App(Var("L"), Lam("_", Nat, Lam("x", B, Var("x"))))))), K_1)
    z0_poly_ty = forall("Ops", O_ty, K_1)

    base_box_z = tlam("R", Lam("k", forall("Ops", arr(O_ty, arr(O_ty, P_nat), TApp(CommN, Ops), R), K_1),
                     app(tapp(Var("k"), Ops0), tapp(Var("zT"), Ops0), eval0, comm0)))
    next_box_sh = Lam("bx", BoxN,
                      App(tapp(Var("bx"), BoxN),
                          tlam("Ops", Lam("z", O_ty, Lam("ev", arr(O_ty, P_nat), Lam("comm", TApp(CommN, Ops),
                              tlam("R", Lam("k", forall("Ops", arr(O_ty, arr(O_ty, P_nat), TApp(CommN, Ops), R), K_1),
                                  app(tapp(Var("k"), Ops_next),
                                      tapp(Var("oT"), Ops),
                                      Lam("q", O_next, App(Var("ev"), app(tapp(Var("kS"), Ops), Var("z"), Var("comm"), Var("q")))),
                                      App(tapp(Var("cS"), Ops), Var("comm")))))))), K_1)))

    M_alg = tabs("M", forall("Ops", arr(O_ty, TApp(CommN, Ops), TApp(TreeN, TApp(M_v, Ops)), O_ty), K_1), K_2)
    M_comm = tabs("M", forall("Ops", arr(TApp(CommN, Ops), TApp(CommN, TApp(M_v, Ops))), K_1), K_2)
    MetaBox = forall("R", arr(forall("M", arr(TApp(M_alg, M_v), TApp(M_comm, M_v), BoxN, R), K_2), R))
    M0 = tabs("Ops", Ops, K_1)
    malg0 = tlam("Ops", Lam("z", O_ty, Lam("comm", TApp(CommN, Ops), Lam("t", O_ty, Var("t")))), K_1)
    mcomm0 = tlam("Ops", Lam("comm", TApp(CommN, Ops), Var("comm")), K_1)
    base_meta_z = tlam("R", Lam("k", forall("M", arr(TApp(M_alg, M_v), TApp(M_comm, M_v), BoxN, R), K_2),
                      app(tapp(Var("k"), M0), malg0, mcomm0, base_box_z)))
    M_next = tabs("Ops", TApp(AddSup, TApp(M_v, Ops)), K_1)
    MO_next = TApp(TreeN, TApp(AddSup, TApp(M_v, Ops)))
    comm_MO = App(tapp(Var("mc"), Ops), Var("comm"))
    malg_next_z = tlam("Ops", Lam("z", O_ty, Lam("comm", TApp(CommN, Ops), Lam("q", MO_next,
                      app(tapp(Var("ma"), Ops), Var("z"), Var("comm"),
                          app(tapp(Var("kS"), TApp(M_v, Ops)), tapp(Var("zT"), TApp(M_v, Ops)), comm_MO, Var("q")))))), K_1)
    mcomm_next = tlam("Ops", Lam("comm", TApp(CommN, Ops), App(tapp(Var("cS"), TApp(M_v, Ops)), comm_MO)), K_1)
    m_ord_p_z = App(eval0, app(tapp(malg_next_z, Ops0), tapp(Var("zT"), Ops0), comm0, tapp(Var("oT"), TApp(M_v, Ops0))))
    next_meta_z = Lam("mb", MetaBox,
                      App(tapp(Var("mb"), MetaBox),
                          tlam("M", Lam("ma", TApp(M_alg, M_v), Lam("mc", TApp(M_comm, M_v), Lam("bx", BoxN,
                              tlam("R", Lam("k", forall("M", arr(TApp(M_alg, M_v), TApp(M_comm, M_v), BoxN, R), K_2),
                                  app(tapp(Var("k"), M_next), malg_next_z, mcomm_next,
                                      app(tapp(m_ord_p_z, BoxN), Var("lB"), App(Var("hs"), App(Var("nb"), Var("bx")))))))))), K_2)))
    run_meta_k = tlam("M", Lam("_a", TApp(M_alg, M_v), Lam("_c", TApp(M_comm, M_v), Lam("bx", BoxN, App(Var("rb"), Var("bx"))))), K_2)

    F_meta_F4 = app(
        Lam("lT", limT_ty,
            Lam("oT", omT_ty,
                Lam("cS", commStep_ty,
                    Lam("zT", z0_poly_ty,
                        App(Lam("kS", colStep_ty,
                                app(Lam("LP", LimN(P_nat),
                                        Lam("rb", arr(BoxN, P_nat),
                                            Lam("nb", arr(BoxN, BoxN),
                                                App(Lam("lB", LimN(BoxN),
                                                        App(Lam("hs", arr(BoxN, BoxN),
                                                                Lam("n", Nat,
                                                                    app(tapp(App(tapp(app(tapp(Var("n"), MetaBox), next_meta_z, base_meta_z),
                                                                                      P_nat), run_meta_k),
                                                                             Nat), L0, Var("n")))),
                                                            hyper_step)),
                                                    lim_Box)))),
                                    L_P, run_box, next_box_sh)),
                            colStep_poly))))),
        limT_poly, omT_poly, commStep_poly, z0_poly)

    def wrap_coc_dep(fw_nat_tm: sfw.Term) -> CExpr:
        Nat_C, Eq_C, refl_C = sfw.build_coc_dependent_eq()
        ce = fw_term_to_coc(fw_nat_tm)
        m_v, n_v, r_v = CVar("m_coc"), CVar("n_coc"), CVar("r_coc")
        Eq_mm = CApp(CApp(CApp(Eq_C, Nat_C), m_v), m_v)
        Eq_nn = CApp(CApp(CApp(Eq_C, Nat_C), n_v), n_v)
        P_dep = CLam("n_coc", Nat_C, c_arr(Eq_nn, Nat_C))
        refl_m = CApp(CApp(refl_C, Nat_C), m_v)
        body = CApp(CLam("r_coc", Eq_mm, CApp(CApp(CApp(r_v, P_dep), CLam("_p", Eq_mm, m_v)), r_v)), refl_m)
        return CApp(CLam("m_coc", Nat_C, body), ce)

    F_slim_Om_w, slim_pk1 = build_slim_om_w()
    fw_terms = {
        "F_limbox_c16": close16(F_limbox),
        "F_meta_F4_c16": close16(F_meta_F4),
        "Slim_Om_w_probe0": App(F_slim_Om_w, _cnat(0)),
    }
    fn_probes = {
        "Slim_Om_w": F_slim_Om_w,
        "F_limbox": F_limbox,
        "F_meta_F4": F_meta_F4,
    }
    coc_terms = {
        "F_meta_CoC_c16": wrap_coc_dep(close16(F_meta_F4)),
        "F_meta_CoC_probe0": wrap_coc_dep(App(F_meta_F4, _cnat(0))),
    }
    return fw_terms, fn_probes, coc_terms, slim_pk1


# ---------------------------------------------------------------------------
# TM Parsing and Simulators
# ---------------------------------------------------------------------------

def parse_tbl(raw) -> list[list]:
    arr_raw = json.loads(raw) if isinstance(raw, str) else raw
    out = []
    for row in arr_raw:
        r = []
        for tr in row:
            w, d, nq = tr
            di = 1 if d in ("R", 1) else -1
            nqi = -1 if nq in ("Z", "HALT", -1, None) else int(nq)
            r.append((int(w), di, nqi))
        out.append(r)
    return out


def verify_eval_windows_py(ev: dict, eval_tbl: list[list]) -> int:
    ports = ev["ports"]
    cmap = ev["code_map"]
    checked = 0
    for w in ev["windows"]:
        q = ports[w["start"]]
        sym_bits = cmap[w["tape"]]
        tape = {0: int(sym_bits[0]), 1: int(sym_bits[1])}
        h = 0 if w["entry"] == "left" else 1
        max_t = w.get("within", ev["max_window_steps"])
        exited = False
        for _ in range(max_t):
            wb, d, nq = eval_tbl[q][tape.get(h, 0)]
            tape[h] = wb
            h += d
            q = nq
            if q == -1:
                assert w["out"] == "halt" and f"{tape[0]}{tape[1]}" == cmap[w["writes"]]
                exited = True
                break
            if h < 0 or h > 1:
                out_dir = "left" if h < 0 else "right"
                assert out_dir == w["out"] and f"{tape[0]}{tape[1]}" == cmap[w["writes"]]
                assert q == ports[w["end"]]
                exited = True
                break
        assert exited
        checked += 1
    return checked


def sim_py_to_entry(full_tbl, boot_states, eval_entry, dead_set, max_steps=300_000_000):
    tape: dict[int, int] = {}
    q, h = 0, 0
    for step in range(1, max_steps + 1):
        s = tape.get(h, 0)
        assert (q, s) not in dead_set, f"Dead slot {(q, s)} hit at step {step}"
        w, d, nq = full_tbl[q][s]
        if w:
            tape[h] = 1
        else:
            tape.pop(h, None)
        h += d
        q = nq
        if q >= boot_states:
            assert q == eval_entry and tape
            mn, mx = min(tape), max(tape)
            assert mn >= h
            end = mx + 1 + ((mx + 1 - h) & 1)
            syms = []
            for p in range(h, end, 2):
                pair = f"{tape.get(p, 0)}{tape.get(p + 1, 0)}"
                assert pair in ("11", "10")
                syms.append(C5_DEC[pair])
            full_s = "".join(syms)
            return step, full_s.lstrip("1")
    raise RuntimeError("sim_py_to_entry step limit exceeded")


def sim_py_to_halt(full_tbl, dead_set, max_steps=300_000_000):
    tape: dict[int, int] = {}
    q, h = 0, 0
    for step in range(1, max_steps + 1):
        s = tape.get(h, 0)
        assert (q, s) not in dead_set, f"Dead slot {(q, s)} hit at step {step}"
        w, d, nq = full_tbl[q][s]
        if w:
            tape[h] = 1
        else:
            tape.pop(h, None)
        h += d
        q = nq
        if q == -1:
            return step, len(tape)
    raise RuntimeError("sim_py_to_halt step limit exceeded")


def write_tm_with_dead_guards(path: Path, tbl: list[list], dead_set: set[tuple[int, int]]):
    lines = [f"{len(tbl)}\n"]
    for q, row in enumerate(tbl):
        parts = []
        for s, tr in enumerate(row):
            if (q, s) in dead_set:
                parts.append("-1 0 -99")
            else:
                parts.append(f"{tr[0]} {tr[1]} {tr[2]}")
        lines.append(" ".join(parts) + "\n")
    path.write_text("".join(lines))


def main():
    pure_all = "--pure-python-all" in sys.argv
    cc_bin = None if pure_all else (shutil.which("cc") or shutil.which("gcc"))

    # Check 1: 54-state evaluator contract and bit-for-bit embedding
    ev = json.loads((HERE / "delta2_eval_54.json").read_text())
    assert ev["states"] == 54
    assert ev["live_slots"] == 108 and ev["free_slots"] == 0 and len(ev["ports"]) == ev["macro_states"] == 22
    eval_tbl = parse_tbl(ev["table"])
    eval_start = ev["ports"][ev["start_port"]]
    assert eval_start == 16
    assert verify_eval_windows_py(ev, eval_tbl) == 73

    champs = json.loads((HERE / "champions.json").read_text())
    assert len(champs) == 4
    for rec in champs:
        B, Q = rec["boot_states"], rec["total_states"]
        assert Q == B + 54
        eval_entry = B + eval_start
        full_tbl = parse_tbl(rec["full_table"])
        assert len(full_tbl) == Q
        if rec["boot_mode"] != "direct":
            assert full_tbl[0][0] == (1, 1, 1)
        halts = [(q, s) for q, r in enumerate(full_tbl) for s, tr in enumerate(r) if tr[2] == -1]
        assert halts == [(B + 6, 0)]
        ext_hits = 0
        for q in range(B):
            for s in (0, 1):
                _, _, nq = full_tbl[q][s]
                if nq == eval_entry:
                    ext_hits += 1
                else:
                    assert 0 <= nq < B
        assert ext_hits >= 1
        for q in range(54):
            for s in (0, 1):
                et = eval_tbl[q][s]
                want_nq = -1 if et[2] == -1 else (B + et[2])
                assert full_tbl[B + q][s] == (et[0], et[1], want_nq)
    print("[PASS] Check 1: 73/73 evaluator macro windows and 4/4 total champion embeddings verified.")

    # Check 2: Dual mechanical type-checking (System F_omega + CoC PTS)
    A = TVar("a")
    Nat = forall("a", arr(arr(A, A), A, A))
    for bad in [
        Lam("x", Nat, App(Var("x"), Var("x"))),
        Lam("x", A, Var("x")),
        Lam("x", TApp(Nat, Nat), Var("x")),
    ]:
        try:
            typecheck_fw(bad)
            raise AssertionError("Expected TypeError")
        except TypeError:
            pass
    for bad_c in [
        C_BOX,
        CLam("x", C_BOX, CVar("x")),
        CLam("x", C_STAR, CApp(CVar("x"), CVar("x"))),
    ]:
        try:
            typecheck_coc(bad_c)
            raise AssertionError("Expected TypeError")
        except TypeError:
            pass

    fw_terms, fn_probes, coc_terms, slim_pk1 = build_championship_terms()
    for tm in fw_terms.values():
        typecheck_fw(tm)
        _, u_coc = typecheck_and_erase_coc(fw_term_to_coc(tm))
        assert erase_fw(tm) == u_coc
    for nm, ce in coc_terms.items():
        _, u_coc = typecheck_and_erase_coc(ce)
        if nm == "F_meta_CoC_probe0":
            assert decode_cnat(norm_lambda(u_coc)[0]) == 1
            assert eval_d2_cnat(sk_to_d2(u_to_ski(u_coc))) == 1
    for fn in fn_probes.values():
        p0 = App(fn, _cnat(0))
        typecheck_fw(p0)
        u0 = erase_fw(p0)
        assert decode_cnat(norm_lambda(u0)[0]) == 1
        assert eval_d2_cnat(sk_to_d2(u_to_ski(u0))) == 1
    typecheck_fw(slim_pk1)
    u_k1 = erase_fw(slim_pk1)
    assert decode_cnat(norm_lambda(u_k1)[0]) == 5
    assert eval_d2_cnat(sk_to_d2(u_to_ski(u_k1))) == 5
    print("[PASS] Check 2: Dual System F_omega + CoC PTS type checking, negative soundness tests, and probes verified.")

    # Check 3: Universal interpreter U_BLC_K semantics and bit-for-bit target payload synthesis
    u_blc_d2 = build_u_blc_k()
    u_blc_str = d2_polish(u_blc_d2).lstrip("1")
    assert len(u_blc_str) == 859

    pow_self = Lam("n", Nat, tlam("a", App(tapp(Var("n"), arr(A, A)), tapp(Var("n"), A))))
    u_ps2 = UApp(erase_fw(App(pow_self, _cnat(2))), UAbs(UVar(0)))
    u_sk1 = UApp(u_k1, UAbs(UVar(0)))
    for ut in (u_ps2, u_sk1):
        cur = u_blc_d2
        for ch in encode_blc(ut) + "000":
            cur = CAppC(cur, D_C if ch == "0" else DK_D)
        res, _ = reduce_d2_whnf(cur, max_steps=1_000_000)
        assert res == D_C

    u_map = {
        "BB359_LIMBOX_FW": erase_fw(fw_terms["F_limbox_c16"]),
        "BB381_METABOX_F4": erase_fw(fw_terms["F_meta_F4_c16"]),
        "BB385_METABOX_COC": typecheck_and_erase_coc(coc_terms["F_meta_CoC_c16"])[1],
        "BB389_SLIM_OMW_PROBE0": erase_fw(fw_terms["Slim_Om_w_probe0"]),
    }
    want_map = {}
    for rec in champs:
        u = u_map[rec["name"]]
        assert len(encode_blc(u)) == rec["blc_bits"]
        mode = rec["boot_mode"]
        if mode == "direct":
            ski = cse_d2_fast(u_to_ski(u))
            want = d2_polish(CAppC(CAppC(sk_to_d2(ski), I_D), D_C)).lstrip("1")
        else:
            raw = encode_blc(UApp(u, UAbs(UVar(0))))
            if mode == "ublc_a7":
                raw = align_blc_tight(raw, 7, 3)
            elif mode == "ublc_a8":
                raw = align_blc_tight(raw, 8, 3)
            want = target_d2_delta_interp(u_blc_str, raw + "000")
        assert len(want) == rec["target_delta2_stripped_len"]
        want_map[rec["name"]] = want
    print("[PASS] Check 3: U_BLC_K (859 syms) semantics and 4/4 champion Delta_2 payloads synthesized bit-for-bit.")

    # Check 4: Literal blank-tape simulation (0^inf -> D0:0 on all 4, plus 0^inf -> HALT on BB(389))
    with tempfile.TemporaryDirectory() as tmp:
        tmp_p = Path(tmp)
        sim_boot_bin = tmp_p / "sim_boot"
        sim_bin_bin = tmp_p / "sim_bin"
        if cc_bin is not None:
            (tmp_p / "sim_boot.c").write_text(SIM_BOOT_C)
            (tmp_p / "sim_bin.c").write_text(SIM_BIN_C)
            subprocess.check_call([cc_bin, "-O3", str(tmp_p / "sim_boot.c"), "-o", str(sim_boot_bin)])
            subprocess.check_call([cc_bin, "-O3", str(tmp_p / "sim_bin.c"), "-o", str(sim_bin_bin)])

        for rec in champs:
            B = rec["boot_states"]
            eval_entry = B + eval_start
            dead_set = {tuple(x) for x in rec["dead_boot_slots"]}
            full_tbl = parse_tbl(rec["full_table"])
            boot_tbl = [
                [(w, d, -2 if nq == eval_entry else nq) for (w, d, nq) in row]
                for row in full_tbl[:B]
            ]
            want = want_map[rec["name"]]
            if cc_bin is not None:
                bt_p = tmp_p / f"{rec['name']}_boot.tm"
                wt_p = tmp_p / f"{rec['name']}_want.txt"
                write_tm_with_dead_guards(bt_p, boot_tbl, dead_set)
                wt_p.write_text(want)
                out = subprocess.check_output([str(sim_boot_bin), str(bt_p), str(wt_p), "500000000"], text=True).strip()
                assert out.startswith("OK"), f"Boot verification failed on {rec['name']}: {out}"
                extra = ""
                if rec["verify_full_halt"]:
                    ft_p = tmp_p / f"{rec['name']}_full.tm"
                    write_tm_with_dead_guards(ft_p, full_tbl, dead_set)
                    hout = subprocess.check_output([str(sim_bin_bin), str(ft_p), "300000000"], text=True).strip()
                    assert hout.startswith("HALT") and "ones=0" in hout, f"Full halt failed: {hout}"
                    extra = f" | {hout}"
                print(f"[PASS] Check 4 ({rec['name']}, Q={rec['total_states']}): {out}{extra}")
            else:
                b_steps, stripped = sim_py_to_entry(full_tbl, B, eval_entry, dead_set)
                assert stripped == want
                extra = ""
                if rec["verify_full_halt"]:
                    h_steps, ones = sim_py_to_halt(full_tbl, dead_set)
                    assert ones == 0
                    extra = f" | HALT step={h_steps} ones=0"
                print(f"[PASS] Check 4 ({rec['name']}, Q={rec['total_states']}): OK step={b_steps}{extra}")

    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
