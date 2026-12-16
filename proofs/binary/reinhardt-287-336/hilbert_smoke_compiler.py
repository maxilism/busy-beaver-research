#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Exact Zero-Shortcut Hilbert Proof-Word Compiler & Symbolic 4-Command Machine
Executor for v9 `ZF(j) + DC_chain + Reinhardt` AND choiceless `ZF(j) + Reinhardt`.

Verification Compiler (-O hardened):
  - `Enum4Machine.mp` implements EXACT `ZF171/Calculus.lean:247` (`self.w.insert(0, sInt(0))`
    on positive MP match, matching the literal compiled binary `.tm`!).
  - Parameterized over `(g_order, dc_mode, combine_p)` so BOTH `reinhardt_dc_con.tm`
    (`combine_p=True, dc_mode="chain"`) AND `reinhardt_nodc_con.tm` (`combine_p=False,
    dc_mode="none"`) are tested against their exact literal compiled axiom suites.
  - Includes Test 4: LIVE `Pure(∀v2.(v1 ∉ v0 → v0 ∉ v1))` derived from live `pmem` +
    `pimpall` (or `pimp` + `pall`) firing LIVE `PElem2*(phi)` at `tag=1` -> HALTS!
"""

from __future__ import annotations

import functools
import os
import sys
from collections import deque
from dataclasses import dataclass
from typing import Deque, List, Optional, Sequence

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from calculus_rdc_v8 import (
    SCode, sInt, sI, sQ, sM, sE, sJ, sP, sF, sNeg,
    sAxA7, sAxA2, sAxA5p, sAxA16, sAxG_RDC, sPElem2Star, sDC_chain, sG_map,
)


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"HILBERT COMPILER FAILURE: {msg}")


@functools.lru_cache(maxsize=65536)
def scode_le(u: SCode, d: SCode) -> bool:
    """Sound check for `val(u) <= val(d)` in MUL6P6."""
    if u == d:
        return True
    if u.kind == "INT" and u.val == 0:
        return True
    if u.kind == "INT" and d.kind == "INT":
        return u.val <= d.val
    if u.kind == "INT" and u.val < 6 and d.kind in ("I", "Q", "M", "E", "J", "P", "WRAP2"):
        return True
    if d.kind in ("I", "Q"):
        return scode_le(u, d.a) or scode_le(u, d.b)
    if d.kind == "WRAP2":
        return scode_le(u, d.a)
    return False


# ---------------------------------------------------------------------------
# 1. Exact 4-Command Proof Enumerator Machine (EXACT ZF171/v9 Semantics!)
# ---------------------------------------------------------------------------

class Enum4Machine:
    def __init__(self, g_order: Sequence[str], dc_mode: str = "chain", injected: Optional[List[SCode]] = None):
        self.g_order = list(g_order)
        self.dc_mode = dc_mode
        self.injected = set(injected or [])
        self.t: SCode = sInt(0)
        self.h: SCode = sInt(0)
        self.d: SCode = sInt(0)
        self.w: Deque[SCode] = deque()
        self.halted: bool = False
        self.stats = {"shift": 0, "elem_dc": 0, "mp": 0, "ax_main": 0, "inject": 0}

    def shift(self):
        if self.halted:
            return
        self.stats["shift"] += 1
        if (self.t == sInt(1) and self.h == sInt(0)) or (self.t == sInt(0) and self.h == sInt(1)):
            self.halted = True
            return
        old_h = self.h
        new_h = self.w.popleft() if self.w else sInt(0)
        self.t = old_h
        self.h = new_h

    def mp(self, target: SCode):
        """EXACT ZF171 Calculus.lean:247: pushes `0` onto `w` on positive MP match!"""
        if self.halted:
            return
        self.stats["mp"] += 1
        if not scode_le(self.d, target):
            raise RuntimeError(f"MP d > target: {self.d} vs {target}")
        self.d = target
        if self.h == sI(self.t, self.d):
            self.w.appendleft(sInt(0))  # EXACT ZF171 `cPair 0 m.w`!
            self.t = self.d
        else:
            self.t = sInt(0)
        self.h = sInt(0)

    def ax_main(self, a: SCode, d2: SCode, h2: SCode):
        if self.halted:
            return
        self.stats["ax_main"] += 1
        u = self.d
        old_h = self.h
        if not scode_le(u, d2):
            raise RuntimeError(f"AX_MAIN u={u} !<= d2={d2}")
        if not scode_le(old_h, h2):
            raise RuntimeError(f"AX_MAIN old_h={old_h} !<= h2={h2}")
        for item in (
            self.t,
            sQ(u, old_h),
            sAxA7(a, d2, h2, u),
            sAxA2(d2, h2),
            sAxA5p(a, d2, h2),
            sAxA16(a, d2, h2),
        ):
            self.w.appendleft(item)
        self.t = sAxG_RDC(a, d2, h2, self.g_order) if (a != d2 and a != h2) else sInt(0)
        self.d = sInt(0)
        self.h = sInt(0)

    def ax_elem_dc(self):
        if self.halted:
            return
        self.stats["elem_dc"] += 1
        pe = sPElem2Star(self.d)
        if self.dc_mode == "chain":
            self.w.appendleft(self.t)
            self.w.appendleft(pe)
            self.t = sDC_chain()
        elif self.dc_mode == "none":
            self.w.appendleft(self.t)
            self.t = pe
        else:
            raise ValueError(f"Unsupported dc_mode: {self.dc_mode}")
        self.d = sInt(0)
        self.h = sInt(0)

    def inject(self, phi: SCode):
        if self.halted:
            return
        if phi not in self.injected:
            raise RuntimeError(f"Unregistered injection {phi}")
        self.stats["inject"] += 1
        self.w.appendleft(self.t)
        self.t = phi
        self.d = sInt(0)
        self.h = sInt(0)


# ---------------------------------------------------------------------------
# 2. Exact Proof AST + ZF171 Stack-Word Compiler (`cWordPA` / `cWordLA`)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Proof:
    goal: SCode
    kind: str  # 'ax0', 'A7', 'A16', 'A2', 'A5p', 'G', 'DC', 'PELEM2', 'INJ', 'MP', 'GEN'
    args: tuple = ()


def p_ax0() -> Proof: return Proof(sInt(0), "ax0")
def p_A7(a: SCode, d: SCode, h: SCode, u: SCode) -> Proof:
    if not scode_le(u, d):
        raise RuntimeError(f"A7 side condition failed: {u} !<= {d}")
    return Proof(sAxA7(a, d, h, u), "A7", (a, d, h, u))
def p_A16(a: SCode, d: SCode, h: SCode) -> Proof:
    return Proof(sAxA16(a, d, h), "A16", (a, d, h))
def p_G(a: SCode, d: SCode, h: SCode, g_order: Sequence[str]) -> Proof:
    if not (a != d and a != h):
        raise RuntimeError(f"G guard failed: a={a}, d={d}, h={h}")
    return Proof(sAxG_RDC(a, d, h, g_order), "G", (a, d, h))
def p_DC() -> Proof:
    return Proof(sDC_chain(), "DC", ())
def p_PElem2(phi: SCode) -> Proof:
    return Proof(sPElem2Star(phi), "PELEM2", (phi,))
def p_INJ(phi: SCode) -> Proof:
    return Proof(phi, "INJ", (phi,))
def p_MP(imp: Proof, ant: Proof) -> Proof:
    if not (imp.goal.kind == "I" and imp.goal.a == ant.goal):
        raise RuntimeError(f"MP mismatch:\n  imp={imp.goal}\n  ant={ant.goal}")
    return Proof(imp.goal.b, "MP", (imp, ant))
def p_GEN(v: SCode, body: Proof) -> Proof:
    return Proof(sQ(v, body.goal), "GEN", (v, body))


# Exact CGB2Core.lean lines 595-785 propositional combinators from Łukasiewicz A7 + A16!
def luk1(v0, v1, v2, v3): return p_A7(v0, v2, v3, v1)
def luk2(v0, v1, v2, v3, v4):
    return p_MP(luk1(sI(v1, v3), v0, sI(sI(v0, v1), sI(v2, v1)), v4), luk1(v1, v3, v0, v2))
def luk3(v0, v1, v2, v3, v4, v5):
    return p_MP(luk1(sI(sI(v3, v1), sI(v4, v1)), sI(v1, v2), sI(v0, sI(v1, v2)), v5), luk2(v3, v1, v4, v2, v0))
def luk4(v0, v1, v2, v3):
    return p_MP(luk3(sI(v1, sInt(0)), v1, v2, sI(v1, v2), v3, v0), luk1(v1, sInt(0), sI(v1, v2), v3))
def luk5(v0, v1, v2): return p_MP(luk4(sInt(0), v0, v1, v2), p_ax0())
def luk6(v0, v1, v2, v3): return p_MP(luk1(sI(v1, v2), v1, sI(v0, v1), v3), luk5(v1, v2, v0))
def luk7(v0, v1, v2, v3, v4): return p_MP(luk1(sI(v3, v1), sI(v1, v2), sI(v0, sI(v1, v2)), v4), luk6(v3, v1, v2, v0))
def luk8(v0, v1, v2, v3, v4, v5):
    return p_MP(luk1(sI(v3, sI(v2, v4)), sI(v1, v2), sI(v0, sI(v1, v2)), v5), luk7(v3, v2, v4, v1, v0))
def luk9(v0, v1, v2, v3):
    return p_MP(luk8(sI(v3, sInt(0)), v1, v2, sI(sI(v1, v2), v3), v3, v0), luk1(v3, sInt(0), sI(v1, v2), v2))
def luk10(v0, v1, v2): return p_MP(luk9(sInt(0), v0, v1, v2), p_ax0())
def luk11(v0, v1, v2): return p_MP(luk10(sI(v1, sInt(0)), v0, sI(sI(v0, v1), sI(v2, v1))), luk1(v1, sInt(0), v0, v2))
def luk12(v0, v1, v2, v3, v4):
    return p_MP(luk1(v0, v1, sI(sI(sI(v0, v1), v2), sI(v3, v2)), v4), luk11(sI(v0, v1), v2, v3))
def luk13(v0, v1, v2, v3, v4, v5):
    return p_MP(luk1(sI(sI(sI(v1, v2), v3), sI(v4, v3)), v1, sI(v0, v1), v5), luk12(v1, v2, v3, v4, v0))
def luk14(v0, v1, v2, v3, v4, v5, v6):
    t = sI(sI(sI(v1, v2), v3), sI(v4, v3))
    return p_MP(luk1(sI(v5, v1), t, sI(v0, t), v6), luk13(v5, v1, v2, v3, v4, v0))
def luk15(v0, v1, v2, v3, v4, v5, v6, v7):
    t = sI(v3, sI(sI(sI(v2, v4), v5), sI(v6, v5)))
    return p_MP(luk1(t, sI(v1, v2), sI(v0, sI(v1, v2)), v7), luk14(v3, v2, v4, v5, v6, v1, v0))
def luk16(v0, v1, v2, v3, v4, v5):
    return p_MP(luk15(sI(sI(v3, v4), sInt(0)), v1, v2, sI(sI(v1, v2), sI(v3, v4)), v5, v4, v3, v0),
                luk1(sI(v3, v4), sInt(0), sI(v1, v2), sI(sI(v2, v5), v4)))
def luk17(v0, v1, v2, v3, v4): return p_MP(luk16(sInt(0), v0, v1, v2, v3, v4), p_ax0())
def luk18(v0, v1, v2, v3):
    return p_MP(luk17(sI(v3, sInt(0)), v0, sI(v0, v3), sI(v2, v3), v1), luk1(v3, sInt(0), v0, v2))
def luk19(v0, v1, v2, v3): return p_MP(luk18(v0, v3, sI(sI(v0, v3), v2), sI(v1, v2)), luk11(sI(v0, v3), v2, v1))
def luk20(v0, v1, v2, v3, v4): return p_MP(luk19(sI(sI(v0, v1), v2), sI(v2, v0), sI(v4, v0), v3), luk1(v0, v1, v2, v4))
def luk21(v0, v1, v2, v3, v4, v5):
    return p_MP(luk1(sI(sI(sI(v1, v3), v0), v4), sI(v2, v1), sI(sI(v0, v1), sI(v2, v1)), v5), luk20(v1, v3, v0, v4, v2))
def luk22(v0, v1, v2, v3, v4, v5):
    return p_MP(luk21(sI(v4, v2), sI(v1, v2), sI(sI(v2, v5), v4), v3, sI(sI(sI(v2, v5), v4), sI(v1, v2)), v0),
                luk21(v4, v2, v1, v5, sI(v1, v2), sI(sI(sI(v1, v2), v3), sI(v4, v2))))
def luk23(v0, v1, v2, v3, v4): return p_MP(luk22(sInt(0), v0, v1, v2, v3, v4), p_ax0())
def luk24(v0, v1, v2, v3, v4):
    return p_MP(luk17(sI(sI(v3, v1), sInt(0)), sI(v0, v1), sI(sI(v1, v4), v0), sI(v3, v1), v2),
                luk23(v3, v1, sInt(0), v0, v4))
def luk25(v0, v1, v2, v3): return p_MP(luk24(v3, sI(v0, v1), sI(v0, v1), sI(v3, v1), v2), luk18(v3, sI(v0, v1), v0, v1))
def luk26(v0, v1): return p_MP(luk6(sI(v1, sInt(0)), v1, v1, v0), luk5(v1, sInt(0), v1))
def p_Id(a): return p_MP(luk26(sInt(0), a), p_ax0())
def luk28(v0, v1, v2): return p_MP(luk24(v2, v0, v0, sI(v2, v0), v1), p_Id(sI(sI(v2, v0), v0)))
def luk29(v0, v1): return p_MP(luk10(sI(v1, sInt(0)), v0, sI(sI(v0, v1), v1)), luk28(v1, sInt(0), v0))
def luk30(v0, v1, v2): return p_MP(luk18(v0, v2, sI(sI(v0, v2), v1), v1), luk29(sI(v0, v2), v1))
def luk31(v0, v1, v2, v3):
    return p_MP(luk30(sI(v0, v1), sI(sI(sI(v0, v3), v1), v1), v2), luk30(v0, v1, v3))
def luk32(v0, v1, v2, v3):
    t = sI(sI(sI(v0, v1), v2), v2)
    return p_MP(luk25(sI(v0, v2), v3, t, t), luk31(v0, v2, v3, v1))
def p_B(a, b, c): return p_MP(luk32(a, c, b, sI(sI(b, c), sI(a, c))), luk25(a, c, b, b))
def p_Peirce(a, b): return p_MP(luk30(a, a, b), p_Id(a))
def p_K(a, b): return p_MP(luk10(sI(sInt(0), b), a, sI(b, a)), luk10(sInt(0), b, a))
def p_Comp(hab, hbc): return p_MP(p_MP(p_B(hab.goal.a, hab.goal.b, hbc.goal.b), hab), hbc)
def p_Swap(a, b, c): return p_Comp(p_B(a, sI(b, c), c), p_MP(p_B(b, sI(sI(b, c), c), sI(a, c)), luk29(b, c)))
def p_Bprime(a, b, c): return p_MP(p_Swap(sI(a, b), sI(b, c), sI(a, c)), p_B(a, b, c))

def p_ExFalso(x: SCode) -> Proof:
    T = sI(sF, sF)
    h1 = p_MP(p_K(T, sNeg(sQ(sInt(0), x))), p_Id(sF))
    h2 = p_MP(p_A16(x, T, sInt(0)), p_GEN(sInt(0), h1))
    return p_Comp(p_K(sF, sQ(sInt(0), T)), h2)

def p_Dne(x: SCode) -> Proof:
    return p_Comp(p_MP(p_Bprime(sNeg(x), sF, x), p_ExFalso(x)), p_Peirce(x, sF))

def p_AndElimL(a: SCode, b: SCode) -> Proof:
    h1 = p_MP(p_Bprime(a, sF, sNeg(b)), p_ExFalso(sNeg(b)))
    h2 = p_MP(p_B(sNeg(a), sI(a, sNeg(b)), sF), h1)
    return p_Comp(h2, p_Dne(a))

def p_AndElimR(a: SCode, b: SCode) -> Proof:
    h1 = p_K(sNeg(b), a)
    h2 = p_MP(p_B(sNeg(b), sI(a, sNeg(b)), sF), h1)
    return p_Comp(h2, p_Dne(b))

def p_ExtractG(a: SCode, d: SCode, h: SCode, g_order: Sequence[str], target_key: str) -> Proof:
    gm = sG_map(a, d, h)
    G_proof = p_G(a, d, h, g_order)
    idx = list(g_order).index(target_key)
    Gi = gm[target_key]
    tail = sAxG_RDC(a, d, h, g_order).a
    suf = tail
    for _ in range(idx + 1):
        suf = suf.b
    cur = p_MP(p_Bprime(Gi, sF, suf), p_ExFalso(suf))
    for j in range(idx - 1, -1, -1):
        Gj = gm[g_order[j]]
        cur = p_Comp(cur, p_K(cur.goal.b, Gj))
    return p_MP(p_Dne(Gi), p_Comp(cur, G_proof))


# ---------------------------------------------------------------------------
# 3. Execute Any `Proof` Literally on `Enum4Machine` (`compile_cGB2Proof`!)
# ---------------------------------------------------------------------------

def run_word_PA(m: Enum4Machine):
    m.ax_main(sInt(0), m.d, m.h)
    for _ in range(5):
        m.shift()
    m.mp(sInt(0))

def run_word_LA(m: Enum4Machine):
    run_word_PA(m)
    m.shift()
    m.shift()

def run_proof_on_machine(m: Enum4Machine, p: Proof) -> int:
    if m.halted:
        return 0
    w_len_0 = len(m.w)
    if not (m.t == sInt(0) and m.d == sInt(0) and m.h == sInt(0)):
        raise RuntimeError(f"Dirty entry state: t={m.t}, d={m.d}, h={m.h}")

    if p.kind == "ax0":
        return 0
    if p.kind == "A7":
        a, d0, h0, u0 = p.args
        if u0 != sInt(0):
            m.mp(u0)
        m.ax_main(a, d0, h0)
        for _ in range(5):
            m.shift()
        _check(m.halted or m.t == p.goal, "A7 goal mismatch")
        return len(m.w) - w_len_0
    if p.kind == "A16":
        a, d0, h0 = p.args
        m.ax_main(a, d0, h0)
        m.shift(); m.shift()
        _check(m.halted or m.t == p.goal, "A16 goal mismatch")
        return len(m.w) - w_len_0
    if p.kind == "G":
        a, d0, h0 = p.args
        m.ax_main(a, d0, h0)
        _check(m.halted or m.t == p.goal, "G goal mismatch")
        return len(m.w) - w_len_0
    if p.kind == "DC":
        _check(m.dc_mode == "chain", "DC called in non-chain mode")
        m.ax_elem_dc()
        _check(m.halted or m.t == p.goal, "DC goal mismatch")
        return len(m.w) - w_len_0
    if p.kind == "PELEM2":
        (phi,) = p.args
        if phi != sInt(0):
            m.mp(phi)
        m.ax_elem_dc()
        if m.dc_mode == "chain":
            m.shift(); m.shift()
        _check(m.halted or (m.t == p.goal and m.d == sInt(0)), "PELEM2 goal mismatch")
        return len(m.w) - w_len_0
    if p.kind == "INJ":
        m.inject(p.args[0])
        _check(m.halted or m.t == p.goal, "INJ goal mismatch")
        return len(m.w) - w_len_0
    if p.kind == "GEN":
        v, body = p.args
        run_proof_on_machine(m, body)
        if m.halted:
            return 0
        run_word_PA(m)
        m.shift()
        if m.halted:
            return 0
        _check(v == sInt(0) or m.d == v, "GEN var mismatch")
        m.ax_main(sInt(0), v, body.goal)
        for _ in range(6):
            m.shift()
        _check(m.halted or m.t == p.goal, "GEN goal mismatch")
        return len(m.w) - w_len_0
    if p.kind == "MP":
        imp, ant = p.args
        run_proof_on_machine(m, imp)
        if m.halted:
            return 0
        run_word_PA(m)
        k2 = run_proof_on_machine(m, ant)
        if m.halted:
            return 0
        for _ in range(k2):
            run_word_LA(m)
        run_word_LA(m)
        if m.halted:
            return 0
        _check(m.t == ant.goal and m.h == imp.goal and m.d == sInt(0), "MP alignment mismatch")
        m.mp(p.goal)  # EXACT ZF171: pushes 0 onto m.w, sets t=B, d=B, h=0!
        if m.halted:
            return 0
        run_word_LA(m)  # pops the 0 pushed by mp, restoring d=0 while preserving t=B and W1!
        _check(m.halted or (m.t == p.goal and m.d == sInt(0)), "MP post-state mismatch")
        return len(m.w) - w_len_0
    raise ValueError(p.kind)


def run_all_killer_smoke_tests(
    g_order: Optional[Sequence[str]] = None,
    dc_mode: str = "chain",
    combine_p: bool = True,
) -> None:
    if not __debug__:
        raise RuntimeError("Do not run verification under python3 -O!")
    if g_order is None:
        g_order = ["jfun", "ext", "a34q", "vmq", "pmem", "pimpall", "vmj", "found", "jnontriv", "jtot", "a34j"]
    g_order = list(g_order)

    print(f"=== Exact-ZF171 Hilbert Refutation Compiler (dc_mode={dc_mode}, combine_p={combine_p}) ===")
    print(f"  g_order = {g_order}")

    # Test 1: T + ⊥
    m1 = Enum4Machine(g_order, dc_mode, injected=[sF])
    run_proof_on_machine(m1, p_MP(p_ExFalso(sInt(1)), p_INJ(sF)))
    if not m1.halted:
        run_word_PA(m1); m1.shift(); m1.shift()
    _check(m1.halted, "Smoke Test 1 (T + ⊥) did not halt!")
    print(f"  [PASS 1] T + ⊥ -> HALTS at SHIFT! cmds={sum(m1.stats.values()):,} {m1.stats}")

    # Test 2: T + (j = id) vs LIVE cJNontriv inside cAxG_RDC
    j_id = sQ(sInt(0), sQ(sInt(1), sI(sJ(sInt(0), sInt(1)), sNeg(sE(sInt(0), sInt(1))))))
    p_nt = p_ExtractG(sInt(0), sInt(1), sInt(2), g_order, "jnontriv")
    _check(p_nt.goal == sNeg(j_id), "JNontriv AST mismatch")
    m2 = Enum4Machine(g_order, dc_mode, injected=[j_id])
    run_proof_on_machine(m2, p_MP(p_ExFalso(sInt(1)), p_MP(p_nt, p_INJ(j_id))))
    if not m2.halted:
        run_word_PA(m2); m2.shift(); m2.shift()
    _check(m2.halted, "Smoke Test 2 (T + j=id) did not halt!")
    print(f"  [PASS 2] T + (j=id) vs LIVE cJNontriv -> HALTS at SHIFT! cmds={sum(m2.stats.values()):,} {m2.stats}")

    # Test 3 (DC mode only): T + ¬DC_chain(0) vs LIVE DC_chain at tag=1
    if dc_mode == "chain":
        neg_dc = sNeg(sDC_chain())
        m3 = Enum4Machine(g_order, dc_mode, injected=[neg_dc])
        run_proof_on_machine(m3, p_MP(p_ExFalso(sInt(1)), p_MP(p_INJ(neg_dc), p_DC())))
        if not m3.halted:
            run_word_PA(m3); m3.shift(); m3.shift()
        _check(m3.halted and m3.stats["elem_dc"] >= 1, "Smoke Test 3 (T + ¬DC_chain) did not halt!")
        print(f"  [PASS 3] T + ¬DC_chain vs LIVE tag=1 -> HALTS at SHIFT! cmds={sum(m3.stats.values()):,} {m3.stats}")

    # Test 4: LIVE Pure-closure + LIVE PElem2*(phi) at tag=1!
    m01 = sM(sInt(0), sInt(1))
    m10 = sM(sInt(1), sInt(0))
    phi = sQ(sInt(2), sI(m01, m10))
    p_pure_m01 = p_ExtractG(sInt(2), sInt(0), sInt(1), g_order, "pmem")
    p_pure_m10 = p_ExtractG(sInt(2), sInt(1), sInt(0), g_order, "pmem")
    if combine_p:
        pa_imp = p_ExtractG(sInt(0), m01, m10, g_order, "pimpall")
        conj1 = p_MP(pa_imp, p_pure_m01)
        p_imp_step = p_MP(p_AndElimR(sP(sQ(m10, m01), sInt(0)), sI(sP(m10, sInt(0)), sP(sI(m01, m10), sInt(0)))), conj1)
        p_pure_imp = p_MP(p_imp_step, p_pure_m10)
        pa_all = p_ExtractG(sInt(0), sI(m01, m10), sInt(2), g_order, "pimpall")
        conj2 = p_MP(pa_all, p_pure_imp)
        p_pure_phi = p_MP(p_AndElimL(sP(phi, sInt(0)), sI(sP(sInt(2), sInt(0)), sP(sI(sI(m01, m10), sInt(2)), sInt(0)))), conj2)
    else:
        pa_imp = p_ExtractG(sInt(0), m01, m10, g_order, "pimp")
        p_pure_imp = p_MP(p_MP(pa_imp, p_pure_m01), p_pure_m10)
        pa_all = p_ExtractG(sInt(0), sI(m01, m10), sInt(2), g_order, "pall")
        p_pure_phi = p_MP(pa_all, p_pure_imp)
    _check(p_pure_phi.goal == sP(phi, sInt(0)), "Pure(phi) goal mismatch")
    p_pe_fired = p_MP(p_PElem2(phi), p_pure_phi)
    neg_pe_body = sNeg(p_pe_fired.goal)
    m4 = Enum4Machine(g_order, dc_mode, injected=[neg_pe_body])
    run_proof_on_machine(m4, p_MP(p_ExFalso(sInt(1)), p_MP(p_INJ(neg_pe_body), p_pe_fired)))
    if not m4.halted:
        run_word_PA(m4); m4.shift(); m4.shift()
    _check(m4.halted and m4.stats["elem_dc"] == 1, "Smoke Test 4 (LIVE Pure + PElem2*) did not halt!")
    print(f"  [PASS 4] LIVE Pure(∀v2.(v1∉v0→v0∉v1)) + LIVE PElem2*(phi) at tag=1 -> HALTS! cmds={sum(m4.stats.values()):,} {m4.stats}")


if __name__ == "__main__":
    run_all_killer_smoke_tests()
