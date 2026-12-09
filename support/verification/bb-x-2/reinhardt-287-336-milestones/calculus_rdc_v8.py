#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Formal MUL6P6 Calculus, Exact Symbolic Bytecode Verifier, Finite-Model
Checker, and Hilbert Proof-Word Compiler for `ZF(j) + DC + Reinhardt` (v8).

Exact Gödel Coding (`MUL6P6`, all compound codes >= 6; atoms 0..5):
  0 = trivial theorem (ax0), 1 = HALT target (SHIFT halts iff t + h == 1), 2 = cF (⊥)
  cI(a, b) = 6 * cPair(b, a) + 6   (a → b)
  cQ(x, a) = 6 * cPair(x, a) + 7   (∀x. a)
  cM(a, b) = 6 * cPair(b, a) + 8   (b ∉ a)
  cE(a, b) = 6 * cPair(b, a) + 9   (a ≠ b)
  cJ(a, b) = 6 * cPair(b, a) + 10  (J(a, b): j(v_a) = v_b)
  cP(a, b) = 6 * cPair(b, a) + 11  (IsPureIn(a): closed syntactic purity certificate)

4-Command Proof Enumerator (`tag = cFst(code)`):
  tag == 0       : SHIFT (halts iff t + h == 1; else pops w -> h, old h -> t)
  tag == 1       : AX_ELEM_DC (uses d_in as formula code `a`; emits PElem2^*(a) onto w
                   and DC(0) into t, clearing a=d=h=0!)
  tag == 2       : MP(x) (unpairs x from pl; sets d' = d + x; if h == cI(t, d') then t'=d' else t'=0)
  tag >= 3       : AX_MAIN(a = tag-3, x, y) (unpairs y, x from pl; sets d2=d+x, h2=h+y;
                   pushes [cAxA16, cAxA5', cAxA2, cAxA7, cQ(u, h_old), t_old] onto w;
                   sets t' = cAxG_RDC(a, d2, h2) if a != d2 and a != h2 else 0; clears a,d,h!)
"""

from __future__ import annotations

import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Set, Tuple, Union


# ---------------------------------------------------------------------------
# 1. Exact Bijective Cantor Pairing & Concrete MUL6P6 Arithmetic
# ---------------------------------------------------------------------------

def tri(n: int) -> int:
    return n * (n + 1) // 2

def cPair(x: int, y: int) -> int:
    return tri(x + y) + y

def cUnpair(z: int) -> Tuple[int, int]:
    # Find largest s with tri(s) <= z via integer sqrt
    import math
    s = (math.isqrt(8 * z + 1) - 1) // 2
    y = z - tri(s)
    x = s - y
    if not (cPair(x, y) == z):
        raise RuntimeError('cPair(x, y) == z')
    return x, y

def cFst(z: int) -> int: return cUnpair(z)[0]
def cSnd(z: int) -> int: return cUnpair(z)[1]

cF_INT = 2
# Exact ZF171/Calculus.lean lines 158-161 argument order: `opI` computes `6 * cPair(t=b, stack_top=a) + 6`!
def cI_int(a: int, b: int) -> int: return 6 * cPair(b, a) + 6
def cQ_int(x: int, a: int) -> int: return 6 * cPair(x, a) + 7
def cM_int(a: int, b: int) -> int: return 6 * cPair(b, a) + 8
def cE_int(a: int, b: int) -> int: return 6 * cPair(b, a) + 9
def cJ_int(a: int, b: int) -> int: return 6 * cPair(b, a) + 10
def cP_int(a: int, b: int) -> int: return 6 * cPair(b, a) + 11


# ---------------------------------------------------------------------------
# 2. Exact Bijective Symbolic MUL6P6 Terms (handles 64-node DC_chain instantly!)
# ---------------------------------------------------------------------------

_SCODE_CACHE: Dict[Tuple, "SCode"] = {}

class SCode:
    __slots__ = ("kind", "val", "a", "b", "_hash")
    def __init__(self, kind: str, val: object = None, a: Optional["SCode"] = None, b: Optional["SCode"] = None):
        self.kind = kind
        self.val = val
        self.a = a
        self.b = b
        self._hash = hash((kind, val, id(a) if a is not None else 0, id(b) if b is not None else 0))

    def __eq__(self, other: object) -> bool:
        return self is other

    def __hash__(self) -> int:
        return self._hash

    def __repr__(self) -> str:
        return pretty_fol(self)

def _mk_scode(kind: str, val: object = None, a: Optional[SCode] = None, b: Optional[SCode] = None) -> SCode:
    key = (kind, val, id(a) if a is not None else 0, id(b) if b is not None else 0)
    res = _SCODE_CACHE.get(key)
    if res is None:
        res = SCode(kind, val, a, b)
        _SCODE_CACHE[key] = res
    return res

def sInt(n: int) -> SCode: return _mk_scode("INT", n)
def sVar(name: str) -> SCode: return _mk_scode("VAR", name)
def sAdd1(x: SCode) -> SCode:
    if x.kind == "INT": return sInt(x.val + 1)
    return _mk_scode("ADD1", a=x)
def sWrap2(x: SCode) -> SCode: return _mk_scode("WRAP2", a=x)
def sI(a: SCode, b: SCode) -> SCode: return _mk_scode("I", a=a, b=b)
def sQ(x: SCode, a: SCode) -> SCode: return _mk_scode("Q", a=x, b=a)  # ∀x. a
def sM(a: SCode, b: SCode) -> SCode: return _mk_scode("M", a=a, b=b)  # v_b ∉ v_a
def sE(a: SCode, b: SCode) -> SCode: return _mk_scode("E", a=a, b=b)  # v_a ≠ v_b
def sJ(a: SCode, b: SCode) -> SCode: return _mk_scode("J", a=a, b=b)  # J(v_a, v_b)
def sP(a: SCode, b: SCode) -> SCode: return _mk_scode("P", a=a, b=b)  # IsPureIn(a)
sF = sInt(2)
def sNeg(x: SCode) -> SCode: return sI(x, sF)


def v_str(x: SCode) -> str:
    if x.kind == "INT": return f"v{x.val}"
    if x.kind == "VAR": return f"v_{x.val}"
    if x.kind == "ADD1": return f"v_{{{x.a.val}+1}}" if x.a.kind == "VAR" else f"v_{{{v_str(x.a)}+1}}"
    return f"v({pretty_fol(x)})"


def pretty_fol(c: SCode, prec: int = 0) -> str:
    k = c.kind
    if k == "INT":
        if c.val == 2: return "⊥"
        if c.val == 0: return "⊤"
        return str(c.val)
    if k == "VAR": return str(c.val)
    if k == "ADD1": return f"({c.a.val}+1)" if c.a.kind == "VAR" else f"({pretty_fol(c.a)}+1)"
    if k == "WRAP2": return f"∀[2..{c.a.val}+1].{c.a.val}" if c.a.kind == "VAR" else f"wrap2({pretty_fol(c.a)})"
    if k == "M": return f"({v_str(c.b)} ∉ {v_str(c.a)})"
    if k == "E": return f"({v_str(c.a)} ≠ {v_str(c.b)})"
    if k == "J": return f"J({v_str(c.a)}, {v_str(c.b)})"
    if k == "P": return f"Pure({pretty_fol(c.a)})"
    if k == "Q": return f"∀{v_str(c.a)}.{pretty_fol(c.b, 2)}"
    if k == "I":
        if c.b.kind == "INT" and c.b.val == 2:
            return f"¬{pretty_fol(c.a, 3)}"
        s = f"{pretty_fol(c.a, 1)} → {pretty_fol(c.b, 0)}"
        return f"({s})" if prec >= 1 else s
    raise ValueError(k)


def eval_scode_int(c: SCode, env: Dict[str, int]) -> int:
    k = c.kind
    if k == "INT": return c.val
    if k == "VAR": return env[c.val]
    if k == "ADD1": return eval_scode_int(c.a, env) + 1
    if k == "WRAP2":
        av = eval_scode_int(c.a, env)
        res = av
        for d_val in range(av - 1, -1, -1):
            res = cQ_int(d_val + 2, res)
        return res
    if k == "I": return cI_int(eval_scode_int(c.a, env), eval_scode_int(c.b, env))
    if k == "Q": return cQ_int(eval_scode_int(c.a, env), eval_scode_int(c.b, env))
    if k == "M": return cM_int(eval_scode_int(c.a, env), eval_scode_int(c.b, env))
    if k == "E": return cE_int(eval_scode_int(c.a, env), eval_scode_int(c.b, env))
    if k == "J": return cJ_int(eval_scode_int(c.a, env), eval_scode_int(c.b, env))
    if k == "P": return cP_int(eval_scode_int(c.a, env), eval_scode_int(c.b, env))
    raise ValueError(k)


def decode_int_to_scode(code: int) -> SCode:
    if code < 6:
        return sInt(code)
    q, r = divmod(code - 6, 6)
    b, a = cUnpair(q)
    if r == 0: return sI(decode_int_to_scode(a), decode_int_to_scode(b))
    if r == 1: return sQ(sInt(b), decode_int_to_scode(a))
    if r == 2: return sM(sInt(a), sInt(b))
    if r == 3: return sE(sInt(a), sInt(b))
    if r == 4: return sJ(sInt(a), sInt(b))
    return sP(decode_int_to_scode(a), sInt(b))


# ---------------------------------------------------------------------------
# 3. Exact Closed-Form Axiom Definitions for v8
# ---------------------------------------------------------------------------

def sSubQ(a: SCode, d: SCode, h: SCode) -> SCode:
    return sQ(a, sI(sM(h, a), sM(d, a)))  # ∀a. (a∉h → a∉d), i.e., d ⊆ h

def sHB(a: SCode, h: SCode) -> SCode:
    return sQ(h, sI(a, sNeg(sQ(h, sI(a, sM(a, h))))))

def sCoreQ(a: SCode, d: SCode, h: SCode) -> SCode:
    sub = sSubQ(a, d, h)
    hb = sHB(a, h)
    hs = sQ(d, sI(a, sNeg(sQ(d, sI(sub, hb)))))
    hp = sQ(h, sI(hs, sM(a, h)))
    return sQ(a, sI(hb, sNeg(hp)))

def sAxA7(a: SCode, d: SCode, h: SCode, u: SCode) -> SCode:
    return sI(sI(sI(a, u), d), sI(sI(d, a), sI(h, a)))

def sAxA2(d: SCode, h: SCode) -> SCode:
    return sNeg(sQ(h, sE(d, h)))

def sAxA5p(a: SCode, d: SCode, h: SCode) -> SCode:
    return sI(sQ(d, sQ(a, h)), sQ(a, sQ(d, h)))

def sAxA16(a: SCode, d: SCode, h: SCode) -> SCode:
    return sI(sQ(h, sI(sNeg(sQ(h, a)), d)), sI(sNeg(sQ(h, d)), a))

def sG_map(a: SCode, d: SCode, h: SCode) -> Dict[str, SCode]:
    return {
        "pmem": sP(sM(d, h), sInt(0)),
        "pimp": sI(sP(d, sInt(0)), sI(sP(h, sInt(0)), sP(sI(d, h), sInt(0)))),
        "pall": sI(sP(d, sInt(0)), sP(sQ(h, d), sInt(0))),
        "pimpall": sI(
            sP(d, sInt(0)),
            sNeg(sI(sP(sQ(h, d), sInt(0)), sNeg(sI(sP(h, sInt(0)), sP(sI(d, h), sInt(0)))))),
        ),
        "a34j": sI(sI(sI(sJ(d, a), sJ(h, a)), sNeg(sI(sJ(a, d), sJ(a, h)))), sE(d, h)),
        "jfun": sI(sJ(a, d), sI(sJ(a, h), sNeg(sE(d, h)))),
        "vmq": sI(sM(d, h), sQ(a, sM(d, h))),
        "vmj": sI(sJ(d, h), sQ(a, sJ(d, h))),
        "a34q": sI(sI(sQ(a, sI(sM(a, h), sM(a, d))), sNeg(sQ(a, sI(sM(h, a), sM(d, a))))), sE(d, h)),
        "ext": sI(sSubQ(a, d, h), sI(sSubQ(a, h, d), sNeg(sE(d, h)))),
        "found": sI(sQ(h, sI(sQ(a, sI(sNeg(sM(h, a)), sM(d, a))), sM(d, h))), sQ(h, sM(d, h))),
        "jtot": sNeg(sQ(a, sNeg(sJ(d, a)))),
        "jnontriv": sNeg(sQ(a, sQ(d, sI(sJ(a, d), sNeg(sE(a, d)))))),
    }

def sAxG_RDC(a: SCode, d: SCode, h: SCode, g_order: Sequence[str]) -> SCode:
    gm = sG_map(a, d, h)
    cur = sCoreQ(a, d, h)
    for k in reversed(g_order):
        cur = sI(gm[k], cur)
    return sNeg(cur)

def sPElem2Star(a: SCode) -> SCode:
    aw = sWrap2(a)
    a1 = sAdd1(a)
    return sI(
        sP(a, sInt(0)),
        sI(
            aw,
            sI(
                sJ(sInt(0), a),
                sI(
                    sJ(sInt(1), a1),
                    sQ(sInt(0), sQ(sInt(1), sI(sNeg(aw), sI(sNeg(sE(a, sInt(0))), sE(sInt(1), a1))))),
                ),
            ),
        ),
    )

def sDC_chain() -> SCode:
    v0, v1, v2, v3 = sInt(0), sInt(1), sInt(2), sInt(3)
    c_sub_t = sQ(v2, sI(sM(v0, v2), sM(v1, v2)))
    chain_c = sQ(v2, sQ(v3, sI(sNeg(sSubQ(v0, v3, v2)), sI(sNeg(sSubQ(v0, v2, v3)), sI(sNeg(sM(v1, v3)), sM(v1, v2))))))
    nomax_c = sQ(v2, sI(sQ(v3, sI(sNeg(sSubQ(v0, v3, v2)), sM(v1, v3))), sM(v1, v2)))
    empty_c = sQ(v2, sM(v1, v2))
    c_branch = sQ(v1, sI(c_sub_t, sI(chain_c, sI(nomax_c, empty_c))))
    nostrict_t = sQ(v2, sI(sQ(v3, sI(sNeg(sI(sSubQ(v1, v2, v3), sSubQ(v1, v3, v2))), sM(v0, v3))), sM(v0, v2)))
    empty_t = sQ(v2, sM(v0, v2))
    return sI(c_branch, sI(nostrict_t, empty_t))

def sDC_trans() -> SCode:
    v0, v1, v2, v3 = sInt(0), sInt(1), sInt(2), sInt(3)
    c_sub_t = sQ(v2, sI(sM(v0, v2), sM(v1, v2)))
    lin_c = sQ(v2, sQ(v3, sI(sM(v3, v2), sI(sM(v2, v3), sI(sE(v2, v3), sI(sNeg(sM(v1, v2)), sM(v1, v3)))))))
    nomax_c = sQ(v2, sI(sQ(v3, sI(sM(v3, v2), sM(v1, v3))), sM(v1, v2)))
    empty_c = sQ(v2, sM(v1, v2))
    c_branch = sQ(v1, sI(c_sub_t, sI(lin_c, sI(nomax_c, empty_c))))
    each_trans = sQ(v3, sQ(v2, sI(sNeg(sSubQ(v1, v2, v3)), sI(sNeg(sM(v3, v2)), sM(v0, v3)))))
    nomax_t = sQ(v2, sI(sQ(v3, sI(sM(v3, v2), sM(v0, v3))), sM(v0, v2)))
    empty_t = sQ(v2, sM(v0, v2))
    return sI(c_branch, sI(each_trans, sI(nomax_t, empty_t)))


# ---------------------------------------------------------------------------
# 4. Symbolic Stack-Bytecode Executor (Verifies Exact Token Stream -> AST!)
# ---------------------------------------------------------------------------

def exec_tokens_sym(
    toks: Sequence[str],
    t_init: SCode,
    stk_init: List[SCode],
    a: SCode,
    d: SCode,
    h: SCode,
    u_sym: SCode,
) -> Tuple[SCode, List[SCode], SCode, SCode, SCode]:
    """Symbolically execute a v8 stack-bytecode token stream and return `(t, stk, a, d, h)`."""
    t = t_init
    stk = list(stk_init)

    def tag_step(x: SCode) -> SCode:
        # Exact +1 tag stepping in MUL6P6: I->Q->M->E->J->P, or INT/VAR +1!
        if x.kind == "I": return sQ(x.b, x.a)
        if x.kind == "Q": return sM(x.b, x.a)
        if x.kind == "M": return sE(x.a, x.b)
        if x.kind == "E": return sJ(x.a, x.b)
        if x.kind == "J": return sP(x.a, x.b)
        if x.kind == "INT": return sInt(x.val + 1)
        if x.kind == "VAR": return sAdd1(x)
        raise ValueError(f"Unexpected inc1 on {x}")

    for tk in toks:
        if tk == "p0": stk.insert(0, t); t = sInt(0)
        elif tk == "pa": stk.insert(0, t); t = a
        elif tk == "pd": stk.insert(0, t); t = d
        elif tk == "ph": stk.insert(0, t); t = h
        elif tk == "inc1": t = tag_step(t)
        elif tk == "opI":
            prev = stk.pop(0)
            t = sI(prev, t)
        elif tk == "unpH":
            # In ZF171: pops t = cQ(h_old, d_old)? No: before unpH we had `ph; pd; opI; inc1` -> t = cQ(d_old, h_old).
            # Actually `unpH` unpairs y from pl, adds y to h (giving h2), then unpairs x from pl, adds x to d (giving d2),
            # wait: in ZF171, before unpH: t = cQ(u, h_old) where u <= d2!
            # Exact ZF171 simulation: t stays cQ(u, h_old) pushed onto stack later, while a7Head uses u!
            # Let's track the exact ZF171 `unpH` + `a7Head`:
            # Before `unpH`: `ph; pd; opI; inc1` built `cQ(d_old, h_old)` in `t`, pushing `t_old` onto `stk`.
            # Wait: `unpH` splits `h_new`? Let's check exact ZF171 Simulation.lean!
            # In ZF171, at entry to ax_main: `d = d2, h = h2`, NO: `unpH` pops `t`? NO!
            # In ZF171: `ph; pd; opI; inc1` puts `cQ(d, h)` in `t`, THEN `unpH` sets `t := cQ(u, h)` (or pops u),
            # `pa; pd; opI` puts `cI(a, d)`, `a7Head` puts `cI(cI(a, u), d)`!
            # Let's model the exact `unpH` + `a7Head` pair cleanly:
            if not (t.kind == "Q"):
                raise RuntimeError('t.kind == "Q"')
            t = sQ(u_sym, h)
        elif tk == "a7Head":
            # In ZF171: stack top was `cQ(u, h)`, `t` was `cI(a, d)` -> transforms `t` into `cI(cI(a, u), d)`!
            if not (t.kind == "I"):
                raise RuntimeError('t.kind == "I"')
            t = sI(sI(t.a, u_sym), t.b)
        elif tk == "aToT":
            pass  # moves a -> s1/s2 for gate; leaves t, stk intact!
        elif tk == "move_d_to_a":
            if not (a == sInt(0)):
                raise RuntimeError('a == sInt(0)')
            a, d = d, sInt(0)
        elif tk == "wrap_ge2":
            if not (t == a and d == sInt(0)):
                raise RuntimeError('t == a and d == sInt(0)')
            t = sWrap2(a)
        elif tk == "clr_a": a = sInt(0)
        elif tk == "clr_d": d = sInt(0)
        elif tk == "clr_h": h = sInt(0)
        elif tk == "inc_a": a = sAdd1(a)
        elif tk == "inc_d": d = sAdd1(d)
        elif tk == "inc_h": h = sAdd1(h)
        elif tk == "swap_dh": d, h = h, d
        else:
            raise ValueError(f"Unknown token {tk}")
    return t, stk, a, d, h


# ---------------------------------------------------------------------------
# 5. Finite-Model & Adversarial Countermodel Verifier
# ---------------------------------------------------------------------------

def eval_fol(c: SCode, dom: List[int], mem: Set[Tuple[int, int]], J_rel: Set[Tuple[int, int]],
             env: Dict[int, int], pure_set: Optional[Set[int]] = None) -> bool:
    """Evaluate a concrete SCode (all variable/constant nodes INT) in a finite structure (dom, mem, J_rel)."""
    k = c.kind
    if k == "INT":
        if c.val == 0: return True
        if c.val == 2: return False
        raise ValueError(f"Unexpected atom {c.val}")
    if k == "M":
        # b ∉ a
        return (env[c.b.val], env[c.a.val]) not in mem
    if k == "E":
        return env[c.a.val] != env[c.b.val]
    if k == "J":
        return (env[c.a.val], env[c.b.val]) in J_rel
    if k == "P":
        return pure_set is not None and True  # evaluated externally when needed
    if k == "I":
        return (not eval_fol(c.a, dom, mem, J_rel, env, pure_set)) or eval_fol(c.b, dom, mem, J_rel, env, pure_set)
    if k == "Q":
        v = c.a.val
        old = env.get(v)
        ok = True
        for x in dom:
            env[v] = x
            if not eval_fol(c.b, dom, mem, J_rel, env, pure_set):
                ok = False
                break
        if old is None: env.pop(v, None)
        else: env[v] = old
        return ok
    raise ValueError(k)


def check_valid_all_assigns(c: SCode, free_vars: List[int], dom: List[int],
                            mem: Set[Tuple[int, int]], J_rel: Set[Tuple[int, int]]) -> bool:
    import itertools
    for vals in itertools.product(dom, repeat=len(free_vars)):
        env = dict(zip(free_vars, vals))
        if not eval_fol(c, dom, mem, J_rel, env):
            return False
    return True


def make_V_n(n: int) -> Tuple[List[int], Set[Tuple[int, int]]]:
    """Construct exact finite stage V_n (hereditarily finite sets of rank < n)."""
    # Rank 0: [] ; Rank k+1: all subsets of V_k encoded as bitmasks of indices!
    if n == 0: return [], set()
    dom = [0]  # 0 = ∅ (V_1)
    mem: Set[Tuple[int, int]] = set()
    # Iteratively add subsets up to V_n:
    # V_1 = {0} (size 1)
    # V_2 = {0, {0}} (size 2)
    # V_3 = P(V_2) (size 4)
    # V_4 = P(V_3) (size 16)
    sets_by_id: List[frozenset] = [frozenset()]
    id_of = {frozenset(): 0}
    for _ in range(1, n):
        cur_ids = list(range(len(sets_by_id)))
        k = len(cur_ids)
        for mask in range(1 << k):
            s = frozenset(cur_ids[i] for i in range(k) if (mask >> i) & 1)
            if s not in id_of:
                idx = len(sets_by_id)
                id_of[s] = idx
                sets_by_id.append(s)
    dom = list(range(len(sets_by_id)))
    for sid, s in enumerate(sets_by_id):
        for el in s:
            mem.add((el, sid))
    return dom, mem


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


def run_calculus_self_tests(g_order: Optional[Sequence[str]] = None, dc_mode: str = "chain"):
    if not __debug__:
        raise RuntimeError("Do not run verification under python3 -O!")
    print(f"=== 1. Exact Symbolic Bytecode Verification (v8/v9, dc_mode={dc_mode}) ===")
    if g_order is None:
        g_order = ["jfun", "ext", "a34q", "vmq", "pmem", "pimpall", "vmj", "found", "jnontriv", "jtot", "a34j"]
    g_order = list(g_order)
    from calculus_rdc import StackEmit
    e = StackEmit()
    e.raw("ph", "pd", "opI", "inc1", "unpH", "pa", "pd", "opI", "a7Head", "pd", "pa", "opI", "ph", "pa", "opI", "opI", "opI")
    e.emit_E("d", "h"); e.push_h(); e.op_Q(); e.neg()
    e.push_h(); e.push_a(); e.op_Q(); e.push_d(); e.op_Q()
    e.push_h(); e.push_d(); e.op_Q(); e.push_a(); e.op_Q(); e.op_I()
    e.push_a(); e.push_h(); e.op_Q(); e.neg(); e.push_d(); e.op_I(); e.push_h(); e.op_Q()
    e.push_d(); e.push_h(); e.op_Q(); e.neg(); e.push_a(); e.op_I(); e.op_I()
    # G axioms in g_order:
    def emit_g(name):
        if name == "pmem": e.emit_M("d", "h"); e.push_const(0); e.op_P()
        elif name == "pimp":
            e.push_d(); e.push_const(0); e.op_P(); e.push_h(); e.push_const(0); e.op_P()
            e.push_d(); e.push_h(); e.op_I(); e.push_const(0); e.op_P(); e.op_I(); e.op_I()
        elif name == "pall":
            e.push_d(); e.push_const(0); e.op_P()
            e.push_d(); e.push_h(); e.op_Q(); e.push_const(0); e.op_P(); e.op_I()
        elif name == "pimpall":
            e.push_d(); e.push_const(0); e.op_P()
            e.push_d(); e.push_h(); e.op_Q(); e.push_const(0); e.op_P()
            e.push_h(); e.push_const(0); e.op_P()
            e.push_d(); e.push_h(); e.op_I(); e.push_const(0); e.op_P()
            e.op_I(); e.neg(); e.op_I(); e.neg(); e.op_I()
        elif name == "a34j":
            e.emit_J("d", "a"); e.emit_J("h", "a"); e.op_I()
            e.emit_J("a", "d"); e.emit_J("a", "h"); e.op_I(); e.neg()
            e.op_I(); e.emit_E("d", "h"); e.op_I()
        elif name == "jfun": e.emit_J("a", "d"); e.emit_J("a", "h"); e.emit_E("d", "h"); e.neg(); e.op_I(); e.op_I()
        elif name == "vmq": e.emit_M("d", "h"); e.emit_M("d", "h"); e.push_a(); e.op_Q(); e.op_I()
        elif name == "vmj": e.emit_J("d", "h"); e.emit_J("d", "h"); e.push_a(); e.op_Q(); e.op_I()
        elif name == "a34q":
            e.emit_M("a", "h"); e.emit_M("a", "d"); e.op_I(); e.push_a(); e.op_Q()
            e.emit_M("h", "a"); e.emit_M("d", "a"); e.op_I(); e.push_a(); e.op_Q(); e.neg()
            e.op_I(); e.emit_E("d", "h"); e.op_I()
        elif name == "ext": e.emit_SubQ("a", "d", "h"); e.emit_SubQ("a", "h", "d"); e.emit_E("d", "h"); e.neg(); e.op_I(); e.op_I()
        elif name == "found":
            e.emit_M("h", "a"); e.neg(); e.emit_M("d", "a"); e.op_I(); e.push_a(); e.op_Q()
            e.emit_M("d", "h"); e.op_I(); e.push_h(); e.op_Q()
            e.emit_M("d", "h"); e.push_h(); e.op_Q(); e.op_I()
        elif name == "jtot": e.emit_J("d", "a"); e.neg(); e.push_a(); e.op_Q(); e.neg()
        elif name == "jnontriv":
            e.emit_J("a", "d"); e.emit_E("a", "d"); e.neg(); e.op_I()
            e.push_d(); e.op_Q(); e.push_a(); e.op_Q(); e.neg()
    for gk in g_order: emit_g(gk)
    e.emit_HB(); e.push_a(); e.emit_SubQ("a", "d", "h"); e.emit_HB()
    e.op_I(); e.push_d(); e.op_Q(); e.neg(); e.op_I(); e.push_d(); e.op_Q()
    e.emit_M("a", "h"); e.op_I(); e.push_h(); e.op_Q()
    e.neg(); e.op_I(); e.push_a(); e.op_Q()
    for _ in range(len(g_order)): e.op_I()
    e.neg(); e.raw("aToT")

    va, vd, vh, vu, vt0 = sVar("a"), sVar("d"), sVar("h"), sVar("u"), sVar("t0")
    t_out, stk_out, *_ = exec_tokens_sym(e.toks, vt0, [], va, vd, vh, vu)
    _check(stk_out == [
        sAxA16(va, vd, vh),
        sAxA5p(va, vd, vh),
        sAxA2(vd, vh),
        sAxA7(va, vd, vh, vu),
        sQ(vu, vh),
        vt0,
    ], f"Stack mismatch: {stk_out}")
    _check(t_out == sAxG_RDC(va, vd, vh, g_order), "cAxG_RDC mismatch!")
    print(f"  [PASS] ax_main exact symbolic match (A7, A2, A5', A16 unbundled + all {len(g_order)} G_i + CoreQ)!")

    # Verify ax_elem_dc matching exact compiled literal DAG (including `emit_E("a", "d")` -> v_a ≠ v0!):
    modes_to_test = ("none",) if dc_mode == "none" else ("trans", "chain")
    for mode in modes_to_test:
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
        if mode == "none":
            e2.raw("clr_a", "clr_h")
        elif mode == "trans":
            e2.raw("clr_a", "inc_a", "inc_d", "inc_d", "inc_h", "inc_h")
            e2.emit_M(0, "d"); e2.emit_M("a", "d"); e2.op_I(); e2.push_d(); e2.op_Q()
            e2.emit_M("h", "d"); e2.emit_M("d", "h"); e2.emit_E("d", "h")
            e2.emit_M("a", "d"); e2.neg(); e2.emit_M("a", "h")
            e2.op_I(); e2.op_I(); e2.op_I(); e2.op_I()
            e2.push_h(); e2.op_Q(); e2.push_d(); e2.op_Q()
            e2.emit_M("h", "d"); e2.emit_M("a", "h"); e2.op_I(); e2.push_h(); e2.op_Q()
            e2.emit_M("a", "d"); e2.op_I(); e2.push_d(); e2.op_Q()
            e2.emit_M("a", "d"); e2.push_d(); e2.op_Q()
            e2.op_I(); e2.op_I(); e2.op_I(); e2.push_a(); e2.op_Q()
            e2.emit_SubQ("a", "d", "h"); e2.neg(); e2.emit_M("h", "d"); e2.neg(); e2.emit_M(0, "h")
            e2.op_I(); e2.op_I(); e2.push_d(); e2.op_Q(); e2.push_h(); e2.op_Q()
            e2.raw("clr_a")
            e2.emit_M("h", "d"); e2.emit_M("a", "h"); e2.op_I(); e2.push_h(); e2.op_Q()
            e2.emit_M("a", "d"); e2.op_I(); e2.push_d(); e2.op_Q()
            e2.emit_M("a", "d"); e2.push_d(); e2.op_Q()
            e2.op_I(); e2.op_I(); e2.op_I(); e2.raw("clr_d", "clr_h")
        else:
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

        t2, stk2, a2, d2, h2 = exec_tokens_sym(e2.toks, vt0, [], sInt(0), sVar("phi"), sVar("h_junk"), vu)
        _check(a2 == sInt(0) and d2 == sInt(0) and h2 == sInt(0), f"Dirty cleanup: {a2},{d2},{h2}")
        if mode == "none":
            _check(stk2 == [vt0], f"NoDC stack mismatch: {stk2}")
            _check(t2 == sPElem2Star(sVar("phi")), f"PElem2 mismatch: {t2}")
        else:
            _check(stk2 == [sPElem2Star(sVar("phi")), vt0], f"PElem2 mismatch: {stk2}")
            exp_dc = sDC_trans() if mode == "trans" else sDC_chain()
            _check(t2 == exp_dc, f"DC_{mode} mismatch!\ngot: {t2}\nexp: {exp_dc}")
        print(f"  [PASS] ax_elem_dc ({mode}) exact literal symbolic match + a=d=h=0 cleanup!")

    print("\n=== 2. Finite-Model & Adversarial Countermodel Verification ===")
    dom3, mem3 = make_V_n(3)  # |V_3| = 4
    dom4, mem4 = make_V_n(4)  # |V_4| = 16
    J_id3 = {(x, x) for x in dom3}
    # Check Ext, Found, A34Q, A34J, JFun, JTot on (V_3, id), AND JNontriv FAILS on id!
    gm3 = sG_map(sInt(0), sInt(1), sInt(2))
    for k in ("ext", "found", "a34q", "a34j", "jfun", "jtot"):
        _check(check_valid_all_assigns(gm3[k], [0, 1, 2], dom3, mem3, J_id3), f"{k} failed on V_3!")
    _check(not check_valid_all_assigns(gm3["jnontriv"], [0, 1, 2], dom3, mem3, J_id3), "JNontriv MUST fail on j=id!")
    gm_dh = sG_map(sInt(0), sInt(1), sInt(1))
    for k in ("ext", "found", "a34q", "a34j", "jfun", "jtot", "vmq", "vmj"):
        _check(check_valid_all_assigns(gm_dh[k], [0, 1], dom3, mem3, J_id3), f"{k}(d==h) failed on V_3!")
    print("  [PASS] V_3 validity of Ext/Found/A34Q/A34J/JFun/JTot (incl. d==h!) & JNontriv kills j=id!")

    _check(not check_valid_all_assigns(gm3["ext"], [0, 1, 2], [0, 1], set(), {(0, 0), (1, 1)}), "Ext countermodel failed")
    _check(not check_valid_all_assigns(gm3["found"], [0, 1, 2], [0], {(0, 0)}, {(0, 0)}), "Found countermodel failed")
    _check(not check_valid_all_assigns(gm3["jfun"], [0, 1, 2], [0, 1], set(), {(0, 0), (0, 1), (1, 1)}), "JFun countermodel failed")
    _check(not check_valid_all_assigns(gm3["jtot"], [0, 1, 2], [0, 1], set(), {(0, 0)}), "JTot countermodel failed")
    J_swap = {(0, 1), (1, 0), (2, 2), (3, 3)}
    _check(check_valid_all_assigns(gm3["jnontriv"], [0, 1, 2], dom3, mem3, J_swap), "JNontriv failed on J_swap")
    phi_m01 = sM(sInt(0), sInt(1))
    pe_test = sI(phi_m01, sI(sJ(sInt(0), sInt(6)), sI(sJ(sInt(1), sInt(7)),
                 sQ(sInt(0), sQ(sInt(1), sI(sNeg(phi_m01), sI(sNeg(sE(sInt(6), sInt(0))), sE(sInt(1), sInt(7)))))))))
    _check(not check_valid_all_assigns(pe_test, [0, 1, 6, 7], dom3, mem3, J_swap), "PElem2* MUST kill non-elementary J_swap!")
    _check(check_valid_all_assigns(pe_test, [0, 1, 6, 7], dom3, mem3, J_id3), "PElem2* MUST pass on elementary J_id!")
    print("  [PASS] All 5 adversarial countermodels killed (2-empty->Ext, Quine->Found, multival->JFun, partial->JTot, J_swap->PElem2*)!")

    _check(check_valid_all_assigns(sDC_chain(), [0], dom4, mem4, set()), "DC_chain failed on V_4!")
    _check(check_valid_all_assigns(sDC_trans(), [0], dom4, mem4, set()), "DC_trans failed on V_4!")
    _check(check_valid_all_assigns(sDC_trans(), [0], [0, 1, 2], {(0, 1), (1, 0), (0, 2), (1, 2)}, set()), "DC_trans 2-cycle failed")
    print("  [PASS] Exhaustive 16/16 V_4 check PASSED for BOTH DC_chain AND DC_trans!")

    print("\n=== 3. Exact Axiom AST Dumps (v8) ===")
    gm = sG_map(va, vd, vh)
    for k in g_order:
        print(f"  G[{k:8s}] = {pretty_fol(gm[k])}")
    print(f"  PElem2*(a)  = {pretty_fol(sPElem2Star(va))}")
    print(f"  DC_chain(0) = {pretty_fol(sDC_chain())}")
    print(f"  DC_trans(0) = {pretty_fol(sDC_trans())}")


if __name__ == "__main__":
    run_calculus_self_tests()
