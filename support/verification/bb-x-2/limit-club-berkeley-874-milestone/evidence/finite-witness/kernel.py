"""Structural formula constructors from the original ZF-4 kernel."""
from __future__ import annotations
from dataclasses import dataclass
from typing import Callable

# =============================================================================
# 1. De Bruijn FOL Formula AST (`Bot`, `In(i, j)`, `All(body)`, `Imp(a, b)`)
# =============================================================================
@dataclass(frozen=True)
class Bot:
    pass

@dataclass(frozen=True)
class In:
    i: int
    j: int

@dataclass(frozen=True)
class All:
    body: "Formula"

@dataclass(frozen=True)
class Imp:
    a: "Formula"
    b: "Formula"

Formula = Bot | In | All | Imp
BOT = Bot()

def map_var(m: Callable[[int], int], f: Formula) -> Formula:
    """Capture-avoiding variable renaming/shifting/substitution on de Bruijn FOL."""
    if isinstance(f, Bot):
        return BOT
    if isinstance(f, In):
        return In(m(f.i), m(f.j))
    if isinstance(f, All):
        return All(map_var(lambda n: 0 if n == 0 else m(n - 1) + 1, f.body))
    if isinstance(f, Imp):
        return Imp(map_var(m, f.a), map_var(m, f.b))
    raise TypeError(f)

def shift1(f: Formula) -> Formula:
    return map_var(lambda n: n + 1, f)

def shift_n(k: int, f: Formula) -> Formula:
    if k == 0:
        return f
    return map_var(lambda n: n + k, f)

def subst0(k: int, f: Formula) -> Formula:
    """Instantiate de Bruijn var 0 -> v_k, decrementing n+1 -> n."""
    return map_var(lambda n: k if n == 0 else n - 1, f)

def lift1_by(d: int, f: Formula) -> Formula:
    """Keep var 0 unchanged; shift n+1 -> n+1+d (used by Sep(ψ))."""
    return map_var(lambda n: 0 if n == 0 else n + d, f)

def inst2(k0: int, k1: int, d: int, f: Formula) -> Formula:
    """Map 0 -> k0, 1 -> k1, n+2 -> n+d (used by GlazerG(φ))."""
    return map_var(lambda n: k0 if n == 0 else (k1 if n == 1 else n - 2 + d), f)

# Derived connectives (exact macro expansions into {Bot, In, All, Imp})
def Neg(a: Formula) -> Formula:
    return Imp(a, BOT)

def Or(a: Formula, b: Formula) -> Formula:
    return Imp(Neg(a), b)

def And(a: Formula, b: Formula) -> Formula:
    return Neg(Imp(a, Neg(b)))

def Iff(a: Formula, b: Formula) -> Formula:
    return And(Imp(a, b), Imp(b, a))

def Ex(a: Formula) -> Formula:
    return Neg(All(Neg(a)))

def Sub(p: int, u: int) -> Formula:
    """p ⊆ u := ∀z (z ∈ p → z ∈ u)."""
    return All(Imp(In(0, p + 1), In(0, u + 1)))

def Eq(x: int, y: int) -> Formula:
    """x = y := (x ⊆ y) ∧ (y ⊆ x)."""
    return And(Sub(x, y), Sub(y, x))

def formula_size(f: Formula) -> int:
    if isinstance(f, Bot): return 1
    if isinstance(f, In): return 1
    if isinstance(f, All): return 1 + formula_size(f.body)
    if isinstance(f, Imp): return 1 + formula_size(f.a) + formula_size(f.b)
    raise TypeError(f)

def free_vars(f: Formula, depth: int = 0) -> set[int]:
    if isinstance(f, Bot): return set()
    if isinstance(f, In):
        out = set()
        if f.i >= depth: out.add(f.i - depth)
        if f.j >= depth: out.add(f.j - depth)
        return out
    if isinstance(f, All): return free_vars(f.body, depth + 1)
    if isinstance(f, Imp): return free_vars(f.a, depth) | free_vars(f.b, depth)
    raise TypeError(f)

# =============================================================================
# 2. The 4 Axioms / Schemas of `ZF-4`
# =============================================================================
# 1. Extensionality Congruence: ∀x ∀y ∀w (x ⊆ y → y ⊆ x → x ∈ w → y ∈ w)
AX_EXT_CONG: Formula = All(All(All(
    Imp(Sub(2, 1), Imp(Sub(1, 2), Imp(In(2, 0), In(1, 0))))
)))

# 2. Foundation (Regularity, contrapositive):
#    ∀x ((∀y (y ∈ x → ¬∀z (z ∈ y → ¬(z ∈ x)))) → ∀y ¬(y ∈ x))
AX_FOUND: Formula = All(Imp(
    All(Imp(In(0, 1), Neg(All(Imp(In(0, 1), Neg(In(0, 2))))))),
    All(Neg(In(0, 1)))
))

# 3. Separation Schema: given ψ(v_0 = z, v_{i+1} = q_i),
#    ∀A ∃S ∀z (z ∈ S ↔ (z ∈ A ∧ ψ(z, q⃗)))
#    Under ∀A(2) ∃S(1) ∀z(0): params start at 3, so lift1_by(2, ψ)!
def ax_sep(psi: Formula) -> Formula:
    psi_lifted = lift1_by(2, psi)
    return All(Ex(All(Iff(In(0, 1), And(In(0, 2), psi_lifted)))))

# 4. Elliot Glazer's 1-Schema Collection/Closure (`GlazerG`):
#    Given φ(v_0 = y, v_1 = p, v_{i+2} = q_i):
#    ∀a ∀x ∃C ((φ(x, a, q⃗) → x ∈ C) ∧
#              ∀u (u ∈ C → (∃p φ(u, p, q⃗)) ∧
#                          ∀p (p ⊆ u → (∃y φ(y, p, q⃗)) → ∃y (y ∈ C ∧ φ(y, p, q⃗)))))
def ax_glazer_g(phi: Formula) -> Formula:
    # Under ∀a ∀x ∃C: C=0, x=1, a=2, params start at 3
    phi_xa = inst2(1, 2, 3, phi)
    # Under ∀a ∀x ∃C ∀u ∃p: p=0, u=1, C=2, x=3, a=4, params start at 5
    phi_up = inst2(1, 0, 5, phi)
    # Under ∀a ∀x ∃C ∀u ∀p ∃y: y=0, p=1, u=2, C=3, x=4, a=5, params start at 6
    phi_yp = inst2(0, 1, 6, phi)
    W_pC = Imp(Ex(phi_yp), Ex(And(In(0, 3), phi_yp)))
    H_C = All(Imp(In(0, 1), And(Ex(phi_up), All(Imp(Sub(0, 1), W_pC)))))
    return All(All(Ex(And(Imp(phi_xa, In(1, 0)), H_C))))


def f_eq(x: int,y: int) -> Formula:
    return And(Sub(x, y), Sub(y, x))

def f_zero(x: int) -> Formula:
    return All(Neg(In(0, x + 1)))

def f_upair(u: int, a: int, b: int) -> Formula:
    return And(In(a, u), And(In(b, u),
        All(Imp(In(0, u + 1), Or(f_eq(0, a + 1), f_eq(0, b + 1))))))
