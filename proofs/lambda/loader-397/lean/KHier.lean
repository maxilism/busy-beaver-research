-- maxilism | CC BY 4.0
import KRel

/-! The finite levels of the fast-growing hierarchy. -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
/-- f iterated k times from x. -/
def rep (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => f (rep f k x)
/-- f₀(n) = n+1, f_{j+1}(n) = f_j iterated n times from n. -/
def fgh : Nat → Nat → Nat
  | 0, x => x+1
  | j+1, x => rep (fgh j) x x

/-- "w is the value of f at i". -/
def graph (f : Nat → Nat) (i w : Nat) : Prop := w = f i

/-- Checks `Fit` by computation. -/
macro "fit" : term => `(⟨Nat.le_of_ble_eq_true rfl,Nat.le_of_ble_eq_true rfl⟩)

macro "mem0" : tactic => `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
end FiniteTypes
