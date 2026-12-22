-- maxilism | CC BY 4.0
import KRel

/-! Totality of the fast-growing functions, derived inside hzyhhzy's calculus
    with explicit weight, and the resulting bound by the loop-free counter. -/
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

theorem tot_zero : Der 4 4 [(bound (graph (fgh 0))).neg] := by
  refine (Der.dn (d:=3) (a:=.ex n (.neg (.ex n (.ar fun v => graph (fgh 0) (v (.s .z)) (v .z)))))
    fit (.head _) ?_)
  refine .fresh (.head _) ?_
  refine .succ (d:=1) .z ?_
  refine .useAt (d:=0) (a:=.ar fun v => graph (fgh 0) (v (.s (.s .z))) (v .z)) .z fit (.tail _ (.head _)) ?_
  refine .arithmetic ?_
  intro v a no
  exact no (fun v => graph (fgh 0) (v (.s .z)) (v .z)) (.head _) (a (fun v => v .z = v (.s .z)+1) (.tail _ (.head _)))

/-- One level of the hierarchy: one induction, weight 11 whatever f is. -/
theorem tot_step (f : Nat → Nat) :
    Der 4 11 [bound (graph f),(bound (graph fun x => rep f x x)).neg] := by
  refine (Der.dn (d:=10) (a:=.ex n (.neg (.ex n (.ar fun v => graph (fun x => rep f x x) (v (.s .z)) (v .z)))))
    fit (.tail _ (.head _)) ?_)
  refine .fresh (.head _) ?_
  refine Der.induction (d:=1) (d':=3)
    (.ex n (.ar fun v => v .z = rep f (v (.s .z)) (v (.s (.s .z))))) .z fit (.head _) ?_ ?_
  · refine .useAt (d:=0) (a:=.ar fun v => v .z = rep f (v (.s .z)) (v (.s (.s .z)))) (.s .z)
      fit (.tail _ (.head _)) ?_
    refine .arithmetic ?_
    intro v a no
    have k0 : v .z = 0 := a (fun v => v .z = 0) (.tail _ (.head _))
    refine no (fun v => v (.s .z) = rep f (v .z) (v (.s .z))) (.head _) ?_
    change v (.s .z) = rep f (v .z) (v (.s .z))
    rw [k0]; rfl
  · -- variables: k' = 0, k = 1, x = 2
    refine .fresh (a:=.ar fun v => v .z = rep f (v (.s (.s .z))) (v (.s (.s (.s .z))))) (.tail _ (.head _)) ?_
    -- variables: y = 0, k' = 1, k = 2, x = 3
    refine .useAt (d:=2) (a:=.neg (.ex n (.ar fun v => graph f (v (.s .z)) (v .z)))) .z fit
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) ?_
    refine .dn (d:=1) (a:=.ex n (.ar fun v => graph f (v (.s .z)) (v .z))) fit (.head _) ?_
    refine .fresh (.head _) ?_
    -- variables: z = 0, y = 1, k' = 2, k = 3, x = 4
    refine .useAt (d:=0) (a:=.ar fun v => v .z = rep f (v (.s (.s (.s .z)))) (v (.s (.s (.s (.s (.s .z)))))))
      .z fit ?_ ?_
    · exact (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    refine .arithmetic ?_
    intro v a no
    have hz : v .z = f (v (.s .z)) := a (fun v => graph f (v (.s .z)) (v .z)) (.tail _ (.head _))
    have hy : v (.s .z) = rep f (v (.s (.s (.s .z)))) (v (.s (.s (.s (.s .z))))) :=
      a (fun v => v (.s .z) = rep f (v (.s (.s (.s .z)))) (v (.s (.s (.s (.s .z)))))) (by mem0)
    have hk : v (.s (.s .z)) = v (.s (.s (.s .z)))+1 :=
      a (fun v => v (.s (.s .z)) = v (.s (.s (.s .z)))+1) (by mem0)
    refine no (fun v => v .z = rep f (v (.s (.s .z))) (v (.s (.s (.s (.s .z)))))) (.head _) ?_
    change v .z = rep f (v (.s (.s .z))) (v (.s (.s (.s (.s .z)))))
    rw [hk,hz,hy]; rfl

/-- The calculus proves f_j total, with weight 11+j. -/
theorem tot (j : Nat) : Der 4 (11+j) [(bound (graph (fgh j))).neg] := by
  induction j with
  | zero => exact tot_zero.mono (by decide)
  | succ j ih =>
    refine Der.mono (.cut (bound (graph (fgh j))) (d:=11) (d':=11+j) fit (tot_step (fgh j)) ?_) (by omega)
    refine ih.thin (Nat.le_refl _) ?_
    intro a h
    obtain rfl := List.mem_singleton.mp h
    exact .head _
end FiniteTypes

namespace BBZ.Free
open FiniteTypes

/-- Every level of the hierarchy, with one explicit threshold for each. -/
theorem fgh_le_B (j : Nat) : ∀ i, 2*j+73 ≤ i → fgh j i ≤ B i := by
  intro i hi
  obtain ⟨w,l,e⟩ := Der.witness (tot j) i (by omega)
  exact (show w = fgh j i from e) ▸ l

end BBZ.Free
