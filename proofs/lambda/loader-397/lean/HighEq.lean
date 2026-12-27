-- maxilism | CC BY 4.0 for original contributions
import Append

/- Equality at each level of the restricted calculus. Substitution uses
   structural transport and never collects a formula with arbitrary support. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g} {x y z : V g t}

theorem eqRefl (x : V g t) : RPrv M P 5 Γ (Eqv x x) := by
  cases t with
  | n => exact .arith fun _ _ => rfl
  | pwr k => exact .allI (.iffI (.hyp (.head _)) (.hyp (.head _)))

theorem eqSymm (i : Eqv x y ∈ Γ) : RPrv M P 9 Γ (Eqv y x) := by
  cases t with
  | n => exact .arith fun _ r => Eq.symm (r _ i)
  | pwr k => exact RPrv.flipSame i

theorem eqTrans (i : Eqv x y ∈ Γ) (j : Eqv y z ∈ Γ) : RPrv M P 13 Γ (Eqv x z) := by
  cases t with
  | n => exact .arith fun _ r => Eq.trans (r _ i) (r _ j)
  | pwr k =>
    apply RPrv.allI
    apply RPrv.iffI
    · refine RPrv.setE (S:=.s y) (a:=.mem (.s (.s z)) .z)
        (.tail _ (more_mem k j)) .z ?_
      exact RPrv.setE (S:=.s x) (a:=.mem (.s (.s y)) .z)
        (.tail _ (more_mem k i)) .z (.hyp (.head _))
    · refine RPrv.setI (S:=.s x) (a:=.mem (.s (.s y)) .z)
        (.tail _ (more_mem k i)) .z ?_
      exact RPrv.setI (S:=.s y) (a:=.mem (.s (.s z)) .z)
        (.tail _ (more_mem k j)) .z (.hyp (.head _))

theorem eqMove (a : Form (t::g)) (w : typeSlot t + 6 ≤ M)
    (i : Eqv x y ∈ Γ) (p : a.atV x ∈ Γ) : RPrv M P (2*dep a+10) Γ (a.atV y) := by
  cases t with
  | n => exact RPrv.replace a x y i p
  | pwr k =>
    refine RPrv.have' (same y x) (by rw [sz_same]; simp only [typeSlot] at w; omega)
      ((RPrv.flipSame i).mono (by omega)) ?_
    have e : Agree (same y x::Γ) (plug x) (plug y) := by
      constructor
      · intro v; cases v; rfl
      · intro j v
        cases v with
        | z => exact Or.inr ⟨.tail _ i,.head _⟩
        | s v => exact Or.inl rfl
    exact (RPrv.transport a _ _ e (.tail _ p)).mono (by omega)

#print axioms eqMove
end FiniteTypes.Ordered.High
