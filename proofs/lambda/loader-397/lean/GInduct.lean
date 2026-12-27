-- maxilism | CC BY 4.0 for original contributions
import GPlan
import UInd

/- Only saturated rank is bounded at a source induction rule. -/
set_option autoImplicit false
namespace FiniteTypes.Guard
open Lev BBZ.Free
variable {g : Ctx} {K H M P d e : Nat} {Γ Δ : Hyps g} {A : Domain}

theorem passInduct (a : Form (n::g)) (x : VN g) (b : Fit K (tr a))
    (i : (a.atV x).neg ∈ Γ) (h : g.length ≤ H)
    (m : ∀ i, sz (A i)+8*K+8*H+200 ≤ M)
    (p : Pass A K H M P e d (zeroF .z::a.neg::more n Γ))
    (q : Pass A K H M P e d (succF (.s .z) .z::a.up n::(a.ren (keepArg n n)).neg::more n (more n Γ))) :
    Pass A K H M P e (d+1) Γ := by
  intro Δ w
  have l := m n
  have r := rankRel A (M:=M-(8*K+8*H+200)) (fun i => by have := m i; omega) a
  have v := w.get i
  rw [rel,← relAt] at v
  have s := q ((((w.num.num.cons (a.ren (keepArg n n)).neg).cons (a.up n)).cons (succF (.s .z) .z)))
  rw [← relUp,show rel A (a.ren (keepArg n n)).neg = (rel A (a.ren (keepArg n n))).neg from rfl,← relRen] at s
  refine RTree.taller (RTree.generalInduct (rel A a) x ?_ ?_ v (p ((w.num.cons a.neg).cons (zeroF .z))) s) ?_
  · have := b.1; unfold wid; omega
  · have := b.2; unfold wid; omega
  · rw [costSucc]; omega

#print axioms passInduct
end FiniteTypes.Guard
