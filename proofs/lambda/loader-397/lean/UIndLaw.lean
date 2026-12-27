-- maxilism | CC BY 4.0 for original contributions
import UIndGuard

/- The universally guarded predicate holds at every number by the
   restricted induction rule, since it is closed in all other variables. -/
set_option autoImplicit false
namespace FiniteTypes.UInd
open Lev BBZ.Free
variable {g h : Ctx} {K P : Nat} {Γ : Hyps h}

theorem guardBase (a : Form (n::g)) (x : VN h) (f : r a + 2*g.length + 10 < K)
    (w : high g < K) (z : high h < K) (b : zeroF x ∈ Γ) (i : (out (guard a) x).neg ∈ Γ) :
    RTree K P (7+2*g.length) Γ := by
  refine bindI (guard a) x i (by rw [rGuard]; omega) w z ?_
  intro l ρ τ Θ t m j
  rw [guardAt] at j
  refine impFail j (by rw [rRen,rPrem]; omega) (by rw [rRen]; omega) t ?_
  exact baseClash a ρ (τ x) (by omega) t (.tail _ (.tail _ (m _ b))) (.head _) (.tail _ (.head _))

theorem guardStep (a : Form (n::g)) (x y : VN h) (f : r a + 2*g.length + 10 < K)
    (w : high g < K) (z : high h < K) (s : succF x y ∈ Γ) (u : out (guard a) x ∈ Γ)
    (i : (out (guard a) y).neg ∈ Γ) : RTree K P (13+4*g.length) Γ := by
  have rg : r (guard a) + 2*g.length < K := by rw [rGuard]; omega
  refine .taller (bindI (d:=13+2*g.length) (guard a) y i rg w z ?_) (by omega)
  intro l ρ τ Θ t m j
  rw [guardAt] at j
  have e := m _ u
  rw [outRen] at e
  refine bindE (guard a) ρ (τ x) e rg t ?_
  rw [guardAt]
  have rp : r ((prem a).ren ρ) < K := by rw [rRen,rPrem]; omega
  refine impFail (.tail _ j) rp (by rw [rRen]; omega) t ?_
  refine mp (.tail _ (.tail _ (.head _))) (.head _) rp (by rw [rRen]; omega) t ?_
  exact stepClash a ρ (τ x) (τ y) (by omega) t (.tail _ (.tail _ (.tail _ (.tail _ (m _ s)))))
    (.tail _ (.head _)) (.head _) (.tail _ (.tail _ (.head _)))

/-- The closed guarded induction axiom, instantiated at x. -/
theorem law (a : Form (n::g)) (x : VN h) (f : r a + 2*g.length + 10 < K)
    (w : high g < K) (z : high (n::h) < K) (i : (out (guard a) x).neg ∈ Γ) :
    RTree K P (14+4*g.length) Γ := by
  let A := out (guard a) (.z : VN (n::h))
  have fi : Fit K (tr A) := ⟨show r A < K by rw [show A = _ from rfl,rOut,rGuard]; omega,z⟩
  have ix : (A.atV x).neg ∈ Γ := by
    rw [Form.atV,show A = _ from rfl,outRen]; exact i
  refine .taller (RTree.induction (d:=13+4*g.length) A x (outLow _) fi ix ?_ ?_) (by omega)
  · exact .taller (guardBase a .z f w z (.head _) (.tail _ (.head _))) (by omega)
  · simp only [A,Form.up,outRen]
    exact guardStep a (.s .z) .z f w (by simp only [high] at z ⊢; omega)
      (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))

#print axioms law
end FiniteTypes.UInd
