-- maxilism | CC BY 4.0 for original contributions
import HighDomain

/- Coverage at index k forces either m ≤ k or a cell at k. A second
   length-k description of the same graph rules out that cell. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}
variable {S : Form [t]} {p q : V g (word t)} {m k : VN g}

theorem lengthLE (w : limit S + 40 ≤ M) (a : graph S p m ∈ Γ) (b : graph S p k ∈ Γ) :
    RPrv M P (100*typeSlot t+328) Γ (leN m k) := by
  have h : sz (Form.ex t (fiber S p m k)) ≤ M := by
    have r := fiberSize S p m k
    simp only [sz]; unfold limit at r w; omega
  refine RPrv.have' _ h ((completeAt a k).mono (by omega)) ?_
  refine RPrv.exE (.head _) ?_
  unfold fiber readAt present
  refine RPrv.andE (.head _) (RPrv.orE (.tail _ (.head _)) (.hyp (.head _)) ?_)
  refine RPrv.exE (.head _) (RPrv.andE (.head _) ?_)
  refine RPrv.have' (ltN (.s (.s k)) (.s (.s k))) (Nat.zero_le _) ?_ ?_
  · refine keyBound w ?_ (.head _) (.tail _ (.head _))
    exact .tail _ (.tail _ (.tail _ (graphUp (cell t) (.tail _ (.tail _ (.tail _ (.tail _
      (graphUp t (.tail _ b)))))))))
  · exact RPrv.arithF fun _ r => Nat.lt_irrefl _ (r _ (.head _))

theorem uniqueLength (w : limit S + 40 ≤ M) (a : graph S p m ∈ Γ) (b : graph S p k ∈ Γ) :
    RPrv M P (100*typeSlot t+360) Γ (eqF m k) := by
  refine RPrv.have' (leN m k) (Nat.zero_le _) ((lengthLE w a b).mono (by omega)) ?_
  refine RPrv.have' (leN k m) (Nat.zero_le _)
    ((lengthLE w (.tail _ b) (.tail _ a)).mono (by omega)) ?_
  exact RPrv.arith fun _ r => Nat.le_antisymm (r _ (.tail _ (.head _))) (r _ (.head _))

theorem graphMove (w : limit S + 40 ≤ M) (e : same p q ∈ Γ) (a : graph S p m ∈ Γ) :
    RPrv M P (2*limit S+70) Γ (graph S q m) := by
  let f := graph S (.z : V (word t::g) (word t)) (.s m)
  have r (x : V g (word t)) : f.atV x = graph S x m := by
    simp only [f,Form.atV,graphRen]; rfl
  have l : typeSlot (word t) + 6 ≤ M := by
    simp only [typeSlot]; unfold limit at w; omega
  have d : dep f ≤ limit S + 27 := Nat.le_trans (dep_sz _) (graphSize _ _ _)
  rw [← r p] at a
  rw [← r q]
  exact (eqMove f (x:=p) (y:=q) l e a).mono (by omega)

#print axioms uniqueLength
#print axioms graphMove
end FiniteTypes.Ordered.High
