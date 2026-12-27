-- maxilism | CC BY 4.0 for original contributions
import EData

/- Agreement transfers an action's proposed output between any two
   matching views. At a prior point the proposed output is the point
   itself. At a complete book it is a fresh label. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g : Ctx} {t : Lev} {A : Act t} {K M P d : Nat} {Γ : Hyps g}

private theorem transfer {S T : View t g} {x : V g (cell t)}
    (p : Local A K M P d) (w : A.size + 500 ≤ M) (l : lin S.base ∈ Γ) (r : lin T.base ∈ Γ)
    (i : works S T ∈ Γ) (e : A.run S x ∈ Γ) : RPrv M P (d+3) Γ (A.run T x) := by
  refine RPrv.have' ((A.run S x).iffF (A.run T x)) ?_
    ((p.stable x l r i).mono (by omega)) (.iff1 (.head _) (.hyp (.tail _ e)))
  have := A.bound S x
  have := A.bound T x
  rw [sz_iff]; omega

theorem Local.laws (p : Local A K M P d) (w : A.size + 500 ≤ M) :
    Laws A.prior A.next M P (d+50) := by
  constructor
  · intro g Γ B U x y l r i e f
    rw [A.priorAt] at e f
    refine RPrv.have' (A.run (before U y) x) (Nat.le_trans (A.bound _ _) (by omega)) ?_ ?_
    · exact (transfer (S:=before B x) (T:=before U y) p w l r i e).mono (by omega)
    · exact (p.unique (S:=before U y) (.tail _ r) (.head _) (.tail _ f)).mono (by omega)
  · intro g Γ B U x l r i e
    rw [A.priorAt] at e ⊢
    exact (transfer (S:=before B x) (T:=before U x) p w l r i e).mono (by omega)
  · intro g Γ B U c l r i e
    rw [A.nextAt] at e
    rw [A.priorAt]
    exact (transfer (S:=whole B) (T:=before U c) p w l r i e).mono (by omega)

theorem Local.emit {B : V g (book (cell t))} (p : Local A K M P d) (l : lin B ∈ Γ)
    (e : fires A (whole B) ∈ Γ) : RPrv M P (d+5) Γ (fresh A.next B) := by
  have lu := more_mem (cell t) l
  rw [Form.up,linRen] at lu
  refine RPrv.exE e (RPrv.exHere (RPrv.andI ?_ ?_))
  · rw [A.nextAt]; exact .hyp (.head _)
  · exact (p.new (S:=whole (.s B)) (x:=.z) (.tail _ lu) (.head _)).mono (by omega)

#print axioms Local.laws
#print axioms Local.emit
end FiniteTypes.Birth
