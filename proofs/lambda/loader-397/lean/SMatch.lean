-- maxilism | CC BY 4.0 for original contributions
import SData

/- A matching pair of views admits exactly the same arguments.
   Agreement on the column of the later label suffices for comparison.
   Neither linearity nor membership of the earlier label is required. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {h : Ctx} {i t : Lev} {M P : Nat} {Γ : Hyps h} {S T : View t h}

private theorem worksUp (e : works S T ∈ Γ) :
    works (S.ren (wk (cell t))) (T.ren (wk (cell t))) ∈ more (cell t) Γ := by
  have a := more_mem (cell t) e
  rwa [Form.up,worksRen] at a

private theorem hasWidth (S T : View t h) (z : V h (cell t)) (w : 7*typeSlot t+1000 ≤ M) :
    sz ((S.has z).iffF (T.has z)) ≤ M := by
  have := S.hasSize z; have := T.hasSize z; rw [sz_iff]; omega

theorem permitMatch (x : V h i) (w : 7*typeSlot t+1000 ≤ M) (e : works S T ∈ Γ) :
    RPrv M P 200 Γ ((S.permit x).iffF (T.permit x)) := by
  cases i with
  | n => exact RPrv.iffI (.hyp (.head _)) (.hyp (.head _))
  | pwr i =>
    simp only [View.permit]
    split
    · apply RPrv.iffI
      · refine RPrv.exE (.head _) (RPrv.exHere (RPrv.andE (.head _) (RPrv.andI (.hyp (.head _)) ?_)))
        have a := worksUp (Γ:=S.permit x::Γ) (.tail _ e)
        simp only [View.permit,dite_eq_left ‹typeSlot (pwr i) ≤ typeSlot t›] at a
        refine RPrv.have' _ (hasWidth _ _ .z w)
          ((worksAt _ _ .z (.tail _ (.tail _ (.tail _ a)))).mono (by decide)) ?_
        exact RPrv.iff1 (.head _) (.hyp (.tail _ (.tail _ (.head _))))
      · refine RPrv.exE (.head _) (RPrv.exHere (RPrv.andE (.head _) (RPrv.andI (.hyp (.head _)) ?_)))
        have a := worksUp (Γ:=T.permit x::Γ) (.tail _ e)
        simp only [View.permit,dite_eq_left ‹typeSlot (pwr i) ≤ typeSlot t›] at a
        refine RPrv.have' _ (hasWidth _ _ .z w)
          ((worksAt _ _ .z (.tail _ (.tail _ (.tail _ a)))).mono (by decide)) ?_
        exact RPrv.iff2 (.head _) (.hyp (.tail _ (.tail _ (.head _))))
    · exact RPrv.iffI (.hyp (.head _)) (.hyp (.head _))

private theorem columnMatch (x y : V h (cell t)) (e : works S T ∈ Γ)
    (p : RPrv M P 2 Γ (S.has y)) :
    RPrv M P 12 Γ ((lt S.base x y).iffF (lt T.base x y)) := by
  refine RPrv.andE e (RPrv.allE (.tail _ (.head _)) y ?_)
  simp only [Form.atV,impRen,agreeRen,View.hasRen,View.renRen]
  rw [S.renId (thenR (wk (cell t)) (plug y)) (fun _ => rfl)]
  refine RPrv.impE (.head _) ?_ (RPrv.andE (.head _) ?_)
  · exact (p.thin fun _ i => .tail _ (.tail _ (.tail _ i))).mono (by decide)
  · exact (colsAt (.tail _ (.head _)) x).mono (by decide)

private theorem lexMatch (x y : V h (cell t)) (w : 7*typeSlot t+1000 ≤ M) (e : works S T ∈ Γ) :
    RPrv M P 30 Γ ((S.lex x y).iffF (T.lex x y)) := by
  have u : sz ((lt S.base x y).iffF (lt T.base x y)) ≤ M := by
    have := ltSize S.base x y; have := ltSize T.base x y
    rw [sz_iff]; simp only [cell,typeSlot] at *; omega
  refine RPrv.have' _ (hasWidth S T y w) ((worksAt S T y e).mono (by decide)) ?_
  apply RPrv.iffI
  · refine RPrv.andE (.head _) (RPrv.andI (RPrv.iff1 (.tail _ (.tail _ (.tail _ (.head _)))) (.hyp (.head _))) ?_)
    refine RPrv.have' _ u ?_ (RPrv.orE (.tail _ (.tail _ (.head _))) ?_ (RPrv.orR (.hyp (.head _))))
    · exact (columnMatch x y (.tail _ (.tail _ (.tail _ (.tail _ e)))) (.hyp (.head _))).mono (by decide)
    · exact RPrv.orL (RPrv.iff1 (.tail _ (.head _)) (.hyp (.head _)))
  · refine RPrv.andE (.head _) (RPrv.andI (RPrv.iff2 (.tail _ (.tail _ (.tail _ (.head _)))) (.hyp (.head _))) ?_)
    refine RPrv.have' _ u ?_ (RPrv.orE (.tail _ (.tail _ (.head _))) ?_ (RPrv.orR (.hyp (.head _))))
    · exact (columnMatch x y (.tail _ (.tail _ (.tail _ (.tail _ e))))
        (RPrv.iff2 (.tail _ (.tail _ (.tail _ (.head _)))) (.hyp (.head _)))).mono (by decide)
    · exact RPrv.orL (RPrv.iff2 (.tail _ (.head _)) (.hyp (.head _)))

private theorem lexWidth (S T : View t h) (x y : V h (cell t)) (w : 7*typeSlot t+1000 ≤ M) :
    sz ((S.lex x y).iffF (T.lex x y)) ≤ M := by
  have := S.lexSize x y; have := T.lexSize x y; rw [sz_iff]; omega

theorem cmpMatch (x y : V h i) (w : 7*typeSlot t+1000 ≤ M) (e : works S T ∈ Γ) :
    RPrv M P 200 Γ ((S.cmp x y).iffF (T.cmp x y)) := by
  cases i with
  | n => exact RPrv.iffI (.hyp (.head _)) (.hyp (.head _))
  | pwr i =>
    simp only [View.cmp]
    split
    · have u := lexWidth ((S.ren (wk (cell t))).ren (wk (cell t)))
        ((T.ren (wk (cell t))).ren (wk (cell t))) (.s .z) .z w
      apply RPrv.iffI
      · refine RPrv.exE (.head _) (RPrv.exHere (RPrv.exE (.head _) (RPrv.exHere ?_)))
        refine RPrv.andE (.head _) (RPrv.andI (.hyp (.head _)) ?_)
        refine RPrv.andE (.tail _ (.head _)) (RPrv.andI (.hyp (.head _)) ?_)
        refine RPrv.have' _ u ?_ ?_
        · refine (lexMatch (.s .z) .z w ?_).mono (by decide)
          exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (worksUp (.tail _ (worksUp (.tail _ e))))))))
        · exact RPrv.iff1 (.head _) (.hyp (.tail _ (.tail _ (.head _))))
      · refine RPrv.exE (.head _) (RPrv.exHere (RPrv.exE (.head _) (RPrv.exHere ?_)))
        refine RPrv.andE (.head _) (RPrv.andI (.hyp (.head _)) ?_)
        refine RPrv.andE (.tail _ (.head _)) (RPrv.andI (.hyp (.head _)) ?_)
        refine RPrv.have' _ u ?_ ?_
        · refine (lexMatch (.s .z) .z w ?_).mono (by decide)
          exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (worksUp (.tail _ (worksUp (.tail _ e))))))))
        · exact RPrv.iff2 (.head _) (.hyp (.tail _ (.tail _ (.head _))))
    · exact RPrv.iffI (.hyp (.head _)) (.hyp (.head _))

#print axioms permitMatch
#print axioms cmpMatch
end FiniteTypes.Birth
