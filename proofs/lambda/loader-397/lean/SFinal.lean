-- maxilism | CC BY 4.0 for original contributions
import SData

/- The whole view of a joined book realizes the closed guards. For
   comparisons the closed relation already puts the upper label in the
   field, even on its strict branch (by endpoint closure in a witness).
   Thus there is no need to align two tags by equality transport. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {i t : Lev} {h : Ctx} {Γ : Hyps h} {M P : Nat}
variable {B : V h (book (cell t))} {R : Rule (cell t)} {z z' : V h (cell t)}

private theorem widthPt (w : scale R+1000 ≤ M) (B : V h (book (cell t))) (z : V h (cell t)) :
    sz ((pt B z).iffF (member R z)) ≤ M := by
  have := ptSize B z; have := memberSize R z
  rw [sz_iff]; unfold scale at w; simp only [typeSlot] at *; omega

private theorem permitField (x : V h (pwr i)) (u : Le (pwr i) t) (w : scale R+1000 ≤ M)
    (j : joined R B ∈ Γ) : RPrv M P 16 Γ (((whole B).permit x).iffF (field R u x)) := by
  rw [View.permit,dite_eq_left (High.raiseSlot u),levelEq (toLevel _ _ (High.raiseSlot u)) u]
  have v := more_mem (cell t) j
  rw [Form.up,joinedRen] at v
  unfold field
  apply RPrv.iffI
  · refine RPrv.exE (.head _) (RPrv.exHere (RPrv.andE (.head _) (RPrv.andI (.hyp (.head _)) ?_)))
    refine RPrv.have' _ (widthPt w (.s B) .z) (joinPt (.tail _ (.tail _ (.tail _ (.tail _ v)))) .z) ?_
    exact RPrv.iff1 (.head _) (.hyp (.tail _ (.tail _ (.head _))))
  · refine RPrv.exE (.head _) (RPrv.exHere (RPrv.andE (.head _) (RPrv.andI (.hyp (.head _)) ?_)))
    refine RPrv.have' _ (widthPt w (.s B) .z) (joinPt (.tail _ (.tail _ (.tail _ (.tail _ v)))) .z) ?_
    exact RPrv.iff2 (.head _) (.hyp (.tail _ (.tail _ (.head _))))

theorem permitFinal (x : V h i) (w : scale R+1000 ≤ M) (j : joined R B ∈ Γ) :
    RPrv M P 200 Γ (((whole B).permit x).iffF (High.allowed (Guard.carrier (guards R) i) x)) := by
  cases i with
  | n => exact .iffI (.hyp (.head _)) (.hyp (.head _))
  | pwr i =>
    rw [Guard.carrier]
    by_cases l : typeSlot (pwr i) ≤ typeSlot t
    · rw [guardsAt R (toLevel _ _ l),domainAt]
      exact (permitField x _ w j).mono (by decide)
    · rw [View.permit,dite_eq_right l,guards,dite_eq_right l]
      exact .iffI (.hyp (.head _)) (.hyp (.head _))

private theorem edgeEnd (w : scale R+1000 ≤ M) (e : edge R z z' ∈ Γ) :
    RPrv M P 21 Γ (member R z') := by
  unfold edge at e
  unfold member
  refine RPrv.exE e (RPrv.exHere (RPrv.andE (.head _) (RPrv.andI (.hyp (.head _)) ?_)))
  refine RPrv.have' ((pt .z (.s z)).conj (pt .z (.s z'))) ?_ (RPrv.andE (.head _) ?_) ?_
  · have := ptSize (.z : V (book (cell t)::h) (book (cell t))) (.s z)
    have := ptSize (.z : V (book (cell t)::h) (book (cell t))) (.s z')
    rw [sz]; unfold scale at w; simp only [typeSlot] at *; omega
  · exact endsOf (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
  · exact RPrv.andE (.head _) (.hyp (.tail _ (.head _)))

private theorem lexFinal (w : scale R+1000 ≤ M) (j : joined R B ∈ Γ) (e : labelLe R z z' ∈ Γ) :
    RPrv M P 27 Γ ((whole B).lex z z') := by
  refine RPrv.andI ?_ ?_
  · refine RPrv.have' _ (widthPt w B z') ((joinPt j z').mono (by decide)) ?_
    refine RPrv.iff2 (.head _) (RPrv.orE (.tail _ e) ?_ (RPrv.andE (.head _) (.hyp (.tail _ (.head _)))))
    exact edgeEnd w (.head _)
  · refine RPrv.orE e (RPrv.orL ?_) (RPrv.andE (.head _) (RPrv.orR (.hyp (.head _))))
    refine RPrv.have' _ ?_ ((joinLt (.tail _ j) z z').mono (by decide)) ?_
    · have := ltSize B z z'; have := edgeSize R z z'
      rw [sz_iff]; unfold scale at w; simp only [typeSlot] at *; omega
    exact RPrv.iff2 (.head _) (.hyp (.tail _ (.head _)))

/-- Transfer a closed comparison without assuming permission for either point. -/
theorem cmpFinalOfPrecedes (x y : V h (pwr i)) (u : Le (pwr i) t) (w : scale R+1000 ≤ M)
    (j : joined R B ∈ Γ) (p : precedes R u x y ∈ Γ) : RPrv M P 35 Γ ((whole B).cmp x y) := by
  rw [View.cmp,dite_eq_left (High.raiseSlot u),levelEq (toLevel _ _ (High.raiseSlot u)) u]
  have v := more_mem (cell t) (more_mem (cell t) j)
  simp only [Form.up,joinedRen] at v
  unfold precedes at p
  refine RPrv.exE p (RPrv.exHere (RPrv.exE (.head _) (RPrv.exHere ?_)))
  refine RPrv.andE (.head _) (RPrv.andI (.hyp (.head _)) (RPrv.andE (.tail _ (.head _))
    (RPrv.andI (.hyp (.head _)) ?_)))
  exact lexFinal w (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ v)))))) (.tail _ (.head _))

theorem cmpFinal (x y : V h (pwr i)) (u : Le (pwr i) t) (w : scale R+1000 ≤ M)
    (j : joined R B ∈ Γ) (_a : (whole B).permit y ∈ Γ) (p : precedes R u x y ∈ Γ) :
    RPrv M P (500*typeSlot t+5000) Γ ((whole B).cmp x y) :=
  (cmpFinalOfPrecedes x y u w j p).mono (by omega)

#print axioms permitFinal
#print axioms cmpFinalOfPrecedes
#print axioms cmpFinal
end FiniteTypes.Birth
