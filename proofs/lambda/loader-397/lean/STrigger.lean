-- maxilism | CC BY 4.0 for original contributions
import SLoop
import SMin

/- Existence at one permitted tuple is enough to trigger the loop.
   Each minimization takes place in the original ambient context. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g h : Ctx} {t : Lev} {M P d : Nat} {Γ : Hyps h}
variable {B : V h (book (cell t))} {R : Rule (cell t)}

theorem loopTrigger (F : Prog t g) (ρ : Ren g h) (u : high g ≤ typeSlot t)
    (w : scale R+budget F+high h+20*h.length+2000 ≤ M) (j : joined R B ∈ Γ) (v : valid R B ∈ Γ)
    (a : permits (whole B) ρ Γ M P) (b : RPrv M P d Γ (ready F (whole B) ρ)) :
    RPrv M P (max d (2000*scale R+100*h.length+20000) + 5*g.length) Γ (fires (close (loop F)) (whole B)) := by
  induction g generalizing d with
  | nil =>
    have e : @thenR [] h (cell t::h) ρ (wk (cell t)) = @High.nilR (cell t::h) := by
      funext k x; cases x
    rw [ready,e] at b
    rw [loop]
    exact b.mono (by omega)
  | cons i g ih =>
    let σ : Ren g h := fun x => ρ (.s x)
    have e : @put g h i σ (ρ .z) = @ρ := by funext k x; cases x <;> rfl
    rw [high] at u
    have h₁ := amountBound F
    have h₂ := bindBudget F
    have step : RPrv M P (max d (2000*scale R+100*h.length+20000)+2) Γ (ready (bind F) (whole B) σ) := by
      refine RPrv.have' (ready F (whole B) (put σ (ρ .z))) ?_ ?_ ?_
      · refine Nat.le_trans (readySize _ _ _) ?_
        unfold amount at h₁; omega
      · rw [e]; exact b.mono (by omega)
      refine RPrv.have' ((whole B).permit (ρ .z)) ?_
        (((a .z).thin fun _ m => .tail _ m).mono (by omega)) ?_
      · refine Nat.le_trans (View.permitSize _ _) ?_
        unfold amount at h₁; omega
      exact (bindReady (R:=R) F σ (ρ .z) (by omega) (by omega) (.tail _ (.tail _ j)) (.tail _ (.tail _ v))
        (.head _) (.tail _ (.head _))).mono (by omega)
    have tail : permits (whole B) σ Γ M P := fun x => a (.s x)
    rw [loop]
    exact (ih (bind F) σ (by omega) (by omega) tail step).mono (by rw [List.length_cons]; omega)

#print axioms loopTrigger
end FiniteTypes.Birth
