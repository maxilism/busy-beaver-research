-- maxilism | CC BY 4.0 for original contributions
import SBind

/- Remove a list of parameters, from left to right. Each step eliminates
   one coordinate. No lower-level tuple coding is required. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g h : Ctx} {t : Lev} {W : Nat} {F : Prog t g}

def loop : {g : Ctx} → Prog t g → Prog t []
  | [], F => F
  | _::_, F => loop (bind F)

def close (F : Prog t []) : Act t where
  run S z := F.run S High.nilR z
  ren S z σ := by
    rw [F.ren]
    have e : @thenR [] _ _ High.nilR σ = @High.nilR _ := by funext k v; cases v
    rw [e]
  size := F.size
  bound S z := F.bound _ _ _

def budget (F : Prog t g) := max (7*typeSlot t+high g+200) F.size + 13*g.length

theorem amountBound {i : Lev} (F : Prog t (i::g)) : amount F ≤ budget F := by
  unfold budget amount; simp only [high]; omega

theorem bindBudget {i : Lev} (F : Prog t (i::g)) : budget (bind F) ≤ budget F := by
  have e : (bind F).size = amount F+13 := rfl
  simp only [budget,e,amount,high,List.length_cons]; omega

theorem loopSize (F : Prog t g) : (loop F).size ≤ budget F := by
  induction g with
  | nil => rw [loop,budget]; omega
  | cons _ _ f => exact Nat.le_trans (f (bind F)) (bindBudget F)

def permits (S : View t h) (ρ : Ren g h) (Γ : Hyps h) (M P : Nat) :=
  ∀ {i : Lev} (x : V g i), RPrv M P 300 Γ (S.permit (ρ x))

#print axioms loopSize
end FiniteTypes.Birth
