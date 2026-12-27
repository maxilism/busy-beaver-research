-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import SEndgame
import SPath

/- Instantiate the numerical endgame using the scheduler path bounds. -/
set_option autoImplicit false
namespace BBZ.DOne.Sched
open FiniteTypes Loader

theorem stepOfSupports {i y : Nat} (b : Supports i y) : Step i y := by
  constructor
  · intro K P d R p h
    exact sizeWitness p i h b
  · intro m j h l
    exact fghBound m j i h l b

theorem sixteen (trees : RestrictedBd) {x : Nat → Nat} (h1 : 99 ≤ x 1)
    (step : ∀ j, 1 ≤ j → j < 16 → Supports (x j) (x (j+1))) :
    Returns number ∧ number < x 16 :=
  sixteenBy trees h1 (fun j l h _ => stepOfSupports (step j l h))

#print axioms sixteen
end BBZ.DOne.Sched
