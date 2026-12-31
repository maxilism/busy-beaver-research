-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import AxTransport
set_option autoImplicit false
namespace BBZ.DOne.ColdReader
open Phys

section
variable [Ladder]
theorem pre_nil (o n k : Nat) (f : Nat → Nat) (I x : Nat) :
    prename o n (sh o (Row.mk k [] f)) I x = if x < I then x else n*x := by
  unfold prename
  change List.foldl _ _ (shade o []) = _
  rw [shade_nil]; rfl
end
/-- Radix 2. Height 1 has label 4. Height 0 has the unused label 1. -/
@[reducible] def small : Ladder := ⟨fun _ j => if j = 0 then 4 else 1,fun _ => by split <;> decide⟩

theorem small_ok : (∀ k, 0 < k → k < 2 → @RunG small 2 k [] 2 (small.lab 2 (lev 2 k))) ∧
    @RunG small 2 2 [] 2 256 := by
  letI := small
  constructor
  · intro k a b
    obtain rfl : k = 1 := by omega
    exact .next .done .zero
  · refine .next .done (.next (m:=16) ?_ .zero)
    change SweepG 2 0 _ 2 [Row.mk 1 [] id] 2 16
    refine .invoke (z:=16) rfl ⟨by decide,?_,?_⟩ (by decide) ?_ .done
    · intro j a b
      obtain rfl : j = 1 := by
        have : lev 2 1 = 0 := rfl
        change lev 2 1 < j at a
        omega
      rw [pre_nil]; rfl
    · intro s m; cases m
    · refine .next (m:=4) ?_ .zero
      change SweepG 2 0 _ 2 [Row.mk 1 [] (prename 2 2 (sh 2 (Row.mk 1 [] id)) 4)] 2 4
      refine .reject ?_ .done
      change 2*4 ≤ prename 2 2 (sh 2 (Row.mk 1 [] id)) 4 4
      rw [pre_nil]; decide
#print axioms small_ok
end BBZ.DOne.ColdReader
