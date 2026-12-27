-- maxilism | CC BY 4.0 for original contributions
import Born

/- A single-template allowance need not depend on P or on the length
   of the list. The common birth budget also absorbs the quadratic
   overhead of combining up to K+3+2^d actions. -/
set_option autoImplicit false
namespace BBZ.DOne
open FiniteTypes BBZ.Free

private theorem linearCost {x : Nat} (h : 100 ≤ x) : 500*x ≤ fgh 2 x :=
  Nat.le_trans (Nat.mul_le_mul_left 500 (Nat.le_mul_of_pos_right _ (by omega))) (f2_big h)

theorem singleCost (K P d : Nat) :
    let W := fgh 60 (K+2*d+1000)
    200*(K+3)+2000 ≤ W ∧ 2*d ≤ W ∧ 5000*(W+(K+3+2^d)+100)^2 ≤ birthBudget K P d := by
  intro W
  have hw : 500*(K+2*d+1000) ≤ W :=
    Nat.le_trans (linearCost (by omega)) (fgh_lvl (by decide) (by omega))
  refine ⟨by omega,by omega,?_⟩
  let n := K+P+2*d+2^d+1000
  let b := fgh 60 n
  let s := W+(K+3+2^d)+100
  have := Nat.zero_le (2^d)
  have nb : n ≤ b := fgh_ge _ _
  have wb : W ≤ b := fgh_mono 60 (by omega)
  have lb : 500*b ≤ fgh 2 b := linearCost (by omega)
  have sq : 5000*s^2 ≤ 500*(fgh 2 b * fgh 2 b) := by
    rw [Nat.pow_two,show 5000 = 500*10 by rfl,Nat.mul_assoc 500,← Nat.mul_assoc 10]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have q : 5000*s^2 ≤ fgh 3 b :=
    Nat.le_trans sq (Nat.le_trans (f2_big (by omega)) (fgh_two (by omega)))
  exact Nat.le_trans q (Nat.le_trans (fgh_lvl (j:=60) (by decide) (by omega))
    (Nat.le_trans (fgh_two (by omega)) (fgh_lvl (by decide) (by omega))))

#print axioms singleCost
end BBZ.DOne
