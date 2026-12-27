-- maxilism | CC BY 4.0 for original contributions
import Single

/- Two applications of the level-two lower bound suffice to pay
   for one template, including the choice of all its parameters. -/
set_option autoImplicit false
namespace BBZ.DOne
open FiniteTypes BBZ.Free

theorem leafCost (K H : Nat) : 100000*(K+H+100)^2 ≤ fgh 60 (K+H+1000) := by
  let n := K+H+1000
  have l : 500*n ≤ fgh 2 n :=
    Nat.le_trans (Nat.mul_le_mul_left 500 (Nat.le_mul_of_pos_right _ (by omega))) (f2_big (by omega))
  have b : 100000*(K+H+100)^2 ≤ 500*(fgh 2 n * fgh 2 n) := by
    rw [Nat.pow_two,show 100000 = 500*200 by rfl,Nat.mul_assoc 500,← Nat.mul_assoc 200]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have q : 100000*(K+H+100)^2 ≤ fgh 3 n :=
    Nat.le_trans b (Nat.le_trans (f2_big (by omega)) (fgh_two (by omega)))
  exact Nat.le_trans q (fgh_lvl (by decide) (by omega))

#print axioms leafCost
end BBZ.DOne
