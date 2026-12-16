import RankSix
import ClockArithmetic

namespace ClockArithmetic
open Recursion

private theorem iter_gain {g : Nat → Nat} (h : ∀ x, x+1 ≤ g x) (n x : Nat) :
    x+n ≤ iter g n x := by
  induction n generalizing x with
  | zero => simp [iter]
  | succ n ih => rw [iter]; have a := ih (g x); have b := h x; omega

/-- Every register evaluation exceeds both its level and its argument, with
one unit of growth charged for each iteration. -/
theorem level_gain (k x : Nat) : k+x+1 ≤ f k x := by
  induction k generalizing x with
  | zero => simp [f]
  | succ k ih =>
    have grows (y : Nat) : y+1 ≤ f k y := by have := ih y; omega
    change k+1+x+1 ≤ iter (f k) (2*x+1) (f k 0)
    have one := ih 0
    have rest := iter_gain grows (2*x+1) (f k 0)
    omega

theorem publishedRanks :
    120 ≤ 4*RankSix.middle 27 2 ∧ 4*RankSix.middle 27 2 ≤ RankSix.last 27 2 := by
  have grows (y : Nat) : y+1 ≤ f (4*RankSix.first 27 2) y := by
    have h := level_gain (4*RankSix.first 27 2) y
    omega
  have first := iter_gain grows 30 0
  change 30 ≤ RankSix.middle 27 2 at first
  have last := level_gain (4*RankSix.middle 27 2+1) (RankSix.first 27 2)
  change _ ≤ RankSix.last 27 2 at last
  omega

theorem publishedReducedClock {t f T : Nat}
    (strip : 32*(RankSix.last 27 2)^2 ≤ t+256*(RankSix.last 27 2))
    (finish : 96*(RankSix.last 27 2)^2 +
        64*(4*RankSix.middle 27 2-1)*(RankSix.last 27 2) ≤ f) (elapsed : t+f ≤ T) :
    (RankSix.score 27 2)^2 < 2*T := by
  obtain ⟨hr,hz⟩ := publishedRanks
  have h := reducedClock (by omega : 40 ≤ 4*RankSix.middle 27 2) hz strip finish elapsed
  have esc (j p : Nat) : RankSix.score j p =
      16*RankSix.last j p + 2*(4*RankSix.middle j p)+24 := by
    unfold RankSix.score
    rw [←Nat.mul_assoc]
  rw [esc]
  exact h

#print axioms publishedRanks
#print axioms publishedReducedClock
end ClockArithmetic

namespace ClockArithmetic

/-- The form furnished directly by adding the two final counted M3 segments. -/
theorem combinedClock {r z n : Nat} (hr : 16 ≤ r) (hz : r ≤ z)
    (budget : 32*z^2 + (96*z^2+144*(r-1)*z) ≤ n+256*z) :
    (16*z+2*r+24)^2 < 2*n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hr
  subst z
  subst r
  rw [show 16+e-1 = 15+e by omega] at budget
  have positive : (16*(16+e+d)+2*(16+e)+24)^2+1+512*(16+e+d) ≤
      2*(32*(16+e+d)^2+(96*(16+e+d)^2+144*(15+e)*(16+e+d))) := by
    grind
  omega

theorem publishedCombinedClock {n : Nat}
    (budget : let z := RankSix.last 27 2
              let r := 4*RankSix.middle 27 2
              32*z^2 + (96*z^2+144*(r-1)*z) ≤ n+256*z) :
    (RankSix.score 27 2)^2 < 2*n := by
  obtain ⟨hr,hz⟩ := publishedRanks
  have h := combinedClock (by omega : 16 ≤ 4*RankSix.middle 27 2) hz budget
  have esc (j p : Nat) : RankSix.score j p =
      16*RankSix.last j p + 2*(4*RankSix.middle j p)+24 := by
    unfold RankSix.score
    rw [←Nat.mul_assoc]
  rw [esc]
  exact h

#print axioms publishedCombinedClock
end ClockArithmetic
