-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import FullClock

namespace PublishedClock
open Eight RankClock

private theorem length_bound (L : Nat) : L+2 ≤ 2^(L+1) := by
  induction L with
  | zero => decide
  | succ L ih =>
    rw [Nat.pow_succ]
    omega

/-- The last rank-one rewrites and the terminal operation already exceed half
    the square of the population. P counts all moves before these rewrites. -/
private theorem final_operations {T P L r z : Nat} (hr : r ≤ z)
    (length : z+2 = 2^(L+1))
    (clock : T+296*L = P+128*z^2+(208*r+768)*z+140*r+372) :
    (16*z+2*r+24)^2 < 2*T := by
  have short := length_bound L
  rw [← length] at short
  have split : (208*r+768)*z = (208*r+464)*z+304*z := by grind
  rw [split] at clock
  have time : 128*z^2+(208*r+464)*z+140*r+372 ≤ T := by omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  have difference :
      (16*(r+d)+2*r+24)^2 + (348*r^2+344*r+168+(352*r+160)*d) =
      2*(128*(r+d)^2+(208*r+464)*(r+d)+140*r+372) := by grind
  omega

private theorem at_exact_time {T population : Nat}
    (first : FirstHalt Record.standard T)
    (timed : ∃ t, FirstHalt Record.standard t ∧ population^2 < 2*t)
    (result : ∃ u, FirstHalt Record.standard u ∧ (atTime u).q = .Z ∧
      BB.ones (atTime u) = population) :
    FirstHalt Record.standard T ∧ (atTime T).q = .Z ∧
      BB.ones (atTime T) = population ∧ (BB.ones (atTime T))^2 < 2*T := by
  obtain ⟨t, timed_halt, lower⟩ := timed
  obtain ⟨u, final_halt, state, score⟩ := result
  cases unique_first first timed_halt
  cases unique_first first final_halt
  exact ⟨first, state, score, by rw [score]; exact lower⟩

private theorem rank56_lower :
    ∃ t, FirstHalt Record.standard t ∧ (RankSix.score 27 2)^2 < 2*t := by
  obtain ⟨t, P, L, _, first, _, _, length, clock⟩ := published_exact_suffix
  have lower := final_operations (Suffix.final_rank_le 27 2) length clock
  have score_formula (j p : Nat) : RankSix.score j p =
      16*RankSix.last j p+2*(4*RankSix.middle j p)+24 := by
    unfold RankSix.score
    rw [← Nat.mul_assoc]
  rw [← score_formula] at lower
  exact ⟨t, first, lower⟩

/-- On the published blank tape, the first entry into Z occurs at the exact
    recursively specified time and leaves the published number of ones. -/
theorem rank56_time :
    let T := totalClock 27 2
    FirstHalt Record.standard T ∧ (atTime T).q = .Z ∧
      BB.ones (atTime T) = RankSix.score 27 2 ∧ (BB.ones (atTime T))^2 < 2*T :=
  @at_exact_time (totalClock 27 2) (RankSix.score 27 2)
    exact_blank_clock rank56_lower published_first

#print axioms rank56_time
end PublishedClock
