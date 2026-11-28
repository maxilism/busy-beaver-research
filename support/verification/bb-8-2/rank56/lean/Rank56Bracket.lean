-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Record

/- Three consecutive-input bounds for the rank-56 register score.
   W is Ketchersid's diagonal in the convention used by ScoreBound. -/
namespace Rank56Bracket

open Recursion (H iter)
abbrev W := ScoreBound.fw

private theorem iter_last (g : Nat → Nat) (i x : Nat) :
    iter g (i+1) x = g (iter g i x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih (g x)

private theorem arrow_step (k n : Nat) : H (k+1) (n+1) = H k (H (k+1) n) :=
  iter_last (H k) n 1

private theorem twice (k n : Nat) : 2*n ≤ H k n := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k lower =>
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      cases n with
      | zero => rw [(Recursion.H_small _).1]; decide
      | succ n =>
        rw [arrow_step]
        have := lower (H (k+1) (n+1))
        omega

private theorem arg_mono (k : Nat) {a b : Nat} (hab : a ≤ b) : H k a ≤ H k b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step b _ ih =>
    apply Nat.le_trans ih
    cases k with
    | zero => simp [H]; omega
    | succ k =>
      rw [arrow_step]
      have := twice k (H (k+1) b)
      omega

private theorem operand_three (r : Nat) : H (r+1) 3 = H r 4 := by
  rw [show 3 = 2+1 by decide, arrow_step, (Recursion.H_small (r+1)).2]

private theorem rank_four {a b : Nat} (hab : a ≤ b) : H a 4 ≤ H b 4 := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step b _ ih =>
    exact Nat.le_trans ih (operand_three b ▸ arg_mono (b+1) (by decide : 3 ≤ 4))

private theorem four_steps {r : Nat} (hr : 0 < r) (n : Nat) :
    16*H r n ≤ H r (n+4) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have grow (t : Nat) : 2*H (k+1) t ≤ H (k+1) (t+1) := by
    rw [arrow_step]
    exact twice k _
  change 16*H (k+1) n ≤ H (k+1) (n+4)
  have : 2*H (k+1) n ≤ H (k+1) (n+1) := grow n
  have : 2*H (k+1) (n+1) ≤ H (k+1) (n+2) := grow (n+1)
  have : 2*H (k+1) (n+2) ≤ H (k+1) (n+3) := grow (n+2)
  have : 2*H (k+1) (n+3) ≤ H (k+1) (n+4) := grow (n+3)
  omega

private theorem iter_growth {g : Nat → Nat} (hg : ∀ x, 0 < x → x < g x)
    (n x : Nat) (hx : 0 < x) : x+n ≤ iter g n x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change x+(n+1) ≤ iter g n (g x)
    have h := hg x hx
    have := ih (g x) (by omega)
    omega

private theorem level_grows (k : Nat) : ∀ x, 0 < x → x < ScoreBound.F k x := by
  induction k with
  | zero => intro x _; exact Nat.lt_succ_self _
  | succ k ih =>
    intro x hx
    change x < iter (ScoreBound.F k) x x
    have := iter_growth ih x x hx
    omega

private theorem below_level (r : Nat) : ∀ k n, r < k → 0 < n → H r n ≤ ScoreBound.F k n := by
  induction r with
  | zero =>
    intro k n hk hn
    cases k with
    | zero => omega
    | succ k =>
      change 2*n ≤ iter (ScoreBound.F k) n n
      have := iter_growth (level_grows k) n n hn
      omega
  | succ r lower =>
    intro k n hk hn
    cases k with
    | zero => omega
    | succ k =>
      have lift (i : Nat) : H (r+1) i ≤ iter (ScoreBound.F k) i n := by
        induction i with
        | zero => exact hn
        | succ i ih =>
          rw [arrow_step, iter_last]
          apply Nat.le_trans (arg_mono r ih)
          apply lower k _ (by omega)
          have := iter_growth (level_grows k) i n hn
          omega
      exact lift n

private theorem diagonal_lower (l : Nat) : 2*W l+4 ≤ H l 4 := by
  have h := Record.diagonal l
  have eq : 2*Recursion.f (l+1) 0+4 = H l 4 := Recursion.hyper l 0
  rw [← eq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 4

/-- The same estimate controls each evaluation in the register score. -/
theorem evaluation_bounds {l r u h : Nat} (hl : l ≤ r) (hu : r < u)
    (hr : 0 < r) (hh : 4 ≤ h) (room : h+4 ≤ u) :
    2*W l+4 ≤ H r h ∧ 16*H r h ≤ W u := by
  exact ⟨Nat.le_trans (diagonal_lower l) (Nat.le_trans (rank_four hl) (arg_mono r hh)),
    Nat.le_trans (four_steps hr h) (Nat.le_trans (arg_mono r room) (below_level r u u hu (by omega)))⟩

/-- At rank 56, and at every rank at least four, the first operand above the diagonal is four. -/
theorem operand_threshold {r h : Nat} (hr : 4 ≤ r) : W r < H r h ↔ 4 ≤ h := by
  constructor
  · intro above
    by_cases enough : 4 ≤ h
    · exact enough
    · have below : H r 3 ≤ W r := by
        cases r with
        | zero => omega
        | succ k =>
          rw [operand_three]
          exact Nat.le_trans (arg_mono k hr) (below_level k (k+1) (k+1) (by omega) (by omega))
      have := Nat.le_trans (arg_mono r (by omega : h ≤ 3)) below
      omega
  · intro enough
    have := Nat.le_trans (diagonal_lower r) (arg_mono r enough)
    omega

private theorem diag_mono {l u : Nat} (hu : 4 ≤ u) (hlt : l < u) : W l < W u := by
  have low := diagonal_lower l
  have high : H l 4 ≤ W u :=
    Nat.le_trans (arg_mono l hu) (below_level l u u hlt (by omega))
  omega

private theorem feedback_rank {r h : Nat} (hr : 0 < r) (hh : 4 ≤ h) (room : h+4 ≤ r+1) :
    let s := H r h
    W r < 2*s-8 ∧ 2*s-8+1 < W (r+1) := by
  have hw : r < W r := level_grows r r hr
  obtain ⟨lo,hi⟩ := evaluation_bounds (Nat.le_refl r) (Nat.lt_succ_self r) hr hh room
  change 16*H r h ≤ W (r+1) at hi
  dsimp only
  omega

private theorem score_bounds (i a b c s : Nat) (hi : 7 ≤ i) (ha : a = H i 4)
    (hb : b = H (2*a-8) 32) (hc : c = H (2*b-8) a) (hs : s = 8*c+4*b-24) :
    let q := 2*a-8
    let r := 2*b-8
    (W r < s ∧ s < W (r+1)) ∧
    (W (W q) < s ∧ s < W (W (q+1))) ∧
    (W (W (W i)) < s ∧ s < W (W (W (i+1)))) := by
  dsimp only
  have aBig : 64 ≤ a := by
    rw [ha]
    exact Nat.le_trans (by decide : 64 ≤ H 2 4) (rank_four (by omega : 2 ≤ i))
  let q := 2*a-8
  let r := 2*b-8
  change b = H q 32 at hb
  change c = H r a at hc
  have qpos : 0 < q := by dsimp [q]; omega
  have qRoom : 32+4 ≤ q+1 := by dsimp [q]; omega
  have qLow : W i < q ∧ q+1 < W (i+1) := by
    dsimp [q]; rw [ha]; exact feedback_rank (by omega) (by decide) (by omega)
  have rLow : W q < r ∧ r+1 < W (q+1) := by
    dsimp [r]; rw [hb]; exact feedback_rank qpos (by decide) qRoom
  have wq : q < W q := level_grows q q qpos
  have aq : a+4 ≤ q := by dsimp [q]; omega
  have rRoom : a+4 ≤ r+1 := by omega
  have rpos : 0 < r := by omega
  have wr : r < W r := level_grows r r rpos
  obtain ⟨clo,chi⟩ := evaluation_bounds (Nat.le_refl r) (Nat.lt_succ_self r)
    rpos (by omega : 4 ≤ a) rRoom
  rw [← hc] at clo chi
  change 16*c ≤ W (r+1) at chi
  have br : b ≤ r := by dsimp [r] at rpos ⊢; omega
  have single : W r < s ∧ s < W (r+1) := by omega
  have doubleLo := diag_mono (by omega : 4 ≤ r) rLow.1
  have doubleHi := diag_mono (by omega : 4 ≤ W (q+1)) rLow.2
  have double : W (W q) < s ∧ s < W (W (q+1)) :=
    ⟨Nat.lt_trans doubleLo single.1, Nat.lt_trans single.2 doubleHi⟩
  have wwq : W (W i) < W q := diag_mono (by dsimp [q]; omega) qLow.1
  have wwi : W (q+1) < W (W (i+1)) := diag_mono (by omega) qLow.2
  have tripleLo := diag_mono (by omega : 4 ≤ W q) wwq
  have tripleHi := diag_mono (by omega : 4 ≤ W (W (i+1))) wwi
  exact ⟨single, double, Nat.lt_trans tripleLo double.1, Nat.lt_trans double.2 tripleHi⟩

/-- The two adjacent input indices are identified at each of the three scales. -/
theorem three_brackets :
    let a := H 56 4
    let q := 2*a-8
    let b := H q 32
    let r := 2*b-8
    let s := RankSix.score 27 2
    (W r < s ∧ s < W (r+1)) ∧
    (W (W q) < s ∧ s < W (W (q+1))) ∧
    (W (W (W 56)) < s ∧ s < W (W (W 57))) :=
  let a := H 56 4
  let b := H (2*a-8) 32
  let c := H (2*b-8) a
  score_bounds 56 a b c (RankSix.score 27 2) (by decide) rfl rfl rfl Record.exact_score

theorem rank56_bracket :
    W (W (W 56)) < RankSix.score 27 2 ∧ RankSix.score 27 2 < W (W (W 57)) :=
  three_brackets.2.2

private theorem one_block_score :
    let a := H 56 3
    let b := H (2*a-8) 32
    let c := H (2*b-8) a
    RankSix.score 27 1 = 8*c+4*b-24 := by
  obtain ⟨ha,hb,hc⟩ := RankSix.constants 27 1
  change 2*RankSix.first 27 1+4 = H 56 3 at ha
  change 2*RankSix.middle 27 1+4 = H (2*(2*RankSix.first 27 1+4)-8) 32 at hb
  rw [(RankSix.terminal_weight 27 1).2, hc, hb, ha]

/-- With one D block at the same physical rank the score is in the preceding interval. -/
theorem one_block_bracket :
    W (W (W 55)) < RankSix.score 27 1 ∧ RankSix.score 27 1 < W (W (W 56)) :=
  let a := H 56 3
  let b := H (2*a-8) 32
  let c := H (2*b-8) a
  (score_bounds 55 a b c (RankSix.score 27 1) (by decide)
    (operand_three 55) rfl rfl one_block_score).2.2

#print axioms three_brackets
#print axioms operand_threshold
#print axioms one_block_bracket
end Rank56Bracket
