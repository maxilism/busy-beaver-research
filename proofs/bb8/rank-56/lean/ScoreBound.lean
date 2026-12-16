-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import RankSix

namespace ScoreBound
open Recursion (H iter H_small)

-- The zero and successor equations for iter agree with Coq's Defs.iter.
private theorem iter_last (g : Nat → Nat) (n x : Nat) :
    iter g (n+1) x = g (iter g n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (g x)

-- BB8/verify_m8/Defs.v, f and f_omega. H k n is its arrow k 2 n.
def F : Nat → Nat → Nat
  | 0, n => n+1
  | k+1, n => iter (F k) n n
def fw (n : Nat) := F n n

private theorem step (k n : Nat) : H (k+1) (n+1) = H k (H (k+1) n) :=
  iter_last (H k) n 1

private theorem twice (k n : Nat) : 2*n ≤ H k n := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k lower =>
    induction n with
    | zero => exact Nat.zero_le _
    | succ n prev =>
      cases n with
      | zero => rw [(H_small (k+1)).1]; decide
      | succ n =>
        rw [step]
        have := lower (H (k+1) (n+1))
        omega

private theorem arg_mono (k : Nat) {a b : Nat} (h : a ≤ b) : H k a ≤ H k b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step b _ ih =>
    apply Nat.le_trans ih
    cases k with
    | zero => simp [H]; omega
    | succ k => rw [step]; have := twice k (H (k+1) b); omega

private theorem rank_mono {k r : Nat} (h : k ≤ r) (n : Nat) (hn : 0 < n) :
    H k n ≤ H r n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step r _ ih =>
    apply Nat.le_trans ih
    cases n with
    | zero => omega
    | succ t =>
      cases t with
      | zero => rw [(H_small r).1, (H_small (r+1)).1]; decide
      | succ t =>
        rw [step r (t+1)]
        apply arg_mono
        have := twice (r+1) (t+1)
        omega

private theorem double_step {r : Nat} (hr : 0 < r) (t : Nat) :
    2*H r t ≤ H r (t+1) := by
  cases r with
  | zero => omega
  | succ k => rw [step]; exact twice _ _

private theorem four_steps {r : Nat} (hr : 0 < r) (t : Nat) :
    16*H r t ≤ H r (t+4) := by
  have := double_step hr t
  have : 2*H r (t+1) ≤ H r (t+2) := double_step hr (t+1)
  have : 2*H r (t+2) ≤ H r (t+3) := double_step hr (t+2)
  have : 2*H r (t+3) ≤ H r (t+4) := double_step hr (t+3)
  omega

-- One finite F level above an arrow rank suffices on positive inputs.
private theorem arrow_le_F (k x : Nat) (hx : 0 < x) : H k x ≤ F (k+1) x := by
  induction k generalizing x with
  | zero =>
    have add (n a : Nat) : iter (F 0) n a = a+n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iter_last, ih]; rfl
    change 2*x ≤ iter (F 0) x x
    rw [add]; omega
  | succ k lower =>
    have lift (t : Nat) : H (k+1) t ≤ iter (F (k+1)) t x := by
      induction t with
      | zero => exact hx
      | succ t ih =>
        rw [step, iter_last]
        apply Nat.le_trans (arg_mono k ih)
        apply lower
        have pos := arg_mono (k+1) (Nat.zero_le t)
        change 1 ≤ H (k+1) t at pos
        omega
    exact lift x

private theorem diagonal {k t n : Nat} (hk : k < n) (ht : 0 < t) (h : t ≤ n) :
    H k t ≤ fw n := by
  cases n with
  | zero => omega
  | succ m =>
    exact Nat.le_trans (rank_mono (by omega : k ≤ m) t ht)
      (Nat.le_trans (arg_mono m h) (arrow_le_F m (m+1) (by omega)))

private theorem compare (a b c : Nat) (ha : a = H 6 3)
    (hb : b = H (2*a-8) 7) (hc : c = H (2*b-8) a) :
    12*H 37 3+59 < 8*c+4*b-24 ∧ 8*c+4*b-24 < fw (fw (fw 12)) := by
  have large : 24 ≤ a := by
    rw [ha]
    exact Nat.le_trans (by decide : 24 ≤ H 3 3) (rank_mono (by decide) 3 (by decide))
  have ab : a ≤ b := calc
    a = H 6 3 := ha
    _ ≤ H (2*a-8) 3 := rank_mono (by omega) 3 (by decide)
    _ ≤ H (2*a-8) 7 := arg_mono _ (by decide)
    _ = b := hb.symm
  have bc : b ≤ c := calc
    b = H (2*a-8) 7 := hb
    _ ≤ H (2*b-8) 7 := rank_mono (by omega) 7 (by decide)
    _ ≤ H (2*b-8) a := arg_mono _ (by omega)
    _ = c := hc.symm
  constructor
  · have h := Nat.le_trans (four_steps (by decide : 0 < 37) 3)
      (rank_mono (by omega : 37 ≤ 2*a-8) 7 (by decide))
    have := twice 37 3
    omega
  · have first : 2*a ≤ fw 12 := by
      rw [ha]
      exact Nat.le_trans (double_step (by decide : 0 < 6) 3) (diagonal (by decide) (by decide) (by decide))
    have second : 2*b ≤ fw (fw 12) := by
      rw [hb]
      exact Nat.le_trans (double_step (by omega : 0 < 2*a-8) 7)
        (diagonal (by omega) (by decide) (by omega))
    have last := Nat.le_trans (four_steps (by omega : 0 < 2*b-8) a)
      (diagonal (by omega : 2*b-8 < fw (fw 12)) (by omega) (by omega))
    omega

theorem productivity_comparison :
    12*H 37 3+59 < RankSix.score 2 1 ∧ RankSix.score 2 1 < fw (fw (fw 12)) := by
  obtain ⟨ha, _, hb, hc⟩ := RankSix.six_constants
  rw [(RankSix.terminal_weight 2 1).2]
  exact compare _ _ _ ha hb hc

#print axioms productivity_comparison
end ScoreBound
