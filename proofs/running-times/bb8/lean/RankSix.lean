-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Recursion
import Eight

namespace RankSix
open Recursion Recursion.Cfg

def pairBits (w : Word) : List Bool :=
  w.flatMap fun b => [b,true]
def bits (w : Word) (n : Nat) :=
  pairBits (units w n) ++ Eight.pairV ++ [false,true,true]

theorem physical_input :
    Eight.run Eight.eight 1148 Eight.blank =
    ⟨Eight.Q.F,24,(bits (ranks (units edge 1) 6) 0).reverse,false,[]⟩ := by
  rw [Eight.actual_seed]; decide

-- j=1 is the four-separator baseline; j=2 is the eight-state machine's seed.
def rank (j : Nat) := 2*(j+1)
def first (j p : Nat) := iter (f (rank j)) p 0
def middle (j p : Nat) := iter (f (4*first j p)) (j+3) 0
def last (j p : Nat) := f (4*middle j p+1) (first j p)
def score (j p : Nat) := 16*last j p + 8*middle j p + 24

theorem middle_pos (j p : Nat) : 0 < middle j p := by
  exact pos_iter _ (f_pos _) (j+2) _ (f_pos _ 0)

theorem to_terminal (j p : Nat) :
    Reach (run (ranks (units edge p) (rank j)) 0) (done (last j p) (4*middle j p)) := by
  let x := first j p
  let y := middle j p
  have h₁ := blocks (rank j) p edge 0
  change Reach _ (run (ranks edge (rank j)) x) at h₁
  have fb₁ := Reach.feedback (rank j) x (by unfold rank; omega)
  rw [show 2*rank j+8 = 4*(j+3) by unfold rank; omega] at fb₁
  have h₂ := blocks (4*x) (j+3) (ranks edge 1) 0
  rw [ranks_add, Nat.add_comm 1 (4*x)] at h₂
  change Reach _ (run (ranks edge (4*x+1)) y) at h₂
  have fb₂ := Reach.feedback (4*x+1) y (by omega)
  have h₃ := blocks (4*y) (2*x+2) (us (ranks edge 1) 2) 0
  rw [rank_next] at h₃
  simp only [units, us_add] at h₃
  rw [show 2+4*(2*x+2) = 2*(4*x+1)+8 by omega] at h₃
  have hy : 0 < y := middle_pos j p
  exact h₁.trans (fb₁.trans (h₂.trans (fb₂.trans (h₃.trans (Reach.finish _ _ (by omega))))))

private theorem iter_hyper (k m : Nat) : 2*iter (f k) m 0+4 = H k (m+2) := by
  cases k with
  | zero =>
    have h (n t : Nat) : iter (f 0) n t = n+t := by
      induction n generalizing t with
      | zero => simp [iter]
      | succ n ih => rw [iter, ih]; change n+(t+1)=n+1+t; omega
    rw [h]; simp [H]; omega
  | succ k =>
    have h := iter_scale (f (k+1)) (H k) (hyper k) m 0
    simpa only [H, iter, H_small, Nat.mul_zero, Nat.zero_add] using h

theorem constants (j p : Nat) :
    2*first j p+4 = H (rank j) (p+2) ∧
    2*middle j p+4 = H (2*(2*first j p+4)-8) (j+5) ∧
    2*last j p+4 = H (2*(2*middle j p+4)-8) (2*first j p+4) := by
  have idx (n : Nat) : 2*(2*n+4)-8 = 4*n := by omega
  rw [idx,idx]
  exact ⟨iter_hyper _ _,iter_hyper _ _,hyper _ _⟩

theorem terminal_weight (j p : Nat) :
    4 + (16*last j p+18) + 2 + 1 + (2*(4*middle j p)-1) = score j p ∧
    score j p = 8*(2*last j p+4)+4*(2*middle j p+4)-24 := by
  have h := middle_pos j p
  unfold score
  omega

-- These elementary inequalities follow the argument of the earlier Seed module.
private theorem iter_last (g : Nat → Nat) (m t : Nat) :
    iter g (m+1) t = g (iter g m t) := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih => exact ih (g t)

private theorem from_steps (g : Nat → Nat) (h : ∀ n, g n < g (n+1))
    {m n : Nat} (hmn : m < n) : g m < g n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ n by omega)
  induction d with
  | zero => exact h m
  | succ d ih => exact Nat.lt_trans (ih (by omega)) (h _)

private theorem iter_lower (g : Nat → Nat) (hg : ∀ n, n < g n) (m t : Nat) :
    m+t ≤ iter g m t := by
  induction m generalizing t with
  | zero => simp [iter]
  | succ m ih =>
    change m+1+t ≤ iter g m (g t)
    have a := ih (g t)
    have b := hg t
    omega

private theorem grows (k n : Nat) : n < f k n := by
  induction k generalizing n with
  | zero => simp [f]
  | succ k ih =>
    change n < iter (f k) (2*n+2) 0
    have h := iter_lower (f k) ih (2*n+2) 0
    omega

private theorem iter_strict (g : Nat → Nat) (hg : ∀ n, n < g n) {a b : Nat}
    (h : a < b) : iter g a 0 < iter g b 0 := by
  apply from_steps (fun i => iter g i 0) _ h
  intro i
  exact (iter_last g i 0).symm ▸ hg (iter g i 0)

private theorem arg_strict (k : Nat) {a b : Nat} (h : a < b) : f k a < f k b := by
  cases k with
  | zero => simp [f]; omega
  | succ k => exact iter_strict (f k) (grows k) (by omega : 2*a+2 < 2*b+2)

private theorem rank_strict (n : Nat) {a b : Nat} (h : a < b) : f a n < f b n := by
  apply from_steps (fun k => f k n) _ h
  intro k
  change f k n < iter (f k) ((2*n+1)+1) 0
  rw [iter_last]
  apply arg_strict
  have t := iter_lower (f k) (grows k) (2*n+1) 0
  omega

private theorem compare_phases (a b c x y z : Nat)
    (ha : a = f 4 0) (hb : b = f (4*a+1) 1) (hc : c = f (4*b+1) a)
    (hx : x = f 6 0) (hy : y = iter (f (4*x)) 5 0) (hz : z = f (4*y+1) x) :
    16*c+8*b+24 < 16*z+8*y+24 := by
  have hax : a < x := by rw [ha,hx]; exact rank_strict 0 (by decide : 4 < 6)
  have h₁ := rank_strict 1 (by omega : 4*a+1 < 4*x+1)
  have h₂ := iter_strict (f (4*x)) (grows _) (by decide : 4 < 5)
  rw [rank_one] at h₂
  have hby : b < y := by rw [hb,hy]; exact Nat.lt_trans h₁ h₂
  have h₃ := rank_strict a (by omega : 4*b+1 < 4*y+1)
  have hcz : c < z := by rw [hc,hz]; exact Nat.lt_trans h₃ (arg_strict _ hax)
  omega

private theorem x2 : first 2 1 = f 6 0 := by
  rw [first,iter_one,show rank 2=6 by rfl]
private theorem y2 : middle 2 1 = iter (f (4*first 2 1)) 5 0 := by
  rw [middle,show 2+3=5 by rfl]
private theorem z2 : last 2 1 = f (4*middle 2 1+1) (first 2 1) := rfl

private theorem compare_raw : 16*c+8*b+24 < 16*last 2 1+8*middle 2 1+24 :=
 
  compare_phases a b c (first 2 1) (middle 2 1) (last 2 1) a_def b_def c_def
    x2 y2 z2

private theorem score_eq (j p : Nat) : score j p = 16*last j p+8*middle j p+24 := rfl
theorem beats_m3 : 16*c+8*b+24 < score 2 1 :=
  Eq.mpr (congrArg (fun v => 16*c+8*b+24 < v) (score_eq 2 1)) compare_raw

theorem six_constants :
    2*first 2 1+4 = H 6 3 ∧ H 6 3 = H 5 4 ∧
    2*middle 2 1+4 = H (2*(2*first 2 1+4)-8) 7 ∧
    2*last 2 1+4 = H (2*(2*middle 2 1+4)-8) (2*first 2 1+4) := by
  obtain ⟨ha,hb,hc⟩ := constants 2 1
  have three (k : Nat) : H (k+1) 3 = H k 4 := by
    change iter (H k) (2+1) 1 = _
    rw [iter_last]
    change H k (H (k+1) 2) = _
    rw [(H_small (k+1)).2]
  exact ⟨ha,three 5,hb,hc⟩

#print axioms physical_input
#print axioms to_terminal
#print axioms six_constants
#print axioms terminal_weight
#print axioms beats_m3
end RankSix
