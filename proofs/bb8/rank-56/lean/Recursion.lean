-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Std

/- Each letter of a word denotes a pair of tape cells: false is 01, true is 11.
   BB.interpret in Interpret.lean realizes the four register rules on tape.
   Done denotes the displayed prehalt family, parameterized by n and k. -/
namespace Recursion

abbrev Word := List Bool
def us (w : Word) (n : Nat) := w ++ List.replicate n false
def vs (w : Word) (n : Nat) := w ++ List.replicate n true
def units (w : Word) (n : Nat) := us w (4*n)
def ranks (w : Word) (k : Nat) := vs w (2*k)
def edge : Word := [true, false]

@[simp] theorem us_zero (w : Word) : us w 0 = w := by simp [us]
@[simp] theorem vs_zero (w : Word) : vs w 0 = w := by simp [vs]
@[simp] theorem us_add (w : Word) (a b : Nat) : us (us w a) b = us w (a+b) := by
  simp [us, List.append_assoc]
@[simp] theorem vs_add (w : Word) (a b : Nat) : vs (vs w a) b = vs w (a+b) := by
  simp [vs, List.append_assoc]
@[simp] theorem units_zero (w : Word) : units w 0 = w := by simp [units]
@[simp] theorem ranks_zero (w : Word) : ranks w 0 = w := by simp [ranks]
@[simp] theorem units_add (w : Word) (a b : Nat) :
    units (units w a) b = units w (a+b) := by simp [units, Nat.mul_add]
@[simp] theorem ranks_add (w : Word) (a b : Nat) :
    ranks (ranks w a) b = ranks w (a+b) := by simp [ranks, Nat.mul_add]

inductive Cfg where
  | run (w : Word) (n : Nat)
  | done (n k : Nat)

open Cfg
inductive Reach : Cfg → Cfg → Prop where
  | refl (s) : Reach s s
  | trans : Reach s t → Reach t z → Reach s z
  | inc (w n) : Reach (run (units w 1) n) (run w (n+1))
  | raise (w k n) : Reach (run (ranks (units w 1) (k+1)) n)
      (run (ranks (units (ranks w 1) (2*n+2)) k) 0)
  | feedback (k n) : 0 < k → Reach (run (ranks edge k) n)
      (run (ranks (us (ranks edge 1) (2*k+8)) (4*n)) 0)
  | finish (k n) : 0 < k → Reach (run (ranks (us (ranks edge 1) 2) k) n) (done n k)

def iter (g : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | m+1, a => iter g m (g a)

def f : Nat → Nat → Nat
  | 0, n => n+1
  | k+1, n => iter (f k) (2*n+2) 0

theorem blocks (k : Nat) : ∀ m w n, Reach (run (ranks (units w m) k) n)
    (run (ranks w k) (iter (f k) m n)) := by
  induction k with
  | zero =>
    intro m
    induction m with
    | zero => intro w n; simp [iter, Reach.refl]
    | succ m ih =>
      intro w n
      have tail := ih w (n+1)
      simp only [ranks_zero] at tail
      simpa only [ranks_zero, units_add, iter, f] using (Reach.inc (units w m) n).trans tail
  | succ k lower =>
    intro m
    induction m with
    | zero => intro w n; simp [iter, Reach.refl]
    | succ m ih =>
      intro w n
      have first := Reach.raise (units w m) k n
      have middle := lower (2*n+2) (ranks (units w m) 1) 0
      have one := Reach.trans first middle
      rw [ranks_add, Nat.add_comm 1 k] at one
      simpa [iter, f] using Reach.trans one (ih w (f (k+1) n))

theorem pos_iter (g : Nat → Nat) (hg : ∀ t, 0 < g t) :
    ∀ m t, 0 < t → 0 < iter g m t := by
  intro m
  induction m with
  | zero => simp [iter]
  | succ m ih => intro t _; exact ih (g t) (hg t)

theorem f_pos (k n : Nat) : 0 < f k n := by
  induction k generalizing n with
  | zero => simp [f]
  | succ k ih => exact pos_iter (f k) ih (2*n+1) (f k 0) (ih 0)

def a := f 4 0
def b := f (4*a+1) 1
def c := f (4*b+1) a

theorem a_def : a = f 4 0 := rfl
theorem b_def : b = f (4*a+1) 1 := rfl
theorem c_def : c = f (4*b+1) a := rfl
theorem iter_one (g : Nat → Nat) (n : Nat) : iter g 1 n = g n := rfl
theorem rank_one (k : Nat) : iter (f k) 4 0 = f (k+1) 1 := rfl
theorem rank_next (k n : Nat) : iter (f k) (2*n+2) 0 = f (k+1) n := rfl

theorem three_phases (a b c : Nat) (ha : iter (f 4) 1 0 = a)
    (hb : iter (f (4*a)) 4 0 = b) (hc : iter (f (4*b)) (2*a+2) 0 = c)
    (bp : 0 < b) : Reach (run (ranks (units edge 1) 4) 0) (done c (4*b)) := by
  have first := blocks 4 1 edge 0
  rw [ha] at first
  have fb1 := Reach.feedback 4 a (by decide)
  have second := blocks (4*a) 4 (ranks edge 1) 0
  rw [hb, ranks_add, Nat.add_comm 1 (4*a)] at second
  have fb2 := Reach.feedback (4*a+1) b (by omega)
  have third := blocks (4*b) (2*a+2) (us (ranks edge 1) 2) 0
  rw [hc] at third
  simp only [units, us_add] at third
  rw [show 2+4*(2*a+2) = 2*(4*a+1)+8 by omega] at third
  exact first.trans (fb1.trans (second.trans (fb2.trans (third.trans (Reach.finish _ _ (by omega))))))

theorem blank_seed_to_terminal : Reach (run (ranks (units edge 1) 4) 0) (done c (4*b)) :=
  three_phases a b c ((iter_one _ _).trans a_def.symm)
    ((rank_one _).trans b_def.symm) ((rank_next _ _).trans c_def.symm)
    (b_def.symm ▸ f_pos (4*a+1) 1)

-- Base 2, with H 0 the auxiliary doubling function.
def H : Nat → Nat → Nat
  | 0, x => 2*x
  | k+1, x => iter (H k) x 1

theorem H_small (k : Nat) : H k 1 = 2 ∧ H k 2 = 4 := by
  induction k with
  | zero => decide
  | succ k ih => simp [H, iter, ih.1, ih.2]

theorem iter_scale (g h : Nat → Nat) (hgh : ∀ n, 2*g n+4 = h (2*n+4)) :
    ∀ m n, 2*iter g m n+4 = iter h m (2*n+4) := by
  intro m
  induction m with
  | zero => simp [iter]
  | succ m ih => intro n; simpa [iter, hgh] using ih (g n)

theorem hyper (k n : Nat) : 2*f (k+1) n+4 = H k (2*n+4) := by
  induction k generalizing n with
  | zero =>
    have h : ∀ m t, iter (f 0) m t = t+m := by
      intro m
      induction m with
      | zero => simp [iter]
      | succ m ih => intro t; rw [iter, ih]; change t+1+m = t+(m+1); omega
    change 2*iter (f 0) (2*n+2) 0+4 = 2*(2*n+4)
    rw [h]; omega
  | succ k ih =>
    have h := iter_scale (f (k+1)) (H k) ih (2*n+2) 0
    simpa only [f, H, iter, H_small, Nat.mul_zero, Nat.zero_add] using h

theorem ABC :
    2*a+4 = H 3 4 ∧ 2*b+4 = H (2*(2*a+4)-8) 6 ∧
    2*c+4 = H (2*(2*b+4)-8) (2*a+4) := by
  have indexEq (t : Nat) : 2*(2*t+4)-8 = 4*t := by omega
  rw [indexEq, indexEq]
  have base (k n t : Nat) (h : t = f (k+1) n) : 2*t+4 = H k (2*n+4) := h ▸ hyper k n
  have at_zero (k t : Nat) (h : t = f (k+1) 0) : 2*t+4 = H k 4 := base k 0 t h
  have at_one (k t : Nat) (h : t = f (k+1) 1) : 2*t+4 = H k 6 := base k 1 t h
  exact ⟨at_zero 3 a a_def, at_one (4*a) b b_def, base (4*b) a c c_def⟩

-- On even arguments, level scales the register recurrence by a factor of two.
def level (d z : Nat) := 2*f (d+2) (z/2)

theorem iter_level (d m n : Nat) :
    iter (level d) m (2*n) = 2*iter (f (d+2)) m n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    change iter (level d) m (2*f (d+2) (2*n/2)) = 2*iter (f (d+2)) m (f (d+2) n)
    rw [show 2*n/2 = n by omega]
    apply ih

theorem printed_iteration (a b : Nat) (hb : 0 < b) :
    iter (level (2*(2*b)-2)) (2*a+2) 0 = 2*f (4*b+1) a := by
  have h := iter_level (2*(2*b)-2) (2*a+2) 0
  rw [show 2*(2*b)-2+2 = 4*b by omega] at h
  exact h

theorem terminal_weight (b c : Nat) (hb : 0 < b) :
    4 + (16*c+18) + 2 + 1 + (2*(4*b)-1) = 8*(2*c+4) + 4*(2*b+4) - 24 := by omega

end Recursion
