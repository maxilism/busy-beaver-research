-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import RankSix
import Frames
import Windows

namespace BB

def runSite (w : Recursion.Word) (n : Nat) : Site := F (RankSix.bits w n) []

def doneSite (n k : Nat) : Site :=
  F (pow V 2 ++ U ++ I ++ pow V (8*n+8) ++ K) (I ++ pow U (2*k-1))

def site : Recursion.Cfg → Site
  | .run w n => runSite w n
  | .done n k => doneSite n k

open RankSix (pairBits)

private theorem pairBits_suffix (w : Recursion.Word) (b : Bool) (n : Nat) :
    pairBits (w ++ List.replicate n b) = pairBits w ++ pow [b,true] n := by
  rw [RankSix.pairBits, List.flatMap_append]
  apply congrArg (fun t => pairBits w ++ t)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', List.flatMap_append, ih, pow_succ]
    rfl

private theorem pow_blocks (v : W) (a n : Nat) : pow v (a*n) = pow (pow v a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, pow_add, ih, pow_succ]

private theorem pairBits_us (w : Recursion.Word) (n : Nat) :
    pairBits (Recursion.us w n) = pairBits w ++ pow U n :=
  pairBits_suffix w false n

private theorem pairBits_units (w : Recursion.Word) (n : Nat) :
    pairBits (Recursion.units w n) = pairBits w ++ pow D n := by
  rw [Recursion.units, pairBits_us, pow_blocks]
  rfl

private theorem pairBits_ranks (w : Recursion.Word) (k : Nat) :
    pairBits (Recursion.ranks w k) = pairBits w ++ pow T k := by
  rw [Recursion.ranks, Recursion.vs, pairBits_suffix, pow_blocks]
  rfl

private theorem pairBits_edge : pairBits Recursion.edge = V ++ U := rfl
private theorem pow_one (v : W) : pow v 1 = v := by simp [pow_succ]

private theorem runSite_eq (w : Recursion.Word) (n : Nat) :
    runSite w n = F (pairBits w ++ pow D n ++ V ++ K) [] := by
  unfold runSite RankSix.bits
  rw [pairBits_units]
  rfl

attribute [local simp] pairBits_us pairBits_units pairBits_ranks pairBits_edge pow_one runSite_eq

theorem interpret (raise : RaiseRule) (feedback : FeedbackRule) (halt : HaltRule)
    {s t : Recursion.Cfg} (h : Recursion.Reach s t) : Whole (site s) (site t) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | inc w n =>
    simp only [site, runSite, RankSix.bits, Recursion.units_add, Nat.add_comm 1 n]
    exact .refl _
  | raise w k n =>
    have h := frameL (pairBits w) (raise (k+1) n (Nat.le_add_left 1 k))
    simpa [site, pre, F, List.append_assoc] using tailWhole h
  | feedback k n hk =>
    simpa [site, List.append_assoc] using feedback k n hk
  | finish k n hk =>
    simpa [site, doneSite, List.append_assoc] using halt k n hk

end BB
