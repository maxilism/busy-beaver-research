-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Frames

namespace BB

theorem shiftMany (shift : ShiftRule) :
    ∀ n, Seg (F K (pow U n)) (F (pow V n ++ K) []) := by
  intro n
  induction n with
  | zero => exact Reach.refl _
  | succ n ih =>
    -- Reserve the last U for one more shift, behind the V's already written.
    have run := (frameR U ih).trans (frameL (pow V n) shift)
    simpa only [pre, post, F, pow_succ, List.append_assoc] using run

private theorem padBlank (l r : W) : Tail (F l r) (F l (r ++ O)) :=
  Reach.padR rfl _ l r

theorem peel (reflect : ReflectRule) : PeelRule := by
  intro n
  induction n with
  | zero => exact padBlank (V ++ K) []
  | succ n ih =>
    -- Preserve the leftmost U while peeling the n inner copies.
    have inner : Tail (F (pow U (n+1) ++ V ++ K) [])
        (F (U ++ V ++ K) (O ++ pow U (2*n))) := by
      simpa only [pow_front U n, pre, F, List.append_assoc] using frameL U ih
    -- Two fresh blanks complete the right-hand window of Reflect.
    have padded := (inner.trans (padBlank _ _)).trans (padBlank _ _)
    have run := padded.trans (segTail (reflect 1 (2*n) (by decide)))
    rw [Nat.mul_succ]
    exact run

end BB
