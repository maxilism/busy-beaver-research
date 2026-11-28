-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Peel

namespace BB

private theorem prepFrame (p x : W) {l r l' r' : W} (h : Seg (F l r) (F l' r')) :
    Seg (F (p ++ l) (r ++ x)) (F (p ++ l') (r' ++ x)) :=
  frame p x h

-- Skip removes the last pair of U blocks. Shifting the m blocks back
-- exposes the same three zeros, now followed by two new U blocks.
private theorem skipPairs (shift : ShiftRule) (skip : SkipRule) (m t : Nat) :
    Seg (F (pow U (2*t+1) ++ I ++ pow V m ++ K) (pow O 3))
        (F (U ++ I ++ pow V m ++ K) (pow O 3 ++ pow U (2*t))) := by
  induction t with
  | zero => exact .refl _
  | succ t ih =>
    let p := pow U (2*t+1)
    have split : pow U (2*(t+1)+1) = p ++ pow U 2 := pow_add U (2*t+1) 2
    rw [split, Nat.mul_succ, pow_add U (2*t) 2]
    apply Reach.trans (t := F (p ++ I ++ K) (pow U m ++ pow O 3 ++ pow U 2))
    · simpa only [List.append_assoc, List.append_nil] using prepFrame p [] (skip m)
    apply Reach.trans (t := F (p ++ I ++ pow V m ++ K) (pow O 3 ++ pow U 2))
    · simpa only [List.append_assoc, List.nil_append] using
        prepFrame (p ++ I) (pow O 3 ++ pow U 2) (shiftMany shift m)
    · simpa only [p, List.nil_append, List.append_assoc] using prepFrame [] (pow U 2) ih

private theorem prepBlanks (l r : W) (n : Nat) :
    Tail (F l r) (F l (r ++ pow O n)) := by
  induction n with
  | zero => simpa using (Reach.refl (bl := false) (br := true) (F l r))
  | succ n ih =>
    rw [pow_succ, ← List.append_assoc]
    exact ih.trans (.padR rfl _ _ _)

/-- Equation (1) of the physical proof, with the odd run length written as 2t+3. -/
theorem preparation (reflect : ReflectRule) (turn : TurnRule)
    (shift : ShiftRule) (skip : SkipRule) : PrepRule := by
  intro a t j s ha
  dsimp only
  let d := 2*t+3
  let q := j+2+s
  let m := j+s+4
  let p := pow U (a-1) ++ V
  let u := pow U (2*t+1)
  have lastU : pow U a = pow U (a-1) ++ U := by
    calc
      pow U a = pow U ((a-1)+1) := congrArg (pow U) (Nat.sub_add_cancel ha).symm
      _ = _ := pow_succ _ _
  have rightRun : pow U q = pow U (j+2) ++ pow U s := pow_add _ _ _
  have leftRun : pow U d = u ++ pow U 2 := pow_add U (2*t+1) 2
  have shifts : q+2 = m := congrArg (· + 2) (Nat.add_right_comm j 2 s)
  apply Reach.trans (t := F (p ++ pow U d ++ I) (O ++ pow U q))
  · apply segTail
    simpa only [p, d, lastU, rightRun, List.append_assoc] using
      prepFrame (pow U (a-1)) (pow U s) (reflect d j (Nat.succ_pos _))
  -- Turn uses two blanks. The other three persist as the Skip window.
  apply (prepBlanks (p ++ pow U d ++ I) (O ++ pow U q) 5).trans
  apply Reach.trans (t := F (p ++ u ++ I ++ K) (pow U m ++ pow O 3))
  · apply segTail
    have five : pow O 5 = O ++ O ++ pow O 3 := rfl
    simpa only [leftRun, five, shifts, List.append_assoc] using
      prepFrame (p ++ u) (pow O 3) (turn q)
  apply Reach.trans (t := F (p ++ u ++ I ++ pow V m ++ K) (pow O 3))
  · apply segTail
    simpa only [List.append_assoc, List.nil_append] using
      prepFrame (p ++ u ++ I) (pow O 3) (shiftMany shift m)
  · apply segTail
    simpa only [p, u, m, Nat.add_sub_cancel, List.append_nil, List.append_assoc] using
      prepFrame p [] (skipPairs shift skip m t)

end BB
