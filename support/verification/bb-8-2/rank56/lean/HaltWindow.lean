-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Peel

namespace BB

private theorem haltBlockPower (w : W) (a n : Nat) :
    pow (pow w a) n = pow w (a*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, Nat.mul_succ, pow_add]

-- Once preparation has supplied the three explicit zeros, the remaining
-- run stays inside the displayed segment.
private theorem haltSegment (spill : SpillRule) (reflect : ReflectRule)
    (turn : TurnRule) (shift : ShiftRule) (k m : Nat) (hk : 1 ≤ k) :
    Seg (F (V ++ U ++ T ++ U ++ V ++ U ++ I ++ pow V m ++ K)
           (pow O 3 ++ pow U (2*k-2)))
        (F (pow V 2 ++ U ++ I ++ pow V (m+4) ++ K) (I ++ pow U (2*k-1))) := by
  have joinPairs : pow U 2 ++ pow U (2*k-2) = pow U (2*k) := by
    rw [← pow_add, show 2+(2*k-2) = 2*k by omega]
  have afterSpill : Seg
      (F (V ++ U ++ T ++ U ++ V ++ U ++ I ++ pow V m ++ K) (pow O 3 ++ pow U (2*k-2)))
      (F (V ++ U ++ pow V 3 ++ K)
      (O ++ pow U m ++ pow O 3 ++ pow U (2*k))) := by
    simpa only [pre, post, F, joinPairs, show pow V 3 = T ++ V by rfl, List.append_assoc] using
      frame (V ++ U ++ T) (pow U (2*k-2)) (spill m)
  have afterReflect : Seg (F (V ++ U ++ pow V 3 ++ K)
      (O ++ pow U m ++ pow O 3 ++ pow U (2*k)))
      (F (pow V 2 ++ pow U 3 ++ I) (O ++ pow U (m+2) ++ O ++ pow U (2*k))) := by
    simpa only [pre, post, F, show pow O 3 = O ++ O ++ O by rfl,
      show pow V 2 = V ++ V by rfl, List.append_assoc] using
      frame V (O ++ pow U (2*k)) (reflect 3 m (by decide))
  -- Turn needs two zeros after U^(m+2). The first bit of the next U
  -- supplies the second zero, leaving its second bit as the terminal 1.
  have splitPair : pow U (2*k) = O ++ I ++ pow U (2*k-1) := by
    calc
      pow U (2*k) = pow U ((2*k-1)+1) := by congr 1; omega
      _ = _ := pow_front U _
  have afterTurn : Seg
      (F (pow V 2 ++ pow U 3 ++ I) (O ++ pow U (m+2) ++ O ++ pow U (2*k)))
      (F (pow V 2 ++ U ++ I ++ K) (pow U (m+4) ++ I ++ pow U (2*k-1))) := by
    simpa only [pre, post, F, splitPair, show pow U 3 = U ++ pow U 2 by rfl,
      show m+2+2 = m+4 by omega, List.append_assoc] using
      frame (pow V 2 ++ U) (I ++ pow U (2*k-1)) (turn (m+2))
  have afterShifts := frame (pow V 2 ++ U ++ I) (I ++ pow U (2*k-1))
    (shiftMany shift (m+4))
  exact afterSpill.trans (afterReflect.trans (afterTurn.trans (by
    simpa only [pre, post, F, List.nil_append, List.append_assoc] using afterShifts)))

/-- The physical halt window (7), ending in state F on the terminal 1. -/
theorem haltWin (peelRule : PeelRule) (prep : PrepRule) (spill : SpillRule)
    (reflect : ReflectRule) (turn : TurnRule) (shift : ShiftRule) : HaltRule := by
  intro k x hk
  let p := V ++ U ++ T
  have vRun : pow V (2*(k-1)+3) = pow T k ++ V := by
    rw [T, haltBlockPower, show 2*(k-1)+3 = 2*k+1 by omega, pow_succ]
  have peeled : Tail
      (F (p ++ pow U 2 ++ pow T k ++ pow D x ++ V ++ K) [])
      (F (p ++ pow U 2 ++ pow T k ++ V ++ K) (O ++ pow U (8*x))) := by
    simpa only [pre, F, D, haltBlockPower, List.append_assoc,
      show 2*(4*x) = 8*x by omega] using
      frameL (p ++ pow U 2 ++ pow T k) (peelRule (4*x))
  -- Expose the two right-hand blanks required by preparation at s = 0.
  have padded := (peeled.trans (Reach.padR rfl _ _ _)).trans (Reach.padR rfl _ _ _)
  have prepared : Tail
      (F (p ++ pow U 2 ++ pow T k ++ V ++ K) (O ++ pow U (8*x) ++ O ++ O))
      (F (p ++ U ++ V ++ U ++ I ++ pow V (8*x+4) ++ K)
         (pow O 3 ++ pow U (2*k-2))) := by
    simpa only [pre, F, Nat.add_zero, pow_zero, List.append_nil, vRun,
      show pow U (2-1) = U by rfl,
      show 2*(k-1)+3-3 = 2*k-2 by omega, List.append_assoc] using
      frameL p (prep 2 (k-1) (8*x) 0 (by decide))
  exact tailWhole (padded.trans (prepared.trans (segTail
    (haltSegment spill reflect turn shift k (8*x+4) hk))))

end BB
