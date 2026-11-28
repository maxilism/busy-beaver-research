-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Peel

namespace BB

-- Equation (2) in a finite window after setting a = 4 and d = n+3.
private theorem finishCore (spill : SpillRule) (reflect : ReflectRule) (close : CloseRule)
    (shift : ShiftRule) (m n : Nat) :
    Seg (F (pow U 3 ++ V ++ U ++ I ++ pow V m ++ K) (pow O 3 ++ pow U n))
        (F (T ++ pow U (m+4) ++ pow V (n+1) ++ K) []) := by
  have h₁ := frame (pow U 2) (pow U n) (spill m)
  have h₂ := frame U (O ++ pow U 2 ++ pow U n) (reflect 1 m (by decide))
  -- The second Reflect reads the third zero and the leading zero of the next U.
  have h₃ := frameR (I ++ U ++ pow U n) (reflect 1 (m+2) (by decide))
  have h₄ := frameR (U ++ pow U n) (close (m+4))
  have h₅ := frameL (T ++ pow U (m+4)) (shiftMany shift (n+1))
  rw [pow_front U n] at h₅
  simp only [pre, post, F, List.append_assoc, List.nil_append] at h₁ h₂ h₃ h₄ h₅ ⊢
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))

theorem finishPrep (spill : SpillRule) (reflect : ReflectRule) (close : CloseRule)
    (shift : ShiftRule) : FinishRule := by
  intro a d m ha hd
  obtain ⟨p, rfl⟩ : ∃ p, a = p+4 := ⟨a-4, (Nat.sub_add_cancel ha).symm⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = n+3 := ⟨d-3, (Nat.sub_add_cancel hd).symm⟩
  have run := frameL (pow U p) (finishCore spill reflect close shift m n)
  have hu := pow_add U p 3
  simpa [pre, F, hu, List.append_assoc] using segTail run

end BB
