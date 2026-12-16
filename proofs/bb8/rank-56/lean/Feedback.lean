-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Peel
import Raise

namespace BB

private theorem sevenLeftPads (l r : W) : Whole (F l r) (F (pow O 7 ++ l) r) := by
  iterate 7 apply Reach.trans (Reach.padL rfl _ _ _)
  exact Reach.refl _

local infix:50 " ⟹ " => Whole
local instance : Trans Whole Whole Whole := ⟨Reach.trans⟩

/-- The whole-tape rank change, equation (6). Reset extends the word seven cells left. -/
theorem feedback : PeelRule → PrepRule → FinishRule → ResetRule → ShiftRule → FeedbackRule := by
  intro peel prep finish reset shift k x hk
  let d := 2*k+1
  let m := 8*x+4
  have hd : 2*(k-1)+3 = d := by dsimp [d]; omega
  have hm : 1 ≤ m := by dsimp [m]; omega

  calc
    F (V ++ U ++ pow T k ++ pow D x ++ V ++ K) [] ⟹
        F (V ++ U ++ pow V d ++ K) (O ++ pow U (8*x) ++ O ++ O) :=
      tailWhole (peelDTail peel (V ++ U) k x)
    _ ⟹ F (pow V 2 ++ U ++ I ++ pow V m ++ K) (pow O 3 ++ pow U (d-3)) := by
      simpa only [pre, F, hd, Nat.add_zero, show 1-1 = 0 by decide,
        show pow U 1 = U by rfl, show pow V 2 = V ++ V by rfl,
        pow_zero, List.append_nil, List.nil_append, List.append_assoc] using
        tailWhole (frameL V (prep 1 (k-1) (8*x) 0 (by decide)))
    _ ⟹ F (pow O 7 ++ (pow V 2 ++ U ++ I ++ pow V m ++ K)) (pow O 3 ++ pow U (d-3)) :=
      sevenLeftPads _ _
    _ ⟹ F (V ++ pow U 5 ++ K) (pow U (m-1) ++ pow O 3 ++ pow U (2*k)) := by
      -- The suffix beyond Reset's three zeros survives. Its two new U's precede it.
      have joinU : pow U 2 ++ pow U (d-3) = pow U (2*k) := by
        rw [← pow_add, show 2+(d-3) = 2*k by dsimp [d]; omega]
      simpa only [post, F, List.append_assoc, joinU] using
        segWhole (frameR (pow U (d-3)) (reset m hm))
    _ ⟹ F (V ++ pow U 5 ++ pow V (m-1) ++ K) (pow O 3 ++ pow U (2*k)) := by
      simpa only [pre, post, F, List.nil_append, List.append_assoc] using
        segWhole (frame (V ++ pow U 5) (pow O 3 ++ pow U (2*k)) (shiftMany shift (m-1)))
    _ ⟹ F (V ++ U ++ T ++ pow U (2*k+8) ++ pow T (4*x) ++ V ++ K) [] := by
      -- Prepare with a = 5, j = 0, s = 2k, and odd exponent m-1 = 2(4x)+3.
      have hprep := prep 5 (4*x) 0 (2*k) (by decide)
      have hfinish := finish 5 (2*(4*x)+3) (0+2*k+4) (by decide) (by omega)
      have odd : m-1 = 2*(4*x)+3 := by dsimp [m]; omega
      have lastV : pow V (2*(4*x)+3-2) = pow T (4*x) ++ V := by
        rw [pow_T_V, show 2*(4*x)+3-2 = 2*(4*x)+1 by omega]
      simpa only [pre, F, odd, Nat.zero_add, pow_zero, List.append_nil, List.nil_append,
        show pow O 3 = O ++ O ++ O by rfl, show 5-4 = 1 by decide, show pow U 1 = U by rfl,
        lastV, List.append_assoc] using tailWhole (frameL V (hprep.trans hfinish))

end BB
