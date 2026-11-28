-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Frames

namespace BB

/-- Repeating a block of words multiplies its exponent. -/
theorem pow_pow (w : W) (m n : Nat) : pow (pow w m) n = pow w (m*n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_succ, pow_add, ih]

theorem pow_D (n : Nat) : pow D n = pow U (4*n) := pow_pow U 4 n

theorem pow_T (n : Nat) : pow T n = pow V (2*n) := pow_pow V 2 n

theorem pow_T_V (n : Nat) : pow T n ++ V = pow V (2*n+1) := by
  rw [pow_T, pow_succ]

/-- Peel a register suffix behind any prefix and expose the two blanks for preparation. -/
theorem peelDTail (peel : PeelRule) (p : W) (r x : Nat) :
    Tail (F (p ++ pow T r ++ pow D x ++ V ++ K) [])
         (F (p ++ pow V (2*r+1) ++ K) (O ++ pow U (8*x) ++ O ++ O)) := by
  have h : Tail (F (p ++ pow T r ++ pow D x ++ V ++ K) [])
                (F (p ++ pow V (2*r+1) ++ K) (O ++ pow U (8*x))) := by
    rw [pow_D, ← pow_T_V]
    simpa only [pre, F, List.append_assoc, show 2*(4*x) = 8*x by omega] using
      frameL (p ++ pow T r) (peel (4*x))
  exact h.trans ((Reach.padR rfl _ _ _).trans (Reach.padR rfl _ _ _))

/-- One register rewrite, preserving the left boundary and using the blank right tail. -/
theorem raiseWin : PeelRule → PrepRule → FinishRule → RaiseRule := by
  intro peel prep finish r x hr
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  apply Reach.trans (peelDTail peel D (t+1) x)
  have prepared := prep 4 t (8*x) 0 (by decide)
  have finished := finish 4 (2*t+3) (8*x+4) (by decide) (by omega)
  have u : pow U (8*x+4+4) = pow D (2*x+2) := by
    rw [pow_D, show 8*x+4+4 = 4*(2*x+2) by omega]
  have v : pow V (2*t+3-2) = pow T t ++ V := by
    rw [pow_T_V, show 2*t+3-2 = 2*t+1 by omega]
  simpa only [D, Nat.add_zero, show 4-4 = 0 by decide, pow_zero, List.append_nil,
    List.nil_append, u, v, List.append_assoc, Nat.succ_sub_one,
    show 2*(t+1)+1 = 2*t+3 by omega] using prepared.trans finished

end BB
