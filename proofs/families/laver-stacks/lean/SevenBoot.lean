-- maxilism | CC BY 4.0 for original contributions
/- Controller proof for the 7×4 machine. Machine basis and ordered-stack
   algorithm: hzyhhzy, busy-beaver-results/multicolor-laver/ordered. -/
import SevenMachine

namespace Seven
open TM

private theorem slideR (n x : Nat) (u : W) :
    rep n x ++ x :: u = x :: (rep n x ++ u) := by
  change rep n x ++ ([x] ++ u) = (x :: rep n x) ++ u
  rw [← List.append_assoc, ← rep_succ', rep_succ]

private theorem slideL (u : W) (n x : Nat) :
    u ++ [x] ++ rep n x = u ++ rep n x ++ [x] := by
  rw [List.append_assoc, List.append_assoc, ← rep_succ', rep_succ]
  rfl

-- An out-and-back scan of all remaining ones, including the turn at the blank.
private theorem mirror (l : W) (r : Nat) :
    Later M (R A l (rep r 1)) (L C l (1 :: rep r 1)) := by
  have p := Star.later (runA1 r l []) (Later.star (sRA0 _) (runC2 r l [1]))
  simpa only [List.append_nil, ← rep_succ', rep_succ] using p

-- A nonempty pass: consume one 1 on the right, store two 2s on the left.
private theorem consume1 (i r : Nat) :
    Later M (R A (rep i 2 ++ [3]) (1 :: rep r 1))
      (R A (rep (i+2) 2 ++ [3]) (rep r 1)) := by
  apply Later.trans (sRA1 _ _)
  apply Later.trans (mirror _ r)
  apply Later.trans (sLC2 _ _)
  apply Later.trans (sLC3 _ _)
  apply Later.trans (sRE1 _ _)
  apply Later.trans (sLF0' _ _)
  apply Later.trans (sRD3 _ _)
  rw [← rep_succ', ← rep_succ']
  exact sRD1 _ _

private theorem consume (i m : Nat) :
    Later M (R A (rep i 2 ++ [3]) (rep m 1)) (R D (rep (i+2*m+2) 2) []) := by
  induction m generalizing i with
  | zero =>
    apply Later.trans (sRA0 _)
    apply Later.trans (sLC3 _ _)
    apply Later.trans (sRE1 _ _)
    apply Later.trans (sLF0' _ _)
    rw [Nat.mul_zero, Nat.add_zero, ← rep_succ', rep_succ' (i+1)]
    exact sRD3 _ _
  | succ m ih =>
    rw [show i + 2 * (m+1) + 2 = (i+2) + 2*m + 2 by omega, rep_succ]
    exact Later.trans (consume1 i m) (ih (i+2))

-- The second phase starts with t+4 twos. The parameter t may be zero.
private theorem mark (t : Nat) :
    Later M (R D (rep (t+4) 2) []) (R A [3] (rep t 1 ++ [1,1,1,1,2,3])) := by
  simp only [rep_succ']
  apply Later.trans (sRD0 _)
  apply Later.trans (sRG0 _)
  apply Later.trans (sLC1 _ _)
  iterate 4 apply Later.trans (sLC2 _ _)
  apply Star.later (runC2 t [] _)
  exact sLC0 _

private theorem moveMark (t : Nat) :
    Later M (R A [3] (rep t 1 ++ [1,1,1,1,2,3]))
      (R A [2,2,3] (1 :: (rep t 1 ++ [2,2,2,1,2,3]))) := by
  apply Star.later (runA1 t _ _)
  iterate 4 apply Later.trans (sRA1 _ _)
  apply Later.trans (sRA2 _ _)
  apply Later.trans (sLG2 _ _)
  apply Later.trans (sRG1 _ _)
  apply Later.trans (sRB3 _ _)
  apply Later.trans (sRF0 _)
  apply Later.trans (sRD0 _)
  apply Later.trans (sRG0 _)
  apply Later.trans (sLC1 _ _)
  apply Later.trans (sLC2 _ _)
  iterate 3 apply Later.trans (sLC1 _ _)
  iterate 3 apply Later.trans (sLC2 _ _)
  apply Star.later (runC2 t _ _)
  apply Later.trans (sLC3 [] _)
  simp only [slideR]
  apply Later.trans (sRE1 _ _)
  apply Later.trans (sLF0' _ _)
  apply Later.trans (sRD3 _ _)
  exact sRD1 _ _

private theorem decorate (t : Nat) :
    Later M (R A [2,2,3] (1 :: (rep t 1 ++ [2,2,2,1,2,3])))
      (L F ([2,2] ++ rep t 2 ++ [1] ++ [1] ++ [1] ++ [2] ++ [1]) [3,2,3]) := by
  apply Later.trans (sRA1 _ _)
  apply Star.later (runA1 t _ _)
  apply Later.trans (sRA2 _ _)
  rw [slideL]
  apply Later.trans (sLG2 _ _)
  apply Later.trans (sRG1 _ _)
  apply Later.trans (sRB2 _ _)
  iterate 2 apply Later.trans (sLF1 _ _)
  apply Star.later (runF2 t _ _)
  apply Later.trans (sLF3 [2,2] _)
  apply Star.later (runD3 t _ _)
  apply Later.trans (sRD2 _ _)
  rw [slideL]
  apply Later.trans (sLE2 _ _)
  iterate 2 apply Later.trans (sRE2 _ _)
  apply Later.trans (sRE3 _ _)
  apply Later.trans (sRE2 _ _)
  exact sRE1 _ _

private theorem readBack (t : Nat) :
    Later M (L F ([2,2] ++ rep t 2 ++ [1] ++ [1] ++ [1] ++ [2] ++ [1]) [3,2,3])
      (R A [3] (rep (t+2) 1 ++ [2,2,2,2,1,2,1,2,1])) := by
  apply Later.trans (sLF1 _ _)
  apply Later.trans (sLF2 _ _)
  iterate 3 apply Later.trans (sLF1 _ _)
  apply Star.later (runF2 t _ _)
  apply Later.trans (sLF2 [2] _)
  apply Later.trans (sLF2 [] _)
  apply Later.trans (sLF0 _)
  iterate 2 apply Later.trans (sRD3 _ _)
  apply Star.later (runD3 t _ _)
  apply Later.trans (sRD2 _ _)
  rw [slideL]
  apply Later.trans (sLE2 _ _)
  iterate 3 apply Later.trans (sRE2 _ _)
  apply Later.trans (sRE3 _ _)
  apply Later.trans (sRE2 _ _)
  apply Later.trans (sRE3 _ _)
  apply Later.trans (sRE2 _ _)
  apply Later.trans (sRE3 _ _)
  apply Later.trans (sRE0 _)
  apply Later.trans (sLC2 _ _)
  apply Later.trans (sLC1 _ _)
  apply Later.trans (sLC2 _ _)
  apply Later.trans (sLC1 _ _)
  apply Later.trans (sLC2 _ _)
  iterate 4 apply Later.trans (sLC1 _ _)
  apply Star.later (runC2 t _ _)
  apply Later.trans (sLC2 _ _)
  apply Later.trans (sLC2 [] _)
  exact sLC0 _

-- Width m+4 is doubled to width 2m+8. The resulting wire starts with 2m+2 ones.
private theorem doubleEmpty (m : Nat) :
    Later M (R A [3] (rep (m+1) 1))
      (R A [3] (rep (2*m+2) 1 ++ [2,2,2,2,1,2,1,2,1])) := by
  apply Later.trans (consume 0 (m+1))
  rw [show 0 + 2*(m+1) + 2 = 2*m + 4 by omega]
  apply Later.trans (mark _)
  apply Later.trans (moveMark _)
  apply Later.trans (decorate _)
  exact readBack _

theorem boot : Many M 3 blank (R A [3] (rep 2 1 ++ [2,2,2,2,1,2,1,2,1])) :=
  Many.trans (Many.trans (sRA0 []) (sLC0 [1])) (doubleEmpty 0)

theorem retry (N : Nat) (h : 8 ≤ N) :
    Later M (R A [3] (rep (N-3) 1)) (R A [3] (rep (2*N-6) 1 ++ [2,2,2,2,1,2,1,2,1])) := by
  rw [show N-3 = N-4+1 by omega, show 2*N-6 = 2*(N-4)+2 by omega]
  exact doubleEmpty (N-4)

end Seven

#print axioms Seven.boot
#print axioms Seven.retry
