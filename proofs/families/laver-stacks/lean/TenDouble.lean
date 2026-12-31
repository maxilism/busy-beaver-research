-- maxilism | CC BY 4.0 for original contributions
import TenSweeps
/- Doubling pass of the 10-state machine in hzyhhzy's ordered-stack family. -/
namespace Ten
open TM LaverStacks

-- H scans the remaining ones to the right; J undoes the scan.
private theorem scanH (n : Nat) (ls : W) :
    Later M (r H ls (ones n)) (l J ls (ones n)) := by
  induction n generalizing ls with
  | zero => exact stepH0r ls
  | succ n ih =>
    rw [ones, List.replicate_succ]
    exact Later.trans (stepH1 ls (ones n))
      (Later.trans (ih (ls ++ [2])) (stepJ2' ls (ones n)))

private theorem scanE (n : Nat) (ls : W) :
    Later M (r E ls (ones (n+1))) (l J ls (ones (n+1))) := by
  rw [ones, List.replicate_succ]
  exact Later.trans (stepE1 ls (ones n))
    (Later.trans (scanH n (ls ++ [2])) (stepJ2' ls (ones n)))

-- J's head separates the completed prefix from the unprocessed ones.
private theorem grow (p : Nat) (rs : W) :
    Later M (l J (twos p ++ [0]) (1 :: rs)) (r E (twos (p+2) ++ [1]) rs) := by
  refine Later.trans (stepJ0' (twos p) (1 :: rs)) ?_
  refine Later.trans (stepI1 (twos p ++ [2]) rs) ?_
  refine Later.trans (stepB2' (twos p) (2 :: rs)) ?_
  refine Later.trans (sweepAF p (0 :: 2 :: rs)) ?_
  refine Later.trans (stepF0 (twos (p+1)) (2 :: rs)) ?_
  rw [show twos (p+2) = twos (p+1) ++ [2] from List.replicate_succ']
  exact stepI2 (twos (p+1) ++ [2]) rs

private theorem doubleFrom (n p : Nat) :
    Later M (l J (twos p ++ [0]) (ones (n+1)))
      (r E (twos (p + 2*(n+1)) ++ [1]) []) := by
  induction n generalizing p with
  | zero => exact grow p []
  | succ n ih =>
    rw [ones, List.replicate_succ]
    refine Later.trans (grow p (ones (n+1))) ?_
    refine Later.trans (scanE n (twos (p+2) ++ [1])) ?_
    refine Later.trans (stepJ1' (twos (p+2)) (ones (n+1))) ?_
    refine Later.trans (scanE n (twos (p+2) ++ [0])) ?_
    rw [show p + 2*(n+1+1) = p+2 + 2*(n+1) by omega]
    exact ih (p+2)

theorem double (n : Nat) (hn : 1 ≤ n) :
    Later M (r E [] (ones n)) (r E (twos (2*n) ++ [1]) []) := by
  cases n with
  | zero => omega
  | succ n =>
    refine Later.trans (scanE n []) ?_
    have h := doubleFrom n 0
    rw [Nat.zero_add] at h
    exact h

end Ten

#print axioms Ten.double
