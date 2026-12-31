-- maxilism | CC BY 4.0 for original contributions
import TenSweeps

/- Retry tail for the 10-state ordered-stack machine (hzyhhzy family). -/
namespace Ten
open TM LaverStacks

/-- The sixteen steps before the first long sweep do not inspect the prefix. -/
private theorem prepareTail (s : W) :
    Later M (r E s []) (l A (s ++ [1]) [0,2,1,1]) := by
  refine Later.trans (stepE0r _) ?_
  refine Later.trans (stepD0r _) ?_
  refine Later.trans (stepJ0r _) ?_
  refine Later.trans (stepI0r _) ?_
  refine Later.trans (stepG2' _ _) ?_
  refine Later.trans (stepG1 _ _) ?_
  refine Later.trans (stepG0r _) ?_
  refine Later.trans (stepC0r _) ?_
  rw [lzero]
  refine Later.trans (stepD2' _ _) ?_
  refine Later.trans (stepD2' _ _) ?_
  refine Later.trans (stepD1' _ _) ?_
  refine Later.trans (stepD0' _ _) ?_
  refine Later.trans (stepJ2 _ _) ?_
  refine Later.trans (stepJ0' _ _) ?_
  refine Later.trans (stepI1 _ _) ?_
  exact stepB2' _ _

/-- Three A sweeps construct the complemented root suffix; D flips the whole
    word back and removes the first one. -/
theorem retry (p : Nat) :
    Later M (r E (twos (p+1) ++ [1]) []) (r E [] (ones p ++ [2,2,2,2,2,1,2,1,1])) := by
  have a₁ := sweepA (p+1) [1] [2,1,1] (by simp [Good])
  have a₂ := sweepA (p+1) [1,1,2,1] [1] (by simp [Good])
  have a₃ := sweepA (p+1) [1,1,1,2,1,2] [] (by simp [Good])
  have d := sweepD p [1,1,1,1,1,2,1,2,2] (by simp [Good])
  refine Later.trans (prepareTail _) ?_
  refine Later.trans a₁ ?_
  refine Later.trans (stepC2 _ _) ?_
  refine Later.trans (stepC1 _ _) ?_
  simp only [List.append_assoc, List.cons_append, List.nil_append] at a₂ a₃ ⊢
  refine Later.trans a₂ ?_
  refine Later.trans (stepC1 _ _) ?_
  refine Later.trans a₃ ?_
  refine Later.trans (stepC0r _) ?_
  exact d

end Ten

#print axioms Ten.retry
