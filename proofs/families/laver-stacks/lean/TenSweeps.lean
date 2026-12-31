-- maxilism | CC BY 4.0 for original contributions
import TenMachine

/- Sweeps for the ten-state ordered-stack machine (hzyhhzy family). -/
namespace Ten
open TM LaverStacks

/-- Both A and D complement as they travel to the left. -/
private theorem sweepLeft (q : Nat)
    (h1 : ∀ ls rs, Later M (l q (ls ++ [1]) rs) (l q ls (2::rs)))
    (h2 : ∀ ls rs, Later M (l q (ls ++ [2]) rs) (l q ls (1::rs)))
    (ls w rs : W) (hw : Good w) :
    Star M (l q (ls ++ w) rs) (l q ls (flip w ++ rs)) := by
  induction w generalizing ls with
  | nil =>
    rw [List.append_nil]
    exact Star.refl M _
  | cons x w ih =>
    change Star M (l q (ls ++ ([x] ++ w)) rs) _
    rw [← List.append_assoc]
    apply Star.trans (ih (ls ++ [x]) (fun y hy => hw y (.tail x hy)))
    rcases hw x (.head w) with rfl | rfl
    · exact (h1 ls (flip w ++ rs)).weaken (by decide)
    · exact (h2 ls (flip w ++ rs)).weaken (by decide)

private theorem sweepTwos (q : Nat)
    (h2 : ∀ ls rs, Later M (l q (ls ++ [2]) rs) (l q ls (1::rs)))
    (p : Nat) (rs : W) : Star M (l q (twos p) rs) (l q [] (ones p ++ rs)) := by
  induction p generalizing rs with
  | zero => exact Star.refl M _
  | succ p ih =>
    rw [twos, List.replicate_succ', ones, List.replicate_succ', List.append_assoc]
    exact Star.trans ((h2 (twos p) rs).weaken (by decide)) (ih (1::rs))

private theorem sweepOnes (p : Nat) (ls rs : W) :
    Star M (r F ls (ones p ++ rs)) (r F (ls ++ twos p) rs) := by
  induction p generalizing ls with
  | zero =>
    rw [show twos 0 = [] from rfl, List.append_nil]
    exact Star.refl M _
  | succ p ih =>
    apply Star.trans ((stepF1 ls (ones p ++ rs)).weaken (by decide))
    have hh := ih (ls ++ [2])
    rw [List.append_assoc ls [2]] at hh
    exact hh

/-- A reaches the left blank; F returns with one extra two on the left. -/
theorem sweepAF (p : Nat) (u : W) :
    Later M (l A (twos p) u) (r F (twos (p+1)) u) := by
  apply Star.later (sweepTwos A stepA2' p u)
  apply Later.star (stepA0l _)
  exact sweepOnes p [2] u

theorem sweepAG (p : Nat) (rs : W) :
    Later M (l A (twos p) (2::rs)) (r G (twos p ++ [1]) (2::rs)) := by
  apply Later.trans (sweepAF p (2::rs))
  apply Later.trans (stepF2 _ _)
  rw [twos, List.replicate_succ']
  exact stepG2' (twos p) (2::rs)

/-- G restores the original digits before consuming the zero marker. -/
private theorem sweepG (ls w rs : W) (hw : Good w) :
    Later M (r G ls (flip w ++ 0 :: rs)) (r C (ls ++ w ++ [2]) rs) := by
  induction w generalizing ls with
  | nil =>
    rw [List.append_nil]
    exact stepG0 ls rs
  | cons x w ih =>
    have hx : Later M (r G ls (flip (x::w) ++ 0 :: rs))
        (r G (ls ++ [x]) (flip w ++ 0 :: rs)) := by
      rcases hw x (.head w) with rfl | rfl
      · exact stepG2 _ _
      · exact stepG1 _ _
    apply Later.trans hx
    simpa using ih (ls ++ [x]) (fun y hy => hw y (.tail x hy))

theorem sweepA (p : Nat) (w rs : W) (hw : Good w) :
    Later M (l A (twos p ++ [1] ++ w) (0 :: rs)) (r C (twos p ++ [1,1] ++ w ++ [2]) rs) := by
  apply Star.later (sweepLeft A stepA1' stepA2' _ _ _ hw)
  apply Later.trans (stepA1' _ _)
  apply Later.trans (sweepAG _ _)
  apply Later.trans (stepG2 _ _)
  rw [List.append_assoc (twos p) [1]]
  exact sweepG (twos p ++ [1,1]) w rs hw

theorem sweepDE (p : Nat) (rs : W) :
    Later M (l D (twos (p+1)) rs) (r E [] (ones p ++ rs)) := by
  apply Star.later (sweepTwos D stepD2' (p+1) rs)
  apply Later.trans (stepD0l _)
  exact stepJ1 [] (ones p ++ rs)

theorem sweepD (p : Nat) (w : W) (hw : Good w) :
    Later M (l D (twos (p+1) ++ w) []) (r E [] (ones p ++ flip w)) := by
  apply Star.later (sweepLeft D stepD1' stepD2' _ _ _ hw)
  rw [List.append_nil]
  exact sweepDE p (flip w)

end Ten

#print axioms Ten.sweepAF
#print axioms Ten.sweepAG
#print axioms Ten.sweepA
#print axioms Ten.sweepDE
#print axioms Ten.sweepD
