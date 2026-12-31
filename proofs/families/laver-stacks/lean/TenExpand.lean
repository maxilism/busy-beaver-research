-- maxilism | CC BY 4.0 for original contributions
import TenSweeps
/- Expansion for the hzyhhzy ordered-stack algorithm, on the ten-state machine. -/
namespace Ten
open TM LaverStacks

/-- A residual tape word over {1,2}, counting just the ones. -/
private inductive Tally : W → Nat → Prop where
  | nil : Tally [] 0
  | one {u n} : Tally u n → Tally (1 :: u) (n+1)
  | two {u n} : Tally u n → Tally (2 :: u) n

private theorem tallyOnes {u n} (k : Nat) (h : Tally u n) :
    Tally (ones k ++ u) (n+k) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact .one ih

private theorem tallyWord (b : Nat) (t : Stack) (hb : 4 ≤ b) (hv : Valid b t) :
    Tally (word b t) (b-2) := by
  induction t generalizing b with
  | nil => simpa [word] using tallyOnes (b-2) .nil
  | cons c t ih =>
    rw [Valid] at hv
    have h := tallyOnes (b-c) (.two (ih c hv.1 hv.2.2))
    rw [show c-2 + (b-c) = b-2 by omega] at h
    exact h

private theorem wordRaise (a b : Nat) (t : Stack) (hb : 4 ≤ b) (hle : b ≤ a) (hv : Valid b t) :
    word (a+1) t = ones (a-b+1) ++ word b t := by
  cases t with
  | nil =>
    simp only [word, ones, List.replicate_append_replicate]
    rw [show a-b+1+(b-2) = a+1-2 by omega]
  | cons c t =>
    rw [Valid] at hv
    simp only [word, ones, ← List.append_assoc, List.replicate_append_replicate]
    rw [show a-b+1+(b-c) = a+1-c by omega]

private theorem wordRep (N a b : Nat) (t : Stack) (hb : 4 ≤ b) :
    word N (List.replicate b a ++ t) = ones (N-a) ++ (twos b ++ word a t) := by
  cases b with
  | zero => omega
  | succ k =>
    clear hb
    induction k generalizing N with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, word, ih a, Nat.sub_self]
      rfl

private theorem goodLead {w : W} (h : Good w) : Good (1 :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with hx | hx
  · exact Or.inl hx
  · exact h x hx

private theorem goodEnd {x : Nat} {w : W} (h : Good w) (hx : x = 1 ∨ x = 2) :
    Good (w ++ [x]) := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact h y hy
  · rw [List.mem_singleton.mp hy]
    exact hx

/-- `w` stores the complemented prefix of the result after its leading marker.
    Only a one in the residual word causes a new marker to be inserted. -/
private theorem consume (p : Nat) {u : W} {n : Nat} (hu : Tally u n)
    (w : W) (hw : Good w) :
    Later M (r C (twos (p+1) ++ [1] ++ w) u)
      (r E [] (ones p ++ twos (n+1) ++ flip w ++ u)) := by
  induction hu generalizing w with
  | nil =>
    apply Later.trans (stepC0r _)
    rw [lzero]
    simpa [List.append_assoc, flip, digit, twos, List.replicate_succ] using
      sweepD p (1 :: w) (goodLead hw)
  | one _ ih =>
    apply Later.trans (stepC1 _ _)
    apply Later.trans (sweepA _ _ _ hw)
    simpa [List.append_assoc, flip, digit, twos, List.replicate_succ'] using
      ih (1 :: (w ++ [2])) (goodLead (goodEnd hw (.inr rfl)))
  | two _ ih =>
    apply Later.trans (stepC2 _ _)
    simpa [List.append_assoc, flip, digit] using
      ih (w ++ [1]) (goodEnd hw (.inl rfl))

theorem expand (N a b : Nat) (t : Stack) (_hN : 8 ≤ N) (ha : a < N)
    (hb : 4 ≤ b) (hle : b ≤ a) (hv : Valid b t) :
    Later M (l A (twos (N-a) ++ [1] ++ twos (a-b)) (0 :: word b t))
      (cfg N (List.replicate b (a+1) ++ t)) := by
  rw [show N-a = N-(a+1)+1 by omega]
  have hw : Good (twos (a-b)) := fun _ hx => .inr (List.eq_of_mem_replicate hx)
  apply Later.trans (sweepA _ _ _ hw)
  have h := consume (N-(a+1)) (tallyWord b t hb hv)
    (1 :: (twos (a-b) ++ [2])) (goodLead (goodEnd hw (.inr rfl)))
  unfold cfg
  rw [wordRep _ _ _ _ hb, wordRaise a b t hb hle hv]
  rw [congrArg twos (show b = b-2+1+1 by omega)]
  simpa [List.append_assoc, flip, digit, twos, ones, List.replicate_succ'] using h
end Ten

#print axioms Ten.expand
