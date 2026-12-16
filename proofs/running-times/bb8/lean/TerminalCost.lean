import CountedRaise
import Conclusion

namespace BB.ClockTerminal
open Eight BB.Engine ClockRaise

def AtLeast (N : Nat) (s t : Site) : Prop :=
  ∀ p : Int, ∃ n p', N ≤ n ∧ Eight.run m3 n (encode s p) = encode t p'

theorem AtLeast.trans {s t u : Site} {a b : Nat} (h : AtLeast a s t) (g : AtLeast b t u) :
    AtLeast (a+b) s u := by
  intro p
  obtain ⟨n,i,hn,hi⟩ := h p
  obtain ⟨m,j,hm,hj⟩ := g i
  exact ⟨n+m,j,Nat.add_le_add hn hm, by rw [Eight.run_add, hi, hj]⟩

theorem lower {s t : Site} {a b : Nat} (h : Motion a s t) (hb : b ≤ a) : AtLeast b s t := by
  intro p
  obtain ⟨j,hj⟩ := h p
  exact ⟨a,j,hb,hj⟩

theorem untimed {s t : Site} (h : Whole s t) : AtLeast 0 s t := by
  intro p
  obtain ⟨n,j,hj⟩ := realize h p
  exact ⟨n,j,Nat.zero_le _,hj⟩

/-- Each removal of a pair shifts all m blocks to the left of the cut. -/
theorem pairLower (a b : W) (m t : Nat) :
    AtLeast ((18*m)*t)
      (F (a ++ pow U (2*t+1) ++ I ++ pow V m ++ K) (pow O 3 ++ b))
      (F (a ++ U ++ I ++ pow V m ++ K) (pow O 3 ++ pow U (2*t) ++ b)) := by
  induction t generalizing a b with
  | zero =>
    intro p
    exact ⟨0,p,Nat.zero_le _,by simp [pow_zero, pow_succ, Eight.run]⟩
  | succ t ih =>
    let u := pow U (2*t+1)
    have split : pow U (2*(t+1)+1) = u ++ pow U 2 := pow_add U (2*t+1) 2
    have skip := lower (fixedWindow (stepsSkip m) (a ++ u) b) (Nat.zero_le _)
    have shift := lower (shiftTime (a ++ u ++ I) (pow O 3 ++ pow U 2 ++ b) m) (Nat.le_refl _)
    have rest := ih a (pow U 2 ++ b)
    simp only [List.append_assoc] at skip shift rest
    have h := skip.trans (shift.trans rest)
    dsimp only [u] at h
    rw [split,Nat.mul_succ 2 t,pow_add U (2*t) 2,Nat.mul_succ]
    simpa only [u,List.append_assoc,Nat.zero_add,Nat.add_comm] using h

private theorem prepLower (p : W) (a t j : Nat) (ha : 1 ≤ a) :
    let d := 2*t+3
    let m := j+4
    AtLeast ((18*m)*t)
      (F (p ++ pow U a ++ pow V d ++ K) (O ++ pow U j ++ O ++ O))
      (F (p ++ pow U (a-1) ++ V ++ U ++ I ++ pow V m ++ K) (pow O 3 ++ pow U (d-3))) := by
  dsimp only
  let d := 2*t+3
  let m := j+4
  let q := j+2
  let l := p ++ pow U (a-1) ++ V
  let u := pow U (2*t+1)
  have lastU : pow U a = pow U (a-1) ++ U := by
    rw [← pow_succ, Nat.sub_add_cancel ha]
  have leftRun : pow U d = u ++ pow U 2 := pow_add U (2*t+1) 2
  have refl := fixedWindow (stepsReflect d j (by dsimp [d]; omega)) (p ++ pow U (a-1)) []
  have prior : AtLeast 0
      (F (p ++ pow U a ++ pow V d ++ K) (O ++ pow U j ++ O ++ O))
      (F (l ++ pow U d ++ I) (O ++ pow U q ++ pow O 5)) := by
    have h := lower refl (Nat.zero_le _)
    have padMore : ∀ (b : Nat) (l r : W), Tail (F l r) (F l (r ++ pow O b)) := by
      intro b l' r
      induction b with
      | zero => simpa using (Reach.refl (bl := false) (br := true) (F l' r))
      | succ b ih =>
        rw [pow_succ, ← List.append_assoc]
        exact ih.trans (.padR rfl _ _ _)
    have pad := untimed (tailWhole (padMore 5 (l ++ pow U d ++ I) (O ++ pow U q)))
    simp only [l,q,lastU,List.append_assoc,List.append_nil] at h pad ⊢
    exact h.trans pad
  have five : pow O 5 = O ++ O ++ pow O 3 := rfl
  have tr := lower (fixedWindow (stepsTurn q) (l ++ u) (pow O 3)) (Nat.zero_le _)
  have sh := lower (shiftTime (l ++ u ++ I) (pow O 3) m) (Nat.zero_le _)
  have rest := pairLower l [] m t
  simp only [leftRun,five,List.append_assoc,List.append_nil] at prior tr sh rest
  have all := prior.trans (tr.trans (sh.trans rest))
  simpa only [l,u,m,d,Nat.add_sub_cancel,Nat.zero_add,List.append_assoc] using all

-- The following two lemmas are from the published HaltWindow.lean.
-- Copyright 2026 maxilism, SPDX-License-Identifier: CC-BY-4.0.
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

/-- The final physical run includes its peel and one shift of all m blocks for
each removed pair. This stops at F1, before the move entering Z. -/
theorem terminal (k x : Nat) (hk : 1 ≤ k) (pos : Int) :
    ∃ n pos', 96*x^2+144*(k-1)*x ≤ n ∧
      Eight.run m3 n (encode (F (V ++ U ++ T ++ pow U 2 ++ pow T k ++ pow D x ++ V ++ K) []) pos) =
      encode (doneSite x k) pos' := by
  let p := V ++ U ++ T
  have vRun : pow V (2*(k-1)+3) = pow T k ++ V := by
    rw [T, haltBlockPower, show 2*(k-1)+3 = 2*k+1 by omega, pow_succ]
  have pe := peelTime (p ++ pow U 2 ++ pow T k) (4*x)
  have pe' := (pe.trans (pad _ _)).trans (pad _ _)
  have hp : AtLeast (96*x^2)
      (F (p ++ pow U 2 ++ pow T k ++ pow D x ++ V ++ K) [])
      (F (p ++ pow U 2 ++ pow T k ++ V ++ K) (O ++ pow U (8*x) ++ O ++ O)) := by
    have low : 96*x^2 ≤ 6*(4*x*(4*x))+20*(4*x)+0+0 := by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_zero]
      have h : 6*(4*x*(4*x)) = 96*(x*x) := by grind
      omega
    simpa only [D,haltBlockPower,List.append_assoc,show 2*(4*x) = 8*x by omega] using lower pe' low
  have hprep := prepLower p 2 (k-1) (8*x) (by decide)
  dsimp only at hprep
  rw [vRun,show 2*(k-1)+3-3 = 2*k-2 by omega] at hprep
  have hs := untimed (segWhole (haltSegment spill reflect turn shift k (8*x+4) hk))
  simp only [p,show pow U (2-1) = U by rfl,List.append_assoc] at hp hprep hs
  obtain ⟨n,i,hn,hi⟩ := (hp.trans (hprep.trans hs)) pos
  refine ⟨n,i,?_,?_⟩
  · have heq : 18*(8*x+4)*(k-1) = 144*(k-1)*x + 72*(k-1) := by grind
    omega
  · simpa only [doneSite,List.append_assoc] using hi

#print axioms terminal
end BB.ClockTerminal
