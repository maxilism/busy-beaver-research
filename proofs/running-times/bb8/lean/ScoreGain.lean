import StrictActivity

namespace Activity
open Eight
open M8Span (cfg FirstHalt)

/-- Count how many net marks can be produced before the next native A.
    A0 B0 C0 E0 F0 returns to A and creates five, so the local coefficient is tight. -/
private def allowance : Q → Nat
  | .A => 0 | .B => 4 | .C => 3 | .D => 4 | .E => 2 | .F => 1 | .G => 4 | .H => 0 | .Z => 0
private def credit (c : Cfg) := BB.ones c + allowance c.q

-- Physical population bookkeeping, as in the published-proof companion Rate.lean.
private def digit (b : Bool) : Nat := if b then 1 else 0

private theorem headCount (w : List Bool) :
    digit (w.headD false) + (w.drop 1).count true = w.count true := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> simp [digit,Nat.add_comm]

private theorem pushCount (b : Bool) (w : List Bool) :
    (pushCell b w).count true = digit b + w.count true := by
  cases b <;> cases w <;> simp [digit,pushCell,List.count_cons,Nat.add_comm]

private theorem population (a : Action) (c : Cfg) :
    BB.ones (exec a c) + digit c.read = BB.ones c + digit a.bit := by
  have stack (b : Bool) (w : List Bool) : (b::w).count true = digit b + w.count true := by
    cases b <;> simp [digit,Nat.add_comm]
  cases d : a.right <;> simp only [exec,d,Bool.false_eq_true, ↓reduceIte, BB.ones, stack,
    pushCount]
  · have := headCount c.left; omega
  · have := headCount c.right; omega

private theorem transitionAllowance {q : Q} {b : Bool} {a : Action} (h : m3 q b = some a) :
    digit a.bit + allowance a.dest ≤ (if q = .A then 5 else 0) + digit b + allowance q := by
  cases q <;> cases b <;> simp [m3] at h <;> subst a <;> decide

private theorem credit_step (c : Cfg) : credit (step m3 c) ≤ 5*aFee c + credit c := by
  cases act : m3 c.q c.read with
  | none => simp [step, act]
  | some a =>
    have h := transitionAllowance act
    have hp := population a c
    have dest : (exec a c).q = a.dest := by cases dir : a.right <;> simp [exec, dir]
    simp only [step,act,credit,dest,aFee]
    split <;> rename_i hq <;> simp only [hq,↓reduceIte] at h ⊢ <;> omega

private theorem credit_run (n : Nat) (c : Cfg) : credit (run m3 n c) ≤ 5*aCalls n c + credit c := by
  induction n generalizing c with
  | zero => simp [run,aCalls]
  | succ n ih =>
    have := ih (step m3 c)
    have := credit_step c
    rw [run,aCalls]; omega

set_option maxRecDepth 4096 in
private theorem starting : credit Seed56.sourceSeed = 240 := by decide

private theorem arith (a s old : Nat) (h : s+1 ≤ 5*a+240) :
    5*(old+9235)+2*s ≤ 5*(old+9235+2*a)+2*239 := by omega

private theorem budget (n : Nat) (hq : (run m3 n Seed56.sourceSeed).q = .F) :
    BB.ones (run m3 n Seed56.sourceSeed)+1 ≤ 5*aCalls n Seed56.sourceSeed+240 := by
  have h := credit_run n Seed56.sourceSeed
  rw [starting,credit,hq] at h
  exact h

private theorem same_score (n : Nat) (hq : (run m3 n Seed56.sourceSeed).q = .F)
    (hb : (run m3 n Seed56.sourceSeed).read = true) :
    BB.ones (run m3 n Seed56.sourceSeed) = RankSix.score 27 2 := by
  obtain ⟨j,fj,_,pop⟩ := RankClock.first_score_of_m3 (n:=n) rfl hq hb
  obtain ⟨k,fk,_,oldScore⟩ := RankClock.published_first
  rw [RankClock.unique_first fj fk] at pop
  exact pop.symm.trans oldScore

/-- Not just a finite prefix advantage: the additional physical moves after the seed
    are at least two fifths of the increase in population on the published trajectory. -/
theorem score_linear_gain : ∃ T, FirstHalt standard T ∧
    5*(PublishedClock.totalClock 27 2 + 9235) + 2*RankSix.score 27 2 ≤ 5*T + 2*239 ∧
    BB.ones (cfg standard T) + 1 = RankSix.score 27 2 := by
  obtain ⟨n,hq,hb,_,first,_,score⟩ := exact_gain
  have b := budget n hq
  have b' := (same_score n hq hb) ▸ b
  exact ⟨_,first,arith _ _ _ b',score⟩

#print axioms score_linear_gain
end Activity
