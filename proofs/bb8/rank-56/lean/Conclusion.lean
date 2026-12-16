-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Seed56
import Interpret
import Semantics
import ShiftTurn
import Reflect
import Skip
import Spill
import CloseWindow
import ResetWindow
import Prepare
import FinishPrep
import Raise
import Feedback
import HaltWindow

namespace BB
open Eight

/-- The number of marked cells on a physical two-way tape. -/
def ones (c : Eight.Cfg) : Nat :=
  c.left.count true + (c.read :: c.right).count true

private theorem count_head (r : W) :
    (r.headD false :: r.drop 1).count true = r.count true := by
  cases r <;> rfl

theorem ones_encode (s : Site) (p : Int) :
    ones (encode s p) = s.l.count true + s.r.count true := by
  unfold ones encode
  rw [trim_count_true, List.count_reverse]
  exact congrArg (s.l.count true + ·)
    (by simpa only [List.count_cons, trim_count_true] using count_head s.r)

/-- The standard machine's A1 instruction is the final F1 in M3's labels. -/
private theorem final_write (c : Eight.Cfg) (hq : c.q = Q.A) (hb : c.read = true) :
    (step Record.standard c).q = Q.Z ∧ ones (step Record.standard c) = ones c := by
  rcases c with ⟨q,p,l,b,r⟩
  change q = Q.A at hq
  change b = true at hb
  subst q
  subst b
  refine ⟨rfl, ?_⟩
  change (true :: l).count true + (r.headD false :: r.drop 1).count true =
    l.count true + (true :: r).count true
  rw [count_head]
  simp only [List.count_cons_self]
  omega

private theorem count_pow (w : W) (n : Nat) :
    (pow w n).count true = n * w.count true := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, List.count_append, ih, Nat.succ_mul]

theorem ones_doneSite (x k : Nat) (pos : Int) :
    ones (encode (doneSite x k) pos) = 16*x + 25 + (2*k-1) := by
  rw [ones_encode]
  simp only [doneSite, F, List.count_append, count_pow]
  change 2*2 + 1 + 1 + (8*x+8)*2 + 2 + (1+(2*k-1)*1) = _
  omega

private theorem from_prehalting_seed {n : Nat} {c : Eight.Cfg}
    (hrun : run m3 n Seed56.sourceSeed = c) (hq : c.q = Q.F) (hb : c.read = true) :
    ∃ t z, run Record.standard t blank = z ∧ z.q = Q.Z ∧ ones z = ones c := by
  obtain ⟨t, ht⟩ := Seed56.from_seed n
  rw [hrun] at ht
  have hA : (Record.relabel c).q = Q.A := by
    change Record.swap c.q = Q.A
    rw [hq]
    rfl
  obtain ⟨hz, hones⟩ := final_write (Record.relabel c) hA hb
  refine ⟨(35243+t)+1, step Record.standard (Record.relabel c), ?_, hz, hones⟩
  rw [run_add, ht]
  rfl

set_option maxRecDepth 4096 in
private theorem encode_seed :
    encode (site (.run (Recursion.ranks (Recursion.units Recursion.edge 2) (RankSix.rank 27)) 0))
      227 = Seed56.sourceSeed := by decide

private theorem done_count (j p : Nat) (pos : Int) :
    ones (encode (doneSite (RankSix.last j p) (4*RankSix.middle j p)) pos) =
      RankSix.score j p := by
  rw [ones_doneSite]
  have hpos := RankSix.middle_pos j p
  unfold RankSix.score
  omega

/-- A physical halt and its productivity, conditional only on the three register rules. -/
theorem rank56_halts_of_rules (raise : RaiseRule) (feedback : FeedbackRule) (halt : HaltRule) :
    ∃ t z, run Record.standard t blank = z ∧ z.q = Q.Z ∧
      ones z = RankSix.score 27 2 ∧
      ScoreBound.fw (ScoreBound.fw (ScoreBound.fw 13)) < ones z := by
  have hpath := interpret raise feedback halt (RankSix.to_terminal 27 2)
  obtain ⟨n, pos, hrun⟩ := realize hpath 227
  rw [encode_seed] at hrun
  obtain ⟨t, z, ht, hz, hw⟩ := from_prehalting_seed hrun rfl rfl
  have heq := hw.trans (done_count 27 2 pos)
  exact ⟨t, z, ht, hz, heq, heq ▸ Record.beats_M8_upper⟩

/-- The standard eight-state machine started on blank reaches Z with the rank-56 score. -/
theorem rank56_halts :
    ∃ t z, run Record.standard t blank = z ∧ z.q = Q.Z ∧
      ones z = RankSix.score 27 2 ∧
      ScoreBound.fw (ScoreBound.fw (ScoreBound.fw 13)) < ones z := by
  have hpeel := peel reflect
  have hprep := preparation reflect turn shift skip
  have hfinish := finishPrep spill reflect closeWin shift
  exact rank56_halts_of_rules (raiseWin hpeel hprep hfinish)
    (feedback hpeel hprep hfinish resetWin shift)
    (haltWin hpeel hprep spill reflect turn shift)

#print axioms rank56_halts

end BB
