-- maxilism | CC BY 4.0 for original contributions
/- The machines use hzyhhzy's ordered stack algorithm. The 7×4 controller
   tries dyadic widths and the 10×3 controller writes [5,5,5,5,5,4]. -/
import TenWitness
import Seven
import Clock
import BusyBeaver
import LaverEnd

namespace LaverStacks

theorem sevenWitness : Witness Seven.M seven Seven.cfg :=
  ⟨seven_valid, by decide, Seven.start, Seven.spec⟩

def machine74 : TM.Physical 7 4 := Seven.size.physical
def machine103 : TM.Physical 10 3 := Ten.size.physical

/-- No assumption that the period threshold exists. -/
theorem detects74 : (∃ k, machine74.Halts k) ↔ ∃ q, RowThreshold 1 5 q := by
  simp only [machine74, TM.Size.halts_iff, sevenWitness.iff ordinary, seven_period, RowThreshold]

/-- The candidate order on the right need not be the first success. -/
theorem detects103 : (∃ k, machine103.Halts k) ↔
    ∃ m, 3 ≤ m ∧ (ordinary m).op ((ordinary m).op 4 5) 4 ≠ 2^m := by
  have test {m : Nat} (hm : 3 ≤ m) :
      Hit ordinary ten m ↔ (ordinary m).op ((ordinary m).op 4 5) 4 ≠ 2^m := by
    rw [ten_test ordinary hm, ten_row ordinary hm]
    exact not_congr (F_top ordinary (inOp ordinary (in4 hm) (in5 hm)) (by omega : 2 ≤ m))
  simp only [machine103, TM.Size.halts_iff, ten_criterion]
  constructor
  · rintro ⟨n,hw⟩
    exact ⟨n,hw.1,(test hw.1).mp hw.2.1⟩
  · rintro ⟨m,hm,h⟩
    obtain ⟨n,_,hw⟩ := first_win hm ((test hm).mpr h)
    exact ⟨n,hw⟩

/-- The clock of either physical machine grows at least doubly exponentially
    in the successful order. -/
def clock (q : Nat) := 2^(2^(q-1)-1)

private theorem paid {M : TM.Machine} {a n : Nat} {s : Stack} {cfg : Nat → Stack → TM.Cfg}
    (h : Witness M (a::a::s) cfg) (ha : a ≤ 6) (hn : 4 ≤ n)
    (hw : Wins ordinary (a::a::s) n) :
    ∃ k, clock n < k ∧ n < k ∧ TM.Halts M k := by
  obtain ⟨i,z,hi,c,hs⟩ := h.sim.winLong ordinary h.valid ha hn hw
  obtain ⟨k,hk,ht⟩ := (h.boot.chain c).halts hs
  obtain ⟨l,hl,hu⟩ := h.wins ordinary hw
  rw [hu.unique ht] at hl
  exact ⟨k,by unfold clock; omega,hl,ht⟩

theorem bound74 {q : Nat} (hq : RowThreshold 1 5 q) :
    ∃ k, machine74.Halts k ∧ clock q < k ∧ q < k ∧ k ≤ BB 7 4 := by
  have hw := (seven_period ordinary q).mpr hq
  obtain ⟨k,hc,hl,h⟩ := paid (a := 6) (s := [6,6,5,4]) sevenWitness (by decide)
    (Nat.le_trans (by decide) hq.1.1) hw
  exact ⟨k,(Seven.size.halts_iff k).mpr h,hc,hl,bb_ge Seven.size h⟩

/-- Consequences of any halt, without a period hypothesis. -/
theorem halt103_forces {k : Nat} (h : machine103.Halts k) :
    ∃ a q v n, RowThreshold 1 5 a ∧ RowThreshold 5 3 q ∧ RowThreshold 5 q v ∧
      Wins ordinary ten n ∧ 8 ≤ q ∧ q < a ∧ a + (q-4) ≤ v ∧ v + 3 ≤ n ∧
      clock (v+3) ≤ clock n ∧ clock n < k ∧ n < k ∧ k ≤ BB 10 3 := by
  have hm := (Ten.size.halts_iff k).mp h
  obtain ⟨n, hn, hw⟩ := tenWitness.detected ordinary hm
  obtain ⟨a,q,v,ha,hq,hv,h8,hqa,hav,h3⟩ := ten_forces_gap hw.1 hw.2.1
  obtain ⟨j,c,_,hj⟩ := paid (a := 5) (s := [5,5,5,4]) tenWitness (by decide) (by omega) hw
  rw [← hm.unique hj] at c
  have mono : clock (v+3) ≤ clock n := by
    have : 2^(v+3-1) ≤ 2^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨a,q,v,n,ha,hq,hv,hw,h8,hqa,hav,h3,mono,c,hn,bb_ge Ten.size hm⟩

/-- A sufficient criterion from rows 5 and 4. -/
theorem bound103 {q u : Nat} (hq : RowThreshold 5 3 q) (hu : RowThreshold 4 q u) :
    ∃ v n k, RowThreshold 5 q v ∧ v + 3 ≤ n ∧ n < u ∧ Wins ordinary ten n ∧
      machine103.Halts k ∧ clock n < k ∧ n < k ∧ k ≤ BB 10 3 := by
  obtain ⟨n,hw,l⟩ := ten_exists_row hq hu
  obtain ⟨_,q',v,_,hq',hv,h8,_,hav,h3⟩ := ten_forces_gap hw.1 hw.2.1
  have e : q' = q := First.unique hq' hq
  subst q'
  obtain ⟨k,hc,hl,h⟩ := paid (a := 5) (s := [5,5,5,4]) tenWitness (by decide) (by omega) hw
  exact ⟨v,n,k,hv,h3,l,hw,(Ten.size.halts_iff k).mpr h,hc,hl,bb_ge Ten.size h⟩

end LaverStacks

#print axioms LaverStacks.sevenWitness
#print axioms LaverStacks.detects74
#print axioms LaverStacks.detects103
#print axioms LaverStacks.bound74
#print axioms LaverStacks.halt103_forces
#print axioms LaverStacks.bound103
