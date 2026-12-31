-- maxilism | CC BY 4.0 for original contributions
import LaverFamily
import StackEval
import TM

namespace LaverStacks
open TM

/-- A positive-step ordered stack implementation on blank tape. -/
structure Witness (M : Machine) (root : Stack) (cfg : Nat → Stack → Cfg) : Prop where
  valid : Valid 8 root
  length : 2 ≤ root.length
  boot : Many M 3 blank (cfg 8 root)
  sim : Spec (Later M) (Stop M) cfg root

namespace Witness
variable {M : Machine} {root : Stack} {cfg : Nat → Stack → Cfg} (w : Witness M root cfg)

include w in
theorem wins (T : Family) {n : Nat} (hw : Wins T root n) :
    ∃ k, n < k ∧ Halts M k := by
  obtain ⟨j,s,hj,h,hs⟩ := w.sim.win T w.valid w.length hw
  obtain ⟨k,hk,ht⟩ := (w.boot.chain h).halts hs
  exact ⟨k,by omega,ht⟩

include w in
theorem seen (T : Family) {k : Nat} (h : Halts M k) : ∃ n, 3 ≤ n ∧ Hit T root n := by
  by_cases he : ∃ n, 3 ≤ n ∧ Hit T root n
  · exact he
  · obtain ⟨j,s,hj,hc⟩ := w.sim.misses T w.valid w.length (fun i hi hit => he ⟨i,hi,hit⟩) k
    have := (w.boot.chain hc).bound h
    omega

include w in
theorem detected (T : Family) {k : Nat} (h : Halts M k) : ∃ n, n < k ∧ Wins T root n := by
  obtain ⟨m,hm,hit⟩ := w.seen T h
  obtain ⟨n,_,hn⟩ := first_win hm hit
  obtain ⟨j,hj,hh⟩ := w.wins T hn
  exact ⟨n, by rwa [h.unique hh], hn⟩

include w in
theorem iff (T : Family) : (∃ k, Halts M k) ↔ ∃ n, Wins T root n := by
  constructor
  · rintro ⟨k,hk⟩; obtain ⟨n,_,h⟩ := w.detected T hk; exact ⟨n,h⟩
  · rintro ⟨n,h⟩; obtain ⟨k,_,hk⟩ := w.wins T h; exact ⟨k,hk⟩

end Witness

theorem seven_valid : Valid 8 seven := by simp [Valid, seven]
theorem ten_valid : Valid 8 ten := by simp [Valid, ten]

end LaverStacks

#print axioms LaverStacks.Witness.wins
#print axioms LaverStacks.Witness.seen
#print axioms LaverStacks.Witness.detected
#print axioms LaverStacks.Witness.iff
#print axioms LaverStacks.seven_valid
#print axioms LaverStacks.ten_valid
