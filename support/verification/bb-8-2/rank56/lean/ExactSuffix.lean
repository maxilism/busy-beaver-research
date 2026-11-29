-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import PrintedTerminal
import ClockSites
import FirstHalt

namespace PublishedClock
open Eight BB
open Recursion (Word ranks units)
open RankSix (pairBits)

set_option maxRecDepth 2048 in
private theorem stripExact (w : Word) (m x : Nat) (pos : Int) :
    let z := Recursion.iter (Recursion.f 1) m x
    ∃ n p, n+32*x^2+304*x+296*m = 32*z^2+304*z ∧ Eight.run Record.standard n
      (Record.relabel (BB.encode (runSite (ranks (units w m) 1) x) pos)) =
      Record.relabel (BB.encode (runSite (ranks w 1) z) p) := by
  induction m generalizing pos x with
  | zero => exact ⟨0,pos, by simp [Recursion.iter],by simp [Recursion.iter,Eight.run]⟩
  | succ m ih =>
    obtain ⟨p,h⟩ := BB.PrintedClock.rankOneExact (pairBits (units w m)) x pos
    obtain ⟨n,q,e,tail⟩ := ih (2*x+2) p
    simp only [Recursion.iter,Suffix.f_one]
    refine ⟨(96*x^2+560*x+440)+n,q,?_,?_⟩
    · have idn : (96*x^2+560*x+440)+32*x^2+304*x+296 =
        32*(2*x+2)^2+304*(2*x+2) := by grind
      clear h tail ih
      omega
    · rw [run_add]
      simp only [siteBits,bits_ranks,unit_succ,show pow T 1 = T by rfl,List.append_assoc] at h tail ⊢
      rw [h,tail]

set_option maxRecDepth 8192 in
private theorem join_exact {r z L P : Nat} (hr : 0 < r) {entry : Int}
    (atEntry : RankClock.cfg Record.standard P = Record.relabel (BB.encode
      (site (Suffix.stripStart Suffix.terminalBase r L)) entry))
    (hz : Recursion.iter (Recursion.f 1) L 0 = z) :
    ∃ T, RankClock.FirstHalt Record.standard T ∧
      T+296*L = P+128*z^2+(208*r+768)*z+140*r+372 := by
  obtain ⟨t,p,e,h⟩ := stripExact (ranks Suffix.terminalBase (r-1)) L 0 entry
  simp only [hz, Nat.mul_zero,Nat.zero_pow (by decide : 0<2),Nat.add_zero] at e
  simp only [hz,Recursion.ranks_add,show r-1+1=r by omega] at h
  obtain ⟨q,fin⟩ := BB.PrintedClock.terminalPreExact (r-1) z p
  rw [show r-1+1=r by omega, ← terminalSite] at fin
  let f := 96*z^2+208*(r-1)*z+672*z+140*(r-1)+511
  have pre : RankClock.atTime (P+t+f) = Record.relabel (BB.encode (doneSite z r) q) := by
    change Eight.run Record.standard ((P+t)+f) blank = _
    rw [run_add _ (P+t) f,run_add _ P t]
    change Eight.run Record.standard f (Eight.run Record.standard t (RankClock.cfg Record.standard P)) = _
    rw [atEntry]
    change Eight.run Record.standard f (Eight.run Record.standard t
      (Record.relabel (BB.encode (runSite (ranks (units (ranks Suffix.terminalBase (r-1)) L) 1) 0) entry))) = _
    rw [h]
    exact fin
  refine ⟨P+t+f+1,RankClock.first_of_A1 pre rfl rfl,?_⟩
  have coeff : (208*r+768)*z = 208*(r-1)*z+976*z := by
    rw [show 208*r+768=208*(r-1)+976 by omega,Nat.add_mul]
  rw [coeff]
  dsimp [f]
  omega

/-- P is the actual blank-to-strip-entry time, and its terminal suffix has the
exact indicated duration, including the move into Z. -/
theorem published_exact_suffix :
    let z := RankSix.last 27 2
    let r := 4*RankSix.middle 27 2
    ∃ T P L p, RankClock.FirstHalt Record.standard T ∧ 35243 ≤ P ∧
      RankClock.cfg Record.standard P = Record.relabel (BB.encode (site (Suffix.stripStart Suffix.terminalBase r L)) p) ∧
      z+2 = 2^(L+1) ∧ T+296*L = P+128*z^2+(208*r+768)*z+140*r+372 := by
  obtain ⟨L,_,reached,hz⟩ := Suffix.published_strip
  obtain ⟨n,p,path⟩ := phasePrefix _ _ reached 227
  rw [publishedSeed] at path
  have entry := (RankClock.seed_clock n).trans (congrArg Record.relabel path)
  have pos_mul (v : Nat) (hp : 0 < v) : 0 < 4*v := by omega
  obtain ⟨T,h,e⟩ := join_exact (pos_mul _ (RankSix.middle_pos 27 2)) entry hz
  exact ⟨T,_,L,p,h,Nat.le_add_right _ _,entry,hz ▸ Suffix.strip_value L,e⟩

#print axioms published_exact_suffix
end PublishedClock
