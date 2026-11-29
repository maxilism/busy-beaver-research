-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Conclusion

namespace RankClock
open Eight

abbrev cfg (t : Table) (i : Nat) := run t i blank

theorem cfg_succ (t : Table) (i : Nat) : cfg t (i+1) = step t (cfg t i) :=
  run_add t i 1 blank

/-- Exactly n defined moves, ending at an undefined instruction. -/
structure FirstHalt (t : Table) (n : Nat) : Prop where
  before : ∀ i, i < n → t (cfg t i).q (cfg t i).read ≠ none
  halt : t (cfg t n).q (cfg t n).read = none

private theorem fixed_after {t : Table} {n : Nat} (h : t (cfg t n).q (cfg t n).read = none)
    (k : Nat) : cfg t (n+k) = cfg t n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, cfg_succ, ih, step, h]

/-- An arbitrary reached undefined slot gives a first halt with exactly the same configuration. -/
theorem first_halt_of_reached {t : Table} {j : Nat} (last : t (cfg t j).q (cfg t j).read = none) :
    ∃ n, n ≤ j ∧ FirstHalt t n ∧ cfg t n = cfg t j := by
  induction j with
  | zero => exact ⟨0, Nat.le_refl _, ⟨fun _ h => by omega, last⟩, rfl⟩
  | succ j ih =>
    by_cases h : t (cfg t j).q (cfg t j).read = none
    · obtain ⟨n,hn,first,e⟩ := ih h
      exact ⟨n, by omega, first, e.trans (fixed_after h 1).symm⟩
    · refine ⟨j+1, Nat.le_refl _, ⟨?_, last⟩, rfl⟩
      intro i hi halt
      have e := fixed_after halt (j-i)
      rw [show i + (j-i) = j by omega] at e
      exact h (e ▸ halt)

abbrev atTime (n : Nat) := cfg Record.standard n

/-- Counts actual transitions of the printed machine for the guarded M3 trajectory. -/
def traceCost : Nat → Cfg → Nat
  | 0, _ => 0
  | n+1, c => Record.cost c + traceCost n (step m3 c)

theorem traceCost_run (n : Nat) (c : Cfg) (h : Record.guarded c) :
    run Record.machine (traceCost n c) c = run m3 n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [traceCost, run_add, Record.one _ h]
    exact ih _ (Record.guards_step _ h)

set_option maxRecDepth 4096 in
theorem seed_clock (n : Nat) :
    atTime (35243 + traceCost n Seed56.sourceSeed) =
      Record.relabel (run m3 n Seed56.sourceSeed) := by
  change run Record.standard (35243 + traceCost n Seed56.sourceSeed) blank = _
  rw [run_add, Seed56.checked]
  change run Record.standard (traceCost n Seed56.sourceSeed) (Record.relabel Seed56.sourceSeed) = _
  exact (Record.swap_run _ _).trans (congrArg Record.relabel (traceCost_run _ _ Seed56.source_guard))

theorem undefined_iff_z (c : Cfg) :
    Record.standard c.q c.read = none ↔ c.q = .Z := by
  cases c with | mk q p l b r => cases q <;> cases b <;> dsimp <;> decide

/-- All moves preceding a reached live endpoint were taken in defined slots. -/
theorem active_through {t : Table} {n i : Nat}
    (live : t (cfg t n).q (cfg t n).read ≠ none) (hi : i ≤ n) :
    t (cfg t i).q (cfg t i).read ≠ none := by
  intro h
  have eq := fixed_after h (n-i)
  rw [Nat.add_sub_of_le hi] at eq
  exact live (eq ▸ h)

/-- Immediately before the printed final move the ordinary A1 instruction is live. -/
theorem first_of_A1 {n : Nat} {c : Cfg} (atPre : atTime n = c)
    (hq : c.q = .A) (hb : c.read = true) : FirstHalt Record.standard (n+1) := by
  have live : Record.standard (atTime n).q (atTime n).read ≠ none := by
    rw [atPre, hq, hb]; decide
  constructor
  · intro i hi
    exact active_through live (by omega)
  · change Record.standard (atTime (n+1)).q (atTime (n+1)).read = none
    apply (undefined_iff_z _).mpr
    rw [atTime, RankClock.cfg_succ]
    change (step Record.standard (atTime n)).q = .Z
    rw [atPre]
    cases c with | mk q p l b r => change q = .A at hq; change b = true at hb; subst q; subst b; rfl

theorem unique_first {t : Table} {m n : Nat} (hm : FirstHalt t m) (hn : FirstHalt t n) :
    m = n := by
  by_cases h : m < n
  · exact (hn.before m h hm.halt).elim
  by_cases h' : n < m
  · exact (hm.before n h' hn.halt).elim
  omega

/-- The actual first halt of the published blank-start table has precisely the published score. -/
theorem published_first :
    ∃ T, FirstHalt Record.standard T ∧ (atTime T).q = .Z ∧
      BB.ones (atTime T) = RankSix.score 27 2 := by
  obtain ⟨j,z,hz,hq,hones,_⟩ := BB.rank56_halts
  have last := (undefined_iff_z _).mpr ((congrArg Cfg.q hz).trans hq)
  obtain ⟨T, _, hT, eq⟩ := RankClock.first_halt_of_reached last
  exact ⟨T,hT, (congrArg Cfg.q (eq.trans hz)).trans hq, (congrArg BB.ones (eq.trans hz)).trans hones⟩

end RankClock
