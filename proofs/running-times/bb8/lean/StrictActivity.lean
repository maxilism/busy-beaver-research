import DebtJoin
import DebtSimulation
import FullClock
import Rank56FirstClock

namespace Activity
open Eight Eight.Q
open M8Span (FirstHalt cfg)

theorem seed_guard : Guard Seed56.sourceSeed :=
  ⟨Seed56.source_guard, by simp [Good,Seed56.sourceSeed]⟩

theorem seed_clock (n : Nat) : cfg standard (44478 + elapsed n Seed56.sourceSeed) =
    relabel (embed (run m3 n Seed56.sourceSeed)) := by
  change run standard (44478 + _) blank = _
  rw [run_add, Join.seed, simulate _ seed_guard]

private theorem countHead (r : List Bool) :
    (r.headD false :: r.drop 1).count true = r.count true := by cases r <;> rfl

private theorem final_move {c : Cfg} (hq : c.q = F) (hb : c.read = true) (g : Guard c) :
    let z := step standard (relabel (embed c))
    z.q = Z ∧ BB.ones z + 1 = BB.ones c := by
  rcases c with ⟨q,p,l,b,r⟩; change q = F at hq; change b = true at hb; subst q; subst b
  obtain ⟨s,rfl⟩ := g.1.2.2 rfl
  refine ⟨rfl,?_⟩
  change ((true :: false :: true :: s).count true + (r.headD false :: r.drop 1).count true) + 1 =
    (true :: true :: s).count true + (true :: r).count true
  rw [countHead]; simp; omega

/-- Exact first halt and population upon reaching the native F1 slot. -/
theorem first_from_seed {n : Nat} {c : Cfg} (hc : run m3 n Seed56.sourceSeed = c)
    (hq : c.q = F) (hb : c.read = true) :
    let t := 44478 + elapsed n Seed56.sourceSeed + 1
    FirstHalt standard t ∧ (cfg standard t).q = Z ∧ BB.ones (cfg standard t) + 1 = BB.ones c := by
  dsimp only
  have atPre := (seed_clock n).trans (congrArg (fun d => relabel (embed d)) hc)
  have live : standard (cfg standard (44478 + elapsed n Seed56.sourceSeed)).q
      (cfg standard (44478 + elapsed n Seed56.sourceSeed)).read ≠ none := by
    rw [atPre]; change standard (rename c.q) c.read ≠ none; rw [hq,hb]; decide
  have endp := final_move hq hb (hc ▸ guard_run n seed_guard)
  have eq := M8Span.cfg_succ standard (44478 + elapsed n Seed56.sourceSeed)
  rw [atPre] at eq
  have state := (congrArg Cfg.q eq).trans endp.1
  refine ⟨⟨fun i hi => RankClock.active_through live (by omega), ?_⟩, state, ?_⟩
  · rw [state]; cases (cfg standard _).read <;> rfl
  · rw [eq]; exact endp.2

/-- The gain over the exact published blank clock consists of a verified 9,235-move
    prefix surplus plus twice the number of native A transitions remaining after the seed. -/
theorem exact_gain :
    ∃ n, let old := PublishedClock.totalClock 27 2
         let t := old + 9235 + 2*aCalls n Seed56.sourceSeed
         (run m3 n Seed56.sourceSeed).q = F ∧ (run m3 n Seed56.sourceSeed).read = true ∧
         FirstHalt Record.standard old ∧ FirstHalt standard t ∧ (cfg standard t).q = Z ∧
         BB.ones (cfg standard t) + 1 = RankSix.score 27 2 := by
  obtain ⟨n,p,_,_,_,_,_,hr⟩ := PublishedClock.from_macro_bounds BB.ClockPhysical.rankOne BB.ClockTerminal.terminal
  have hold := RankClock.first_from_seed hr rfl rfl
  have same := RankClock.unique_first hold PublishedClock.exact_blank_clock
  have h := first_from_seed hr rfl rfl
  obtain ⟨T, firstT, _, oldScore⟩ := RankClock.first_score_of_m3 hr rfl rfl
  obtain ⟨T', firstT', _, pub⟩ := RankClock.published_first
  cases RankClock.unique_first firstT firstT'
  have eq : 44478 + elapsed n Seed56.sourceSeed + 1 = PublishedClock.totalClock 27 2 +
      9235 + 2*aCalls n Seed56.sourceSeed := by unfold elapsed; omega
  refine ⟨n,?_,?_,PublishedClock.exact_blank_clock,?_,?_,?_⟩
  · rw [hr]; rfl
  · rw [hr]; rfl
  · rw [← eq]; exact h.1
  · rw [← eq]; exact h.2.1
  · rw [← eq]; exact h.2.2.trans (oldScore.symm.trans pub)

theorem strict_first_halt :
    ∃ T, FirstHalt standard T ∧ PublishedClock.totalClock 27 2 + 9235 ≤ T ∧
      (cfg standard T).q = Z ∧ BB.ones (cfg standard T) + 1 = RankSix.score 27 2 := by
  obtain ⟨n, _, _, _, first, state, score⟩ := exact_gain
  exact ⟨_, first, Nat.le_add_right _ _, state, score⟩

#print axioms exact_gain
#print axioms strict_first_halt
end Activity
