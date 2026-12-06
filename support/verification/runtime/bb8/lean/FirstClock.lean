import Conclusion
import M8Span

namespace RankClock
open Eight
open M8Span (FirstHalt cfg)

abbrev atTime (n : Nat) := cfg Record.standard n

/-- Counts actual transitions of the printed machine for the guarded M3 trajectory. -/
def traceCost : Nat → Cfg → Nat
  | 0, _ => 0
  | n+1, c => Record.cost c + traceCost n (step m3 c)

theorem traceCost_add (n m : Nat) (c : Cfg) :
    traceCost (n+m) c = traceCost n c + traceCost m (run m3 n c) := by
  induction n generalizing c with
  | zero => simp [traceCost, run]
  | succ n ih => rw [Nat.succ_add]; simp only [traceCost, run, ih, Nat.add_assoc]

theorem traceCost_ge (n : Nat) (c : Cfg) : n ≤ traceCost n c := by
  induction n generalizing c with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [traceCost]
    have costPos : 0 < Record.cost c := by unfold Record.cost; split <;> decide
    have := ih (step m3 c)
    omega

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

theorem fixed_into_future {t : Table} {n : Nat}
    (h : t (cfg t n).q (cfg t n).read = none) (k : Nat) :
    cfg t (n+k) = cfg t n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, M8Span.cfg_succ, ih, step, h]

/-- All moves preceding a reached live endpoint were taken in defined slots. -/
theorem active_through {t : Table} {n i : Nat}
    (live : t (cfg t n).q (cfg t n).read ≠ none) (hi : i ≤ n) :
    t (cfg t i).q (cfg t i).read ≠ none := by
  intro h
  have eq := fixed_into_future h (n-i)
  rw [Nat.add_sub_of_le hi] at eq
  exact live (eq ▸ h)

/-- A counted segment ending in a live configuration is wholly before the first halt. -/
theorem segment_before_first {t : Table} {p m T : Nat} {c d : Cfg}
    (first : FirstHalt t T) (prefixRun : cfg t p = c) (segment : run t m c = d)
    (live : t d.q d.read ≠ none) : p + m < T := by
  have e : cfg t (p+m) = d := (run_add t p m blank).trans ((congrArg (run t m) prefixRun).trans segment)
  apply Nat.lt_of_not_ge
  intro h
  exact active_through (e ▸ live) h first.halt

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
    rw [atTime, M8Span.cfg_succ]
    change (step Record.standard (atTime n)).q = .Z
    rw [atPre]
    cases c with | mk q p l b r => change q = .A at hq; change b = true at hb; subst q; subst b; rfl

/-- Exact first halt, including its transition, for any seed trajectory into M3 F1. -/
theorem first_from_seed {n : Nat} {c : Cfg} (h : run m3 n Seed56.sourceSeed = c)
    (hq : c.q = .F) (hb : c.read = true) :
    FirstHalt Record.standard (35243 + traceCost n Seed56.sourceSeed + 1) := by
  apply first_of_A1 ((seed_clock n).trans (congrArg Record.relabel h))
  · change Record.swap c.q = .A
    rw [hq]; rfl
  · exact hb

/-- A weighted suffix can be charged after an arbitrary simulated prefix from the seed. -/
theorem first_from_suffix {p n : Nat} {c d : Cfg} (prefixRun : run m3 p Seed56.sourceSeed = c)
    (suffixRun : run m3 n c = d) (hq : d.q = .F) (hb : d.read = true) :
    FirstHalt Record.standard
      (35243 + traceCost p Seed56.sourceSeed + traceCost n c + 1) := by
  have e : run m3 (p+n) Seed56.sourceSeed = d := by rw [run_add, prefixRun, suffixRun]
  have h := first_from_seed e hq hb
  simpa only [traceCost_add, prefixRun, Nat.add_assoc] using h

private theorem countHead (r : List Bool) :
    (r.headD false :: r.drop 1).count true = r.count true := by
  cases r <;> rfl

/-- The final A1 rewrites an already marked square and preserves the population. -/
private theorem final_score {c : Cfg} (hq : c.q = .F) (hb : c.read = true) :
    BB.ones (step Record.standard (Record.relabel c)) = BB.ones c := by
  rcases c with ⟨q,p,l,b,r⟩
  change q = .F at hq
  change b = true at hb
  subst q; subst b
  change (true :: l).count true + (r.headD false :: r.drop 1).count true =
    l.count true + (true :: r).count true
  rw [countHead]
  simp only [List.count_cons_self]
  omega

theorem first_score_of_m3 {n : Nat} {c : Cfg} (h : run m3 n Seed56.sourceSeed = c)
    (hq : c.q = .F) (hb : c.read = true) :
    ∃ T, FirstHalt Record.standard T ∧ n ≤ T ∧ BB.ones (cfg Record.standard T) = BB.ones c := by
  refine ⟨_, first_from_seed h hq hb, ?_, ?_⟩
  · have := traceCost_ge n Seed56.sourceSeed
    omega
  · rw [M8Span.cfg_succ]
    change BB.ones (step Record.standard (atTime _)) = _
    rw [seed_clock, h]
    exact final_score hq hb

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
  obtain ⟨T, _, hT, eq⟩ := M8Span.first_halt_of_reached last
  exact ⟨T,hT, (congrArg Cfg.q (eq.trans hz)).trans hq, (congrArg BB.ones (eq.trans hz)).trans hones⟩

/-- Each constructor records a defined physical transition, including a last move into Z. -/
inductive Moves (t : Table) : Nat → Cfg → Cfg → Prop
  | nil (c : Cfg) : Moves t 0 c c
  | snoc {n : Nat} {c d : Cfg} {a : Action} (past : Moves t n c d)
      (fired : t d.q d.read = some a) : Moves t (n+1) c (exec a d)

theorem moves_through {t : Table} {T : Nat} (first : FirstHalt t T) (n : Nat) (le : n ≤ T) :
    Moves t n blank (cfg t n) := by
  induction n with
  | zero => exact .nil _
  | succ k ih =>
    obtain ⟨a,act⟩ := Option.ne_none_iff_exists'.mp (first.before k (by omega))
    rw [M8Span.cfg_succ, step, act]
    exact .snoc (ih (by omega)) act

theorem published_moves :
    ∃ T z, Moves Record.standard T blank z ∧ FirstHalt Record.standard T ∧
      z.q = .Z ∧ BB.ones z = RankSix.score 27 2 := by
  obtain ⟨T,first,z,score⟩ := published_first
  exact ⟨T,atTime T,moves_through first T (Nat.le_refl T),first,z,score⟩

#print axioms first_score_of_m3
#print axioms published_moves
#print axioms first_from_suffix
#print axioms published_first
end RankClock
