import StripClock
import FirstClock
import CountedRaise
import TerminalCost
import PublishedArithmetic

namespace PublishedClock
open Eight

/-- The published eight-state machine, started on blank, first enters Z at
    a move count T satisfying twice T strictly greater than its score squared. -/
theorem rank56_first_clock :
    ∃ T, M8Span.FirstHalt Record.standard T ∧
      (M8Span.cfg Record.standard T).q = .Z ∧
      BB.ones (M8Span.cfg Record.standard T) = RankSix.score 27 2 ∧
      (RankSix.score 27 2)^2 < 2*T := by
  obtain ⟨n,p,t,f,time,strip,terminal,run⟩ :=
    from_macro_bounds BB.ClockPhysical.rankOne BB.ClockTerminal.terminal
  obtain ⟨T,first,physical,_⟩ := RankClock.first_score_of_m3 run rfl rfl
  obtain ⟨T',first',state,score⟩ := RankClock.published_first
  cases RankClock.unique_first first first'
  have weaken (a b : Nat) : 64*a*b ≤ 144*a*b :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 64 ≤ 144))
  have budget := Nat.le_trans (Nat.add_le_add_left (weaken _ _) _) terminal
  exact ⟨T, first, state, score, ClockArithmetic.publishedReducedClock strip budget
    (Nat.le_trans time physical)⟩

/-- The same conclusion stated directly in terms of the observed population
    at the first halt. -/
theorem rank56_first_population :
    ∃ T, M8Span.FirstHalt Record.standard T ∧
      (M8Span.cfg Record.standard T).q = .Z ∧
      (BB.ones (M8Span.cfg Record.standard T))^2 < 2*T := by
  obtain ⟨T,h,z,w,b⟩ := rank56_first_clock
  exact ⟨T,h,z,w.symm ▸ b⟩

#print axioms rank56_first_clock
#print axioms rank56_first_population
end PublishedClock
