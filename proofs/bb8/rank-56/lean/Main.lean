-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Conclusion
import Rank56Bracket

namespace Rank56Main
open Eight
abbrev W := ScoreBound.fw

private theorem bounds_at_halt {f : Nat → Cfg} {g : Cfg → Nat} {zq : Cfg → Prop}
    {s old lo hi : Nat}
    (h : ∃ t z, f t = z ∧ zq z ∧ g z = s ∧ old < g z) (b : lo < s ∧ s < hi) :
    ∃ t z, f t = z ∧ zq z ∧ g z = s ∧ lo < g z ∧ g z < hi := by
  obtain ⟨t,z,h1,h2,h3,_⟩ := h
  refine ⟨t,z,h1,h2,h3,?_⟩
  rw [h3]
  exact b

/-- The physical halting tape has the exact count in Record.exact_score and
    lies strictly between these adjacent arguments of the published hierarchy. -/
theorem halts :
    ∃ t z, run Record.standard t blank = z ∧ z.q = Q.Z ∧ BB.ones z = RankSix.score 27 2 ∧
      W (W (W 56)) < BB.ones z ∧ BB.ones z < W (W (W 57)) :=
  @bounds_at_halt (fun t => run Record.standard t blank) BB.ones (fun z => z.q = Q.Z)
    (RankSix.score 27 2) (W (W (W 13))) (W (W (W 56))) (W (W (W 57)))
    BB.rank56_halts Rank56Bracket.rank56_bracket

#print axioms Record.printed_standard
#print axioms Record.exact_score
#print axioms BB.rank56_halts
#print axioms halts
end Rank56Main
