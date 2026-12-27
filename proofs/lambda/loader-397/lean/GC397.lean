-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Raw397
import Reverse397
/- Call closures indexed by continuation height. -/
set_option autoImplicit false
namespace BBZ.DOne.T397
open BBZ.Head Driver Rev
open BBZ.Code (Lab two')
noncomputable section

/-- A callback at true continuation height k. The driver adds wrappers
    from the inside out, so the outermost one uses the highest label. -/
def GC (o : Nat) : Nat → Cand
  | 0 => fun s d => ∃ A : Cand, (∀ e, Has e 0 (Num o) → Has e base A) ∧ A s d
  | k+1 => fun s d => ∃ A : Cand,
    (∀ e, Has e 0 (GC o k) → Has e 1 (Lab (birth o (lev o k))) →
      Has e (two' (E.lam (0 ⬝ grow) ⬝ extender ⬝ sweep)) A) ∧ A s d

end
end BBZ.DOne.T397
