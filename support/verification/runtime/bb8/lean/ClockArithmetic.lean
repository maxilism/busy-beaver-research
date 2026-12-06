import Std.Tactic

namespace ClockArithmetic

/-- Each last rank-one rewrite doubles the trailing occupancy and adds two. -/
inductive Strip (lower : Nat → Nat) : Nat → Nat → Prop where
  | start : Strip lower 0 0
  | step {x t d} : Strip lower x t → lower x ≤ d → Strip lower (2*x+2) (t+d)

/-- The quadratic potential loses at most 256 moves per trailing token when
only the quadratic part of each peel has been charged. -/
theorem weakStep (x : Nat) :
    32*(2*x+2)^2+256*x ≤ 32*x^2+96*x^2+256*(2*x+2) := by grind

theorem fullStep (x : Nat) :
    32*(2*x+2)^2 = 32*x^2 + (96*x^2+256*x+128) := by grind

theorem stripPeels {z t : Nat} (h : Strip (fun x => 96*x^2) z t) :
    32*z^2 ≤ t+256*z := by
  induction h with
  | start => decide
  | @step x t d _ hd ih => have hs := weakStep x; omega

theorem stripFull {z t : Nat} (h : Strip (fun x => 96*x^2+256*x+128) z t) :
    32*z^2 ≤ t := by
  induction h with
  | start => decide
  | @step x t d _ hd ih => rw [fullStep]; omega

/-- A final rectangle far smaller than all the repeated preparation shifts
suffices even when each strip rewrite contributes its peel alone. -/
theorem reducedClock {r z t f T : Nat} (hr : 40 ≤ r) (hz : r ≤ z)
    (strip : 32*z^2 ≤ t+256*z)
    (finish : 96*z^2+64*(r-1)*z ≤ f) (time : t+f ≤ T) :
    (16*z+2*r+24)^2 < 2*T := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hr
  subst z
  subst r
  rw [show 40+e-1 = 39+e by omega] at finish
  have ident : (16*(40+e+d)+2*(40+e)+24)^2 +
      (35264+1152*d+3296*e+64*d*e+60*e^2) + 512*(40+e+d) =
      2*(32*(40+e+d)^2 + 96*(40+e+d)^2 + 64*(39+e)*(40+e+d)) := by grind
  omega

/-- With the base strip potential paid in full, this is the exact remaining
polynomial sufficient to finish. -/
theorem fullClock {r z t f T : Nat} (strip : 32*z^2 ≤ t)
    (finish : 96*z^2+(32*r+384)*z+2*r^2+48*r+289 ≤ f) (time : t+f ≤ T) :
    (16*z+2*r+24)^2 < 2*T := by
  have idn : (16*z+2*r+24)^2+2 =
      2*(32*z^2+(96*z^2+(32*r+384)*z+2*r^2+48*r+289)) := by grind
  omega

end ClockArithmetic
