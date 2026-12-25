-- maxilism | CC BY 4.0
import FMonoN

/-! The value DN x of the rule of the 473-bit term at height x with counter x on the empty table, its value at 2, and
    the chain from 2. The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace BBZ.Free
noncomputable section

/-- One outer iteration: height x and counter x, empty table. -/
def DN (x : Nat) : Nat :=
  if h : 2 ≤ x then (startsN h x).choose else 0
theorem DN_runs {x} (h : 2 ≤ x) : DoneN (.main [] x x) (DN x) := by
  rw [DN,dite_eq_left h]; exact (startsN h x).choose_spec.1
theorem DN_from {x} (h : 2 ≤ x) : F ⟨x,[]⟩ x ≤ DN x := by
  rw [DN,dite_eq_left h]; exact (startsN h x).choose_spec.2.1
theorem DN_ge {x} (h : 2 ≤ x) : B x ≤ DN x :=
  Nat.le_trans (F_mono (root_good x) h) (DN_from h)
theorem DN_up {x} (h : 2 ≤ x) : x ≤ DN x := Nat.le_trans (F_ge (root_good x) x) (DN_from h)

/-- The first outer iteration, computed: 2 ↦ 256. At height 2 the returns start at 2^2 = 4 on
    the empty table. At height 1 the only row has an empty saved table, so the returns start at
    4^4 = 256 and make no call. Height 0 stops. -/
theorem DN_two : DN 2 = 256 := by
  refine (DN_runs (Nat.le_refl 2)).deterministic ?_
  refine .main (r:=4) .outerNil (.main (r:=256) (.outerCons .innerNil .outerNil) ?_)
  exact .stop

theorem iterN_two (j) : 2 ≤ iter DN 2 j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact Nat.le_trans ih (DN_up ih)
/-- Every outer iteration passes the loop-free B at the previous value. -/
theorem iterN_step (j) : B (iter DN 2 j) ≤ iter DN 2 (j+1) := DN_ge (iterN_two j)
end
end BBZ.Free
