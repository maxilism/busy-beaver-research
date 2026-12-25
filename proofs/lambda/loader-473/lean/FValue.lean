-- maxilism | CC BY 4.0
import FRule

/-! The arithmetic `lean3` of the 511-bit term, the value of FRule's rule `Done` with this arithmetic, and its
    value at 2. The rule of the 473-bit term (FRuleN) copies tables with `lean3`: a fresh label is n*x for the
    multiplier n. -/
set_option autoImplicit false
namespace BBZ.Free
noncomputable section

/-- Returns start at m^m, a return gets m^m, a fresh label is m*x. -/
def lean3 : Arith where
  ent m := m^m
  bud m := m^m
  fresh x m := m*x

theorem lean3_ok : Ok lean3 where
  ent_ge {m} h := Nat.pow_le_pow_left h m
  bud_gt h := self_gt h
  fresh_mono lo _ h := Nat.mul_lt_mul_of_pos_left h (by omega)
  fresh_ge {m x} _ h := Nat.le_mul_of_pos_right m (by omega)
  fresh_lt {m x} lo _ h := by
    have a : m*x < m*m := Nat.mul_lt_mul_of_pos_left h (by omega)
    have c : m^2 ≤ m^m := Nat.pow_le_pow_right (by omega) lo
    rw [Nat.pow_two] at c
    exact Nat.lt_of_lt_of_le a c
  gap {m x b} hb h hx := by
    have a : (b+1)*b ≤ m*x := Nat.mul_le_mul h hx
    have c : (2+1)*b ≤ (b+1)*b := Nat.mul_le_mul_right b (by omega)
    change b+b < m*x
    omega

/-- One outer iteration: height x and counter x, empty table. -/
def D (x : Nat) : Nat :=
  if h : 2 ≤ x then (starts lean3_ok h x).choose else 0
theorem D_runs {x} (h : 2 ≤ x) : Done lean3 (.main [] x x) (D x) := by
  rw [D,dite_eq_left h]; exact (starts lean3_ok h x).choose_spec.1
theorem D_from {x} (h : 2 ≤ x) : F ⟨x,[]⟩ x ≤ D x := by
  rw [D,dite_eq_left h]; exact (starts lean3_ok h x).choose_spec.2.1
theorem D_ge {x} (h : 2 ≤ x) : B x ≤ D x :=
  Nat.le_trans (F_mono (root_good x) h) (D_from h)
theorem D_up {x} (h : 2 ≤ x) : x ≤ D x := Nat.le_trans (F_ge (root_good x) x) (D_from h)

/-- The value at 2, computed: 2 ↦ 256. -/
theorem D_two : D 2 = 256 := by
  refine (D_runs (Nat.le_refl 2)).deterministic (o:=lean3) ?_
  refine .main (r:=4) .outerNil (.main (r:=256) (.outerCons .innerNil .outerNil) ?_)
  exact .stop

theorem iter_two (j) : 2 ≤ iter D 2 j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact Nat.le_trans ih (D_up ih)
/-- Every step of the chain from 2 passes the loop-free B at the previous value. -/
theorem iter_step (j) : B (iter D 2 j) ≤ iter D 2 (j+1) := D_ge (iter_two j)
end
end BBZ.Free
