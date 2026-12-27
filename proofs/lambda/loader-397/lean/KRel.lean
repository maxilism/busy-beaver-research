-- maxilism | CC BY 4.0
import KNat
import FFull

/-! Width and relativization in hzyhhzy’s calculus. -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
/-- Formula and context fit below the width K. -/
def Fit (K : Nat) {g : Ctx} (a : Form g) : Prop := rank a < K ∧ high g < K
instance (K : Nat) {g : Ctx} (a : Form g) : Decidable (Fit K a) := by unfold Fit; infer_instance

theorem Fit.up {K K' : Nat} {g : Ctx} {a : Form g} (h : Fit K a) (l : K ≤ K') : Fit K' a :=
  ⟨Nat.lt_of_lt_of_le h.1 l,Nat.lt_of_lt_of_le h.2 l⟩
end FiniteTypes

namespace BBZ.Free
open FiniteTypes FiniteTypes.Lev
variable {g : Ctx}

theorem rank_rel (A : Form g) : rank (rel A) ≤ rank A + 3 := by
  induction A with
  | ar => exact Nat.zero_le _
  | mem => exact Nat.zero_le _
  | neg _ ih => simp only [rel,rank]; omega
  | conj _ _ ia ib => simp only [rel,rank]; omega
  | ex k _ ih =>
    cases k with
    | n => simp only [rel,rank,rank_isN]; omega
    | pwr k => simp only [rel,rank]; omega

theorem dbl_pow (m : Nat) (h : 3 ≤ m) : 2*m ≤ 2^m := by
  induction h with
  | refl => decide
  | @step m l ih => rw [Nat.pow_succ]; have : 3 ≤ m := l; omega
theorem tw_step (m t : Nat) (h : 3 ≤ m) (l : m ≤ t) : 2*m ≤ 2^t :=
  Nat.le_trans (dbl_pow m h) (Nat.pow_le_pow_right (by decide) l)
theorem tw_big (t : Nat) : 1000*(t+1) ≤ tw (5+t) := by
  induction t with
  | zero => exact Nat.le_of_ble_eq_true rfl
  | succ t ih =>
    have h := tw_step (1000*(t+1)) (tw (5+t)) (by omega) ih
    refine Nat.le_trans ?_ (show 2*(1000*(t+1)) ≤ tw (5+(t+1)) from h)
    clear h ih
    omega
end BBZ.Free
