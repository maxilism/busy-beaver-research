-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import BoundedRow
set_option autoImplicit false
namespace BBZ.DOne.Port384.BoundedRow
open Phys
open Ghost384.Saved (Wide quad mono4)
open Udigit (tm tm_zero tm_two tm_lt)
variable {o a b c u v r s : Nat}
theorem jump (ho : 2 ≤ o) (pb : Time o b) (pc : Time o c) (lt : b < c) :
    ∃ d, c = (b^o)^d := by
  obtain ⟨i,rfl⟩ := pb
  obtain ⟨j,rfl⟩ := pc
  have ij : i < j := by
    apply Nat.lt_of_not_le
    intro h
    have le : tm o j ≤ tm o i := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) h)
    omega
  refine ⟨o^(j-(i+1)),?_⟩
  unfold tm
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.mul_assoc,←Nat.pow_succ,←Nat.pow_add,show i+1+(j-(i+1)) = j by omega]

theorem digit_lt (ha : 0 < a) (hr : r < a) (hs : 0 < s) (h : u < v) :
    a^u*r < a^v*s := by
  have l := Nat.mul_lt_mul_of_pos_left hr (Nat.pow_pos ha (n:=u))
  rw [← Nat.pow_succ] at l
  exact Nat.lt_of_lt_of_le l (Nat.le_trans (Nat.pow_le_pow_right ha h) (Nat.le_mul_of_pos_right _ hs))

end BBZ.DOne.Port384.BoundedRow
