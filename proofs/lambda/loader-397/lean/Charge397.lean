-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Progress397
/- A lower bound on the counter after a reverse sweep. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
open Driver
variable {O n N m M H Y : Nat} {u : Row} {U V : Tab}

/-- The doubling margin survives a power, even if only the base has a margin. -/
theorem powers (hm : 2 ≤ m) (hn : 2 ≤ n) (b : 2*m+2 ≤ M) (e : n ≤ N) :
    2*m^n+2 ≤ M^N := by
  have p : m ≤ m^n := pow_ge hm (by omega)
  have q : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have z := Nat.mul_le_mul_right (m^n) q
  calc
    2*m^n+2 ≤ 2^n*m^n := by omega
    _ = (2*m)^n := (Nat.mul_pow ..).symm
    _ ≤ M^n := Nat.pow_le_pow_left (by omega) n
    _ ≤ M^N := Nat.pow_le_pow_right (by omega) e

/-- Any unmatched job, or the match of an old rejection, pays a power.
    No lower bound on the physical height of that job is needed. -/
theorem charge (s : SweepG O H U N (u::V) M Y) (hn : 2 ≤ n) (l : n ≤ N) (m : n ≤ M) :
    ∃ X, M^n ≤ X ∧ SweepG O H U N V X Y := by
  cases s with
  | reject _ r => exact ⟨_,Nat.pow_le_pow_right (by omega) l,r⟩
  | invoke _ _ p _ r => exact ⟨_,Nat.le_trans (Nat.pow_le_pow_right (by omega) m) p,r⟩

#print axioms powers
#print axioms charge
end BBZ.DOne.Rev
