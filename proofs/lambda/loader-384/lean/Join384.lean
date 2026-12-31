-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import NoHit
set_option autoImplicit false
namespace BBZ.DOne.Cold384
open ColdAttack (ColdCounter label_two label_mark no_hit Mark)

theorem pow_ge {n m : Nat} (h : 2 ≤ n) (l : 1 ≤ m) : n ≤ n^m := by
  simpa using Nat.pow_le_pow_right (show 0 < n by omega) l
variable {o n y h m q B : Nat} {L : Nat → Nat} {T : Tab} {t : Row}

/-- The first two counters or a bounded number of rejection groups on the cold descent. -/
def Early (o n : Nat) : Prop :=
  n = o ∨ n = o^o ∨ ∃ k, ColdCounter o k n ∧ k+2 ≤ 2*o

theorem early_miss [Ladder] (ho : 3 ≤ o) (hh : 2 ≤ h)
    (r : Phys.RunG o h [] o y) (e : Early o y) : False := by
  have h2 : 2 ≤ o := by omega
  have p : o ≤ o^o := pow_ge h2 (by omega)
  have small : o^o < o^(o^3) := by
    have a : o^1 < o^3 := Nat.pow_lt_pow_right h2 (by decide)
    exact Nat.pow_lt_pow_right h2 (by simpa using a)
  have large : ∀ d, Mark o (1+o) d y → o^(o^3) < y := by
    rintro d ⟨c,rfl⟩
    exact Nat.pow_lt_pow_right h2 (Nat.pow_lt_pow_right h2 (by omega))
  rcases Nat.eq_or_lt_of_le hh with eq|gt
  · subst h
    have t := label_two h2 r
    rcases e with e|e|⟨k,c,_⟩
    · omega
    · omega
    · have := large _ (c.mark ho).1
      omega
  · obtain ⟨k,rfl⟩ : ∃ k, h = k + 3 := ⟨h-3, by omega⟩
    obtain ⟨_,_,_,_,mk,_⟩ := label_mark ho r
    have := large _ mk
    rcases e with e|e|⟨j,c,hj⟩
    · omega
    · omega
    · exact no_hit ho r c hj

#print axioms early_miss
end BBZ.DOne.Cold384
