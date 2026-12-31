-- maxilism | CC BY 4.0 for original contributions
/- Row periods of the ordinary finite Laver tables. The notation
   q(a,p) for the first order of period 2^p follows hzyhhzy. -/
import LaverCompare
import LaverFamily

namespace LaverStacks

/-- Row a, read modulo 2^n, vanishes exactly at the multiples of 2^p. -/
def RowPeriod (T : Family) (a p n : Nat) :=
  p ≤ n ∧ ∀ b, 1 ≤ b → b ≤ 2^n → ((T n).op (clip n a) b = 2^n ↔ 2^p ∣ b)

/-- q(a,p): first order at which row a has period 2^p. -/
def RowThreshold (a p q : Nat) := First (RowPeriod ordinary a p) q

variable (T : Family) {n a r s : Nat}

/-- Stable critical index J(a,r) below the top order is q(a,r+1)-1. -/
theorem row_first (h : InRow n a) (hr : r ≤ n) (lt : F T n a r < n) :
    First (RowPeriod T a (r+1)) (F T n a r + 1) := by
  have W := frame T
  have ab := W.above h hr
  have c := inClip (F T n a r + 1) a
  have e := W.cut (k := F T n a r + 1) lt h (by omega : r ≤ F T n a r + 1)
  rw [Nat.min_eq_right (Nat.le_succ _)] at e
  constructor
  · obtain ⟨p,_,H⟩ := p_exists T (last T _) c
    have ne : ¬ 2^p ∣ 2^r := by
      intro d
      have y := inPow (show r ≤ F T n a r + 1 by omega)
      have := (F_top T c (by omega)).mpr ((H _ y.1 y.2).mpr d)
      omega
    have st := W.strict c (by omega : r < r+1) (by omega) (by omega)
    have up := F_le T (F T n a r + 1) (clip (F T n a r + 1) a) (r+1)
    have y := inPow (show r+1 ≤ F T n a r + 1 by omega)
    have d := (H _ y.1 y.2).mp ((F_top T c (by omega)).mp (by omega))
    have p1 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp d
    have p2 : ¬ p ≤ r := fun le => ne (Nat.pow_dvd_pow _ le)
    have pe : p = r+1 := by omega
    subst pe
    exact ⟨by omega, H⟩
  · intro i hi hp
    have y := inPow (show r ≤ i by have := hp.1; omega)
    have ci := W.cut (k := i) (by omega) h (show r ≤ i by have := hp.1; omega)
    rw [Nat.min_eq_left (by omega)] at ci
    have d := (hp.2 _ y.1 y.2).mp ((F_top T (inClip i a) (by have := hp.1; omega)).mp ci)
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp d
    omega

theorem grow (h : InRow n a) (rs : r ≤ s) (hs : s ≤ n) (lt : F T n a s < n) :
    F T n a r + (s-r) ≤ F T n a s := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le rs
  induction d with
  | zero => simp
  | succ d ih =>
    have st := (frame T).mono h (by omega : r+d ≤ r+(d+1)) hs
    have x := ih (by omega) (by omega) (by omega)
    have := (frame T).strict h (by omega : r+d < r+(d+1)) hs (by omega)
    omega

theorem First.unique {p : Nat → Prop} {i j : Nat} (hi : First p i) (hj : First p j) : i = j :=
  Nat.le_antisymm (Nat.le_of_not_gt fun h => hi.2 _ h hj.1)
    (Nat.le_of_not_gt fun h => hj.2 _ h hi.1)

/-- A first row threshold fixes the critical index at every later order. -/
theorem row_lift {a r k n : Nat} (hk : First (RowPeriod T a (r+1)) k) (g : k ≤ n)
    (h : InRow n a) : F T n a r + 1 = k := by
  have rk := hk.1.1
  have y := inPow (show r ≤ k by omega)
  have ne : F T k (clip k a) r ≠ k := fun e => by
    have d := (hk.1.2 _ y.1 y.2).mp ((F_top T (inClip k a) (by omega)).mp e)
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp d
    omega
  have c := (frame T).cut g h (show r ≤ k by omega)
  have f := row_first T h (by omega : r ≤ n) (by omega)
  exact f.unique hk

end LaverStacks

#print axioms LaverStacks.row_first
#print axioms LaverStacks.grow
#print axioms LaverStacks.row_lift
#print axioms LaverStacks.First.unique
