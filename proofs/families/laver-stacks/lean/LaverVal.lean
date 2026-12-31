-- maxilism | CC BY 4.0 for original contributions
import LaverBasic

/- Capped 2-adic valuation and positive representatives for the finite
   Laver tables used in hzyhhzy's machine family. -/
namespace LaverStacks

theorem v_le (n a : Nat) : v n a ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [v]
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le ih

theorem le_v {k n a : Nat} (h : k ≤ n) : k ≤ v n a ↔ 2^k ∣ a := by
  induction n with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero h
    subst k
    exact iff_of_true (Nat.zero_le _) (Nat.one_dvd a)
  | succ n ih =>
    rw [v]
    split
    next hd => exact iff_of_true h (Nat.dvd_trans (Nat.pow_dvd_pow _ h) hd)
    next hd =>
      rcases Nat.eq_or_lt_of_le h with e | l
      · subst k
        exact iff_of_false (Nat.not_le_of_gt (Nat.lt_succ_of_le (v_le n a))) hd
      · exact ih (Nat.le_of_lt_succ l)

theorem v_top {n a : Nat} (ha : 1 ≤ a) (hA : a ≤ 2^n) : v n a = n ↔ a = 2^n := by
  constructor
  · intro e
    exact Nat.le_antisymm hA (Nat.le_of_dvd ha ((le_v (Nat.le_refl n)).mp (Nat.le_of_eq e.symm)))
  · intro e
    subst a
    exact Nat.le_antisymm (v_le _ _) ((le_v (Nat.le_refl n)).mpr (Nat.dvd_refl _))

theorem v_pow {n r : Nat} (h : r ≤ n) : v n (2^r) = r := by
  apply Nat.le_antisymm
  · exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      ((le_v (v_le n (2^r))).mp (Nat.le_refl _))
  · exact (le_v h).mpr (Nat.dvd_refl _)

def clip (n a : Nat) := if a % 2^n = 0 then 2^n else a % 2^n

theorem clip_pos (n a : Nat) : 1 ≤ clip n a := by
  unfold clip
  split
  · exact Nat.pow_pos (by decide)
  next h => exact Nat.pos_of_ne_zero h

theorem clip_le (n a : Nat) : clip n a ≤ 2^n := by
  unfold clip
  split
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide)))

theorem clip_id {n a : Nat} (ha : 1 ≤ a) (hA : a ≤ 2^n) : clip n a = a := by
  unfold clip
  rcases Nat.eq_or_lt_of_le hA with e | l
  · subst a
    rw [Nat.mod_self, ite_eq_left rfl]
  · rw [Nat.mod_eq_of_lt l, ite_eq_right (Nat.ne_of_gt ha)]

theorem clip_mod (n a : Nat) : clip n a % 2^n = a % 2^n := by
  unfold clip
  split
  next h => exact (Nat.mod_self _).trans h.symm
  · exact Nat.mod_mod _ _

theorem clip_mod_of_le {k n a : Nat} (h : k ≤ n) : clip n a % 2^k = a % 2^k := by
  rw [← Nat.mod_mod_of_dvd (clip n a) (Nat.pow_dvd_pow 2 h), clip_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]

theorem clip_clip {k n a : Nat} (h : k ≤ n) : clip k (clip n a) = clip k a := by
  exact congrArg (fun x => if x = 0 then 2^k else x) (clip_mod_of_le (a := a) h)

theorem v_clip {k n a : Nat} (h : k ≤ n) : v k (clip k a) = min k (v n a) := by
  have lift (i : Nat) (hi : i ≤ k) : i ≤ v k (clip k a) ↔ i ≤ v n a := by
    rw [le_v hi, le_v (Nat.le_trans hi h), Nat.dvd_iff_mod_eq_zero,
      Nat.dvd_iff_mod_eq_zero, clip_mod_of_le hi]
  apply Nat.le_antisymm
  · exact Nat.le_min.mpr ⟨v_le k _, (lift _ (v_le k _)).mp (Nat.le_refl _)⟩
  · exact (lift _ (Nat.min_le_left _ _)).mpr (Nat.min_le_right _ _)

end LaverStacks

#print axioms LaverStacks.v_le
#print axioms LaverStacks.le_v
#print axioms LaverStacks.v_top
#print axioms LaverStacks.v_pow
#print axioms LaverStacks.clip_pos
#print axioms LaverStacks.clip_le
#print axioms LaverStacks.clip_id
#print axioms LaverStacks.clip_mod
#print axioms LaverStacks.clip_mod_of_le
#print axioms LaverStacks.clip_clip
#print axioms LaverStacks.v_clip
