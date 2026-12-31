-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import AxTransport
set_option autoImplicit false
namespace BBZ.DOne.Ghost384.Saved
open Driver (pow_ge)
section Arith
variable {o n m a b c x z : Nat}

/-- Possible counters. -/
def Tm (o n : Nat) : Prop := ∃ s, n = o^(o^s)

theorem Tm.two (ho : 2 ≤ o) (p : Tm o n) : 2 ≤ n := by
  obtain ⟨s,rfl⟩ := p
  exact Nat.le_trans ho (pow_ge ho (Nat.pow_pos (by omega)))

theorem Tm.gap (ho : 2 ≤ o) (p : Tm o a) (q : Tm o m) (l : a < m) : a^o ≤ m := by
  obtain ⟨s,rfl⟩ := p
  obtain ⟨r,rfl⟩ := q
  have sr : s < r := by
    refine Nat.lt_of_not_le fun h => ?_
    exact Nat.not_le_of_lt l
      (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) h))
  rw [← Nat.pow_mul,← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) sr)

theorem quad (ho : 4 ≤ o) (p : 0 < c) : c*c*c*c ≤ c^o := by
  have h := Nat.pow_le_pow_right p ho
  rw [show (4:Nat) = 2+1+1 from rfl,Nat.pow_succ,Nat.pow_succ,Nat.pow_two] at h
  exact h

theorem mono4 (p : 0 < c) : c ≤ c*c ∧ c*c ≤ c*c*c ∧ c*c*c ≤ c*c*c*c :=
  ⟨Nat.le_mul_of_pos_right _ p,Nat.le_mul_of_pos_right _ p,Nat.le_mul_of_pos_right _ p⟩

/-- Saved names, and current names unless the first row was just returned. -/
structure Tight (n a z : Nat) : Prop where
  low : a ≤ z
  lt : a < n → z < n
  ge : n ≤ a → z < n*a
/-- One more factor n. -/
structure Wide (n a x : Nat) : Prop where
  low : a ≤ x
  lt : a < n → x < n*n
  ge : n ≤ a → x < n*n*a

theorem Tight.pure (hn : 2 ≤ n) (_ : 0 < a) : Tight n a a := by
  refine ⟨Nat.le_refl _,id,fun _ => ?_⟩
  have := Nat.mul_le_mul_right a hn
  omega

theorem Tight.wide (hn : 2 ≤ n) (f : Tight n a x) : Wide n a x := by
  have q := mono4 (c:=n) (by omega)
  refine ⟨f.low,fun h => ?_,fun h => ?_⟩
  · have := f.lt h; omega
  · exact Nat.lt_of_lt_of_le (f.ge h) (Nat.mul_le_mul_right a q.1)

theorem square (ho : 4 ≤ o) (pa : Tm o a) (pm : Tm o m) (l : a < m) : a*a ≤ m := by
  have h := pa.two (by omega)
  have g := pa.gap (by omega) pm l
  have q := quad ho (c:=a) (by omega)
  have r := mono4 (c:=a) (by omega)
  omega

/-- Saved names survive every later counter. No hit hypothesis. -/
theorem Tight.mono (ho : 4 ≤ o) (pa : Tm o a) (pm : Tm o m) (l : n ≤ m) (f : Tight n a z) :
    Tight m a z := by
  refine ⟨f.low,fun h => ?_,fun h => ?_⟩
  · by_cases r : a < n
    · have := f.lt r; omega
    · have := f.ge (by omega)
      have := square ho pa pm h
      have := Nat.mul_le_mul_right a (show n ≤ a by omega)
      omega
  · have := f.ge (by omega)
    have := Nat.mul_le_mul_right a l
    omega

theorem cubeLe (ho : 4 ≤ o) (pn : Tm o n) (pa : Tm o a) (r : n < a) : n*n*n ≤ a := by
  have h := pn.two (by omega)
  have := pn.gap (by omega) pa r
  have := quad ho (c:=n) (by omega)
  have := mono4 (c:=n) (by omega)
  omega

theorem Wide.push (ho : 4 ≤ o) (pn : Tm o n) (pa : Tm o a) (pm : Tm o m)
    (l : n*n*n*n ≤ m) (f : Wide n a x) : Tight m a (n*x) := by
  have hn := pn.two (by omega)
  have q := mono4 (c:=n) (by omega)
  refine ⟨Nat.le_trans f.low (Nat.le_mul_of_pos_left _ (by omega)),fun h => ?_,fun h => ?_⟩
  · rcases Nat.lt_trichotomy a n with r|r|r
    · have := Nat.mul_lt_mul_of_pos_left (f.lt r) (show 0 < n by omega)
      rw [← Nat.mul_assoc] at this
      omega
    · have := Nat.mul_lt_mul_of_pos_left (f.ge (by omega)) (show 0 < n by omega)
      rw [r,← Nat.mul_assoc,← Nat.mul_assoc] at this
      omega
    · have := Nat.mul_lt_mul_of_pos_left (f.ge (by omega)) (show 0 < n by omega)
      rw [← Nat.mul_assoc,← Nat.mul_assoc] at this
      have := square ho pa pm h
      have := Nat.mul_le_mul_right a (cubeLe ho pn pa r)
      omega
  · have := Nat.mul_lt_mul_of_pos_left (f.ge (by omega)) (show 0 < n by omega)
    rw [← Nat.mul_assoc,← Nat.mul_assoc] at this
    have := Nat.mul_le_mul_right a (show n*n*n ≤ m by omega)
    omega

theorem Wide.freeze (ho : 4 ≤ o) (pn : Tm o n) (pa : Tm o a) (pm : Tm o m)
    (l : n*n*n*n ≤ m) (f : Wide n a x) : Tight m a x := by
  have hn := pn.two (by omega)
  have p := f.push ho pn pa pm l
  have up : x ≤ n*x := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨f.low,fun h => Nat.lt_of_le_of_lt up (p.lt h),fun h => Nat.lt_of_le_of_lt up (p.ge h)⟩

theorem Tight.push (hn : 2 ≤ n) (f : Tight n a x) : Wide n a (n*x) := by
  refine ⟨Nat.le_trans f.low (Nat.le_mul_of_pos_left _ (by omega)),fun h => ?_,fun h => ?_⟩
  · exact Nat.mul_lt_mul_of_pos_left (f.lt h) (by omega)
  · have := Nat.mul_lt_mul_of_pos_left (f.ge h) (show 0 < n by omega)
    rwa [← Nat.mul_assoc] at this

theorem Wide.current (ho : 4 ≤ o) (pn : Tm o n) (pa : Tm o a) (f : Wide n a x) :
    n*x < (max n a)^o := by
  have hn := pn.two (by omega)
  have q := mono4 (c:=n) (by omega)
  have cn := quad ho (c:=n) (by omega)
  rcases Nat.lt_trichotomy a n with r|r|r
  · rw [show max n a = n by omega]
    have := Nat.mul_lt_mul_of_pos_left (f.lt r) (show 0 < n by omega)
    rw [← Nat.mul_assoc] at this
    omega
  · rw [show max n a = n by omega]
    have := Nat.mul_lt_mul_of_pos_left (f.ge (by omega)) (show 0 < n by omega)
    rw [r,← Nat.mul_assoc,← Nat.mul_assoc] at this
    omega
  · rw [show max n a = a by omega]
    have := Nat.mul_lt_mul_of_pos_left (f.ge (by omega)) (show 0 < n by omega)
    rw [← Nat.mul_assoc,← Nat.mul_assoc] at this
    have := Nat.mul_le_mul_right a (cubeLe ho pn pa r)
    have := quad ho (c:=a) (by omega)
    have := mono4 (c:=a) (by omega)
    omega

/-- A fresh product differs from every saved name whose label is not exactly the counter. -/
theorem fresh (ho : 4 ≤ o) (pn : Tm o n) (pa : Tm o a) (pb : Tm o b) (f : Wide n a x)
    (g : Tight n b z) (hit : b = n → z ≠ n*x) : z ≠ n*x := by
  have hn := pn.two (by omega)
  have ha := pa.two (by omega)
  have lo := f.low
  have up : n ≤ n*x := Nat.le_mul_of_pos_right _ (by omega)
  rcases Nat.lt_trichotomy b n with r|r|r
  · have := g.lt r; omega
  · exact hit r
  · have hz := g.ge (by omega)
    have bz := g.low
    by_cases l : b ≤ a
    · have := Nat.mul_le_mul_left n (Nat.le_trans l lo)
      omega
    · have cu := f.current ho pn pa
      have pt : Tm o (max n a) := by
        rcases Nat.le_total n a with q|q
        · rw [Nat.max_eq_right q]; exact pa
        · rw [Nat.max_eq_left q]; exact pn
      have := pt.gap (by omega) pb (show max n a < b by omega)
      omega
end Arith
#print axioms Tight.mono
#print axioms fresh
end BBZ.DOne.Ghost384.Saved
