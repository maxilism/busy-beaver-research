-- maxilism | CC BY 4.0 for original contributions
import Rows

/- Numerical lemmas for residue labels. -/
set_option autoImplicit false
namespace BBZ.DOne.Labels
variable {o a b x y i q t j n : Nat}

/-- A power label in the residue class of the birth exponent a. -/
def Tag (o a x : Nat) : Prop := a < o ∧ ∃ m, x = o^(a+o*m)

theorem Tag.born (h : a < o) : Tag o a (o^a) := ⟨h,0,by simp⟩

theorem Tag.unique (ho : 2 ≤ o) (u : Tag o a x) (v : Tag o b x) : a = b := by
  obtain ⟨ha,m,rfl⟩ := u
  obtain ⟨hb,k,hk⟩ := v
  have e : a+o*m = b+o*k := by
    rcases Nat.lt_trichotomy (a+o*m) (b+o*k) with l|l|l
    · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right ho l) hk).elim
    · exact l
    · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right ho l) hk.symm).elim
  have t := congrArg (fun z => z % o) e
  simpa [Nat.add_mod, Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using t

theorem Tag.gap (ho : 2 ≤ o) (u : Tag o a x) : x = o^a ∨ 4*o^a ≤ x := by
  obtain ⟨_,m,rfl⟩ := u
  cases m with
  | zero => simp
  | succ m =>
    right
    rw [Nat.pow_add,Nat.mul_comm]
    have p : 2 ≤ o*(m+1) := by rw [Nat.mul_succ]; omega
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left ho 2)
      (Nat.pow_le_pow_right (by omega) p))

theorem hit (ho : 2 ≤ o) (u : Tag o a x) (v : Tag o b y) (l : j ≤ y) :
    y ≤ x ∧ j > i+x-y ↔ y = x ∧ j > i := by
  constructor
  · rintro ⟨le,gt⟩
    have e : y = x := by
      refine Nat.le_antisymm le (Nat.le_of_not_lt ?_)
      intro bad
      obtain ⟨_,m,rfl⟩ := u
      obtain ⟨_,k,rfl⟩ := v
      have s : b+o*k < a+o*m := by
        apply Nat.lt_of_not_ge
        exact fun r => Nat.not_le_of_lt bad (Nat.pow_le_pow_right (by omega) r)
      have p := Nat.pow_le_pow_right (show 0 < o by omega) (show b+o*k+1 ≤ a+o*m from s)
      rw [Nat.pow_succ] at p
      have z := Nat.mul_le_mul_left (o^(b+o*k)) ho
      omega
    exact ⟨e,by omega⟩
  · omega

theorem fresh (t : Tag o a x) (r : Tag o 0 n) : Tag o a (n*x) := by
  obtain ⟨l,m,rfl⟩ := t
  obtain ⟨_,k,rfl⟩ := r
  refine ⟨l,m+k,?_⟩
  rw [Nat.mul_comm,←Nat.pow_add, Nat.mul_add]
  congr 1; omega

theorem power (r : Tag o 0 n) (y : Nat) : Tag o 0 (n^y) := by
  obtain ⟨l,k,rfl⟩ := r
  exact ⟨l,k*y,by simp [Nat.pow_mul]⟩

theorem override (ho : 2 ≤ o) (tx : Tag o a x) (tt : Tag o b t) (mapped : Tag o b x) :
    Tag o a t := (tx.unique ho mapped).symm ▸ tt

#print axioms hit
#print axioms override
end BBZ.DOne.Labels
