-- maxilism | CC BY 4.0 for original contributions
/- Elementary positive representative table lemmas. -/
import LaverBasic
namespace LaverStacks

/-- All positive representatives at order n. -/
def InRow (n a : Nat) := 1 ≤ a ∧ a ≤ 2^n

theorem inPow {n r : Nat} (h : r ≤ n) : InRow n (2^r) :=
  ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by decide : 0 < 2) h⟩

theorem inOne (n : Nat) : InRow n 1 := ⟨by decide, Nat.one_le_two_pow⟩

theorem inOp (T : Family) {n a b : Nat} (h : InRow n a) (g : InRow n b) : InRow n ((T n).op a b) := by
  rcases Nat.eq_or_lt_of_le h.2 with e|lt
  · rw [e, (T n).top b g.1 g.2]; exact g
  · obtain ⟨x,y⟩ := (T n).bounds a b h.1 lt g.1 g.2
    exact ⟨Nat.le_trans h.1 (Nat.le_of_lt x), y⟩

theorem dyadic_dvd {P n : Nat} (h : P ∣ 2^n) : ∃ p, p ≤ n ∧ P = 2^p := by
  induction n generalizing P with
  | zero =>
    rw [Nat.pow_zero] at h
    exact ⟨0, Nat.le_refl 0, Nat.eq_one_of_dvd_one h⟩
  | succ n ih =>
    rw [Nat.pow_succ, Nat.dvd_mul] at h
    obtain ⟨x,y,hx,hy,rfl⟩ := h
    obtain ⟨p,hp,rfl⟩ := ih hx
    have Y := Nat.le_of_dvd (by decide) hy
    have Y' : 0 < y := Nat.pos_of_dvd_of_pos hy (by decide)
    have Cases : y = 1 ∨ y = 2 := by omega
    rcases Cases with rfl|rfl
    · exact ⟨p, by omega, Nat.mul_one _⟩
    · exact ⟨p+1, by omega, (Nat.pow_succ 2 p).symm⟩

theorem row_increase {N a i j : Nat} (t : Table N) (ha : 1 ≤ a) (hA : a ≤ N)
    (hi : 1 ≤ i) (hij : i < j) (hJ : j ≤ N)
    (pos : ∀ b, i ≤ b → b < j → t.op a b ≠ N) : t.op a i < t.op a j := by
  rcases Nat.eq_or_lt_of_le hA with rfl | hlt
  · rw [t.top i hi (by omega), t.top j (by omega) hJ]; exact hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero =>
    have ⟨x,y⟩ := t.bounds a i ha hlt hi (by omega)
    have z := pos i (by omega) (by omega)
    rw [Nat.add_zero, t.next a i ha hlt hi (by omega)]
    exact (t.bounds (t.op a i) (a+1) (by omega) (by omega) (by omega) (by omega)).1
  | succ d ih =>
    have e := ih (by omega) (by omega) (fun b hb hB => pos b hb (by omega))
    have ⟨x,y⟩ := t.bounds a (i+1+d) ha hlt (by omega) (by omega)
    have z := pos (i+1+d) (by omega) (by omega)
    rw [Nat.add_succ, t.next a (i+1+d) ha hlt (by omega) (by omega)]
    exact Nat.lt_trans e (t.bounds (t.op a (i+1+d)) (a+1) (by omega) (by omega)
      (by omega) (by omega)).1

end LaverStacks

#print axioms LaverStacks.inPow
#print axioms LaverStacks.inOne
#print axioms LaverStacks.inOp
#print axioms LaverStacks.dyadic_dvd
#print axioms LaverStacks.row_increase
