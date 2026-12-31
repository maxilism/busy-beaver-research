-- maxilism | CC BY 4.0 for original contributions
import LaverRaw
import LaverLocal
namespace LaverStacks

theorem p_exists (T : Family) {n a : Nat} (L : Last (T n)) (h : InRow n a) :
    ∃ p, p ≤ n ∧ ∀ b, 1 ≤ b → b ≤ 2^n → ((T n).op a b = 2^n ↔ 2^p ∣ b) := by
  obtain ⟨P,_,H,HP⟩ := zdiv (T n) L a h.1 h.2
  obtain ⟨p,hp,rfl⟩ := dyadic_dvd H
  exact ⟨p,hp,HP⟩

theorem row_lt (T : Family) {n a r s : Nat} (L : Last (T n)) (h : InRow n a) (rs : r < s)
    (sn : s ≤ n) (hn : (T n).op a (2^s) ≠ 2^n) : (T n).op a (2^r) < (T n).op a (2^s) := by
  obtain ⟨p,_,HP⟩ := p_exists T L h
  have ps : s < p := Nat.lt_of_not_ge (fun hs => hn ((HP _ (inPow sn).1 (inPow sn).2).mpr (Nat.pow_dvd_pow 2 hs)))
  apply row_increase (T n) h.1 h.2 Nat.one_le_two_pow
    (Nat.pow_lt_pow_right (by decide) rs) (inPow sn).2
  intro b hb hB e
  have b0 := Nat.le_trans (Nat.one_le_two_pow (n := r)) hb
  have u := Nat.le_of_dvd b0 ((HP _ b0 (Nat.le_trans (Nat.le_of_lt hB) (inPow sn).2)).mp e)
  have y := Nat.pow_lt_pow_right (by decide : 1 < 2) ps
  omega

theorem half {k a : Nat} (h : InRow (k+1) a) (ne : a ≠ 2^(k+1)) (dvd : 2^k ∣ a) : a = 2^k := by
  obtain ⟨m,hm⟩ := dvd
  have m1 : m ≠ 0 := by intro H; rw [H,Nat.mul_zero] at hm; have := h.1; omega
  have m2 : m < 2 := by
    have hu := h.2
    rw [Nat.pow_succ] at hu ne
    exact (Nat.lt_of_mul_lt_mul_left (a := 2^k) (b := m) (c := 2) (by omega))
  rw [show m = 1 by omega,Nat.mul_one] at hm
  exact hm

end LaverStacks

#print axioms LaverStacks.p_exists
#print axioms LaverStacks.row_lt
#print axioms LaverStacks.half
