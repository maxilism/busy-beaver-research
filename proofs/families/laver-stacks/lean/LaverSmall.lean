-- maxilism | CC BY 4.0 for original contributions
import LaverBasic

/- Finite entries for the ordered-stack arguments. Each row certificate
   includes at most its first period. Machine family: hzyhhzy. -/
namespace LaverStacks
namespace SmallCert
variable {N : Nat} (t : Table N)

private theorem shift {a p : Nat} (ha : 1 ≤ a) (ha' : a < N)
    (hp : 1 ≤ p) (h : t.op a p = N) (i : Nat) (hi : p+i+1 ≤ N) :
    t.op a (p+i+1) = t.op a (i+1) := by
  induction i with
  | zero =>
    rw [Nat.add_zero, t.next a p ha ha' hp (by omega), h,
      t.top (a+1) (by omega) ha', t.first a ha ha']
  | succ i ih =>
    rw [← Nat.add_assoc p i 1, t.next a (p+i+1) ha ha' (by omega) hi, ih (by omega),
      t.next a (i+1) ha ha' (by omega) (by omega)]

private theorem rep {a p : Nat} (ha : 1 ≤ a) (ha' : a < N)
    (hp : 1 ≤ p) (h : t.op a p = N) (i : Nat) (hi : i+1 ≤ N) :
    t.op a (i+1) = t.op a (i%p+1) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hlow : i < p
    · rw [Nat.mod_eq_of_lt hlow]
    rw [show i = p+(i-p) from by omega, Nat.add_mod_left]
    exact (shift t ha ha' hp h (i-p) (by omega)).trans (ih (i-p) (by omega) (by omega))

private theorem I (a : Nat) (ok : decide (1 ≤ a ∧ a < N) = true) :
    t.op a 1 = a+1 := by
  obtain ⟨ha,ha'⟩ := of_decide_eq_true ok
  exact t.first _ ha ha'

private theorem S (a b c d : Nat) (ok : decide (1 ≤ a ∧ a < N ∧ 2 ≤ b ∧ b ≤ N) = true)
    (x : t.op a (b-1) = c) (y : t.op c (a+1) = d) : t.op a b = d := by
  obtain ⟨ha,ha',hb,hb'⟩ := of_decide_eq_true ok
  rw [← Nat.sub_add_cancel (show 1 ≤ b from by omega),
      t.next a (b-1) ha ha' (by omega) (by omega), x, y]

private theorem R (a b p d : Nat) (ok : decide (1 ≤ a ∧ a < N ∧ 1 ≤ b ∧ b ≤ N ∧ 1 ≤ p) = true)
    (h : t.op a p = N) (x : t.op a ((b-1)%p+1) = d) : t.op a b = d := by
  obtain ⟨ha,ha',hb,hb',hp⟩ := of_decide_eq_true ok
  rw [← Nat.sub_add_cancel hb, rep t ha ha' hp h (b-1) (by omega)]
  exact x

end SmallCert
open SmallCert

private theorem small5 (t : Table 32) :
    t.op 1 4 = 16 ∧
    t.op 2 4 = 16 ∧
    t.op 3 4 = 16 ∧
    t.op 4 4 = 8 ∧
    t.op 4 8 = 16 ∧
    t.op 5 4 = 32 :=
  let e1_1 := I t 1 rfl
  let e2_1 := I t 2 rfl
  let e3_1 := I t 3 rfl
  let e4_1 := I t 4 rfl
  let e5_1 := I t 5 rfl
  let e6_1 := I t 6 rfl
  let e7_1 := I t 7 rfl
  let e8_1 := I t 8 rfl
  let e9_1 := I t 9 rfl
  let e10_1 := I t 10 rfl
  let e11_1 := I t 11 rfl
  let e12_1 := I t 12 rfl
  let e13_1 := I t 13 rfl
  let e14_1 := I t 14 rfl
  let e15_1 := I t 15 rfl
  let e16_1 := I t 16 rfl
  let e17_1 := I t 17 rfl
  let e18_1 := I t 18 rfl
  let e19_1 := I t 19 rfl
  let e20_1 := I t 20 rfl
  let e21_1 := I t 21 rfl
  let e22_1 := I t 22 rfl
  let e23_1 := I t 23 rfl
  let e24_1 := I t 24 rfl
  let e25_1 := I t 25 rfl
  let e26_1 := I t 26 rfl
  let e27_1 := I t 27 rfl
  let e28_1 := I t 28 rfl
  let e29_1 := I t 29 rfl
  let e30_1 := I t 30 rfl
  let e31_1 := I t 31 rfl
  let e30_2 := S t 30 2 31 32 rfl e30_1 (R t 31 31 1 32 rfl e31_1 e31_1)
  let e29_2 := S t 29 2 30 32 rfl e29_1 (R t 30 30 2 32 rfl e30_2 e30_2)
  let e28_2 := S t 28 2 29 30 rfl e28_1 (R t 29 29 2 30 rfl e29_2 e29_1)
  let e28_3 := S t 28 3 30 31 rfl e28_2 (R t 30 29 2 31 rfl e30_2 e30_1)
  let e28_4 := S t 28 4 31 32 rfl e28_3 (R t 31 29 1 32 rfl e31_1 e31_1)
  let e27_2 := S t 27 2 28 32 rfl e27_1 (R t 28 28 4 32 rfl e28_4 e28_4)
  let e26_2 := S t 26 2 27 28 rfl e26_1 (R t 27 27 2 28 rfl e27_2 e27_1)
  let e26_3 := S t 26 3 28 31 rfl e26_2 (R t 28 27 4 31 rfl e28_4 e28_3)
  let e26_4 := S t 26 4 31 32 rfl e26_3 (R t 31 27 1 32 rfl e31_1 e31_1)
  let e25_2 := S t 25 2 26 28 rfl e25_1 (R t 26 26 4 28 rfl e26_4 e26_2)
  let e25_3 := S t 25 3 28 30 rfl e25_2 (R t 28 26 4 30 rfl e28_4 e28_2)
  let e25_4 := S t 25 4 30 32 rfl e25_3 (R t 30 26 2 32 rfl e30_2 e30_2)
  let e24_2 := S t 24 2 25 26 rfl e24_1 (R t 25 25 4 26 rfl e25_4 e25_1)
  let e24_3 := S t 24 3 26 27 rfl e24_2 (R t 26 25 4 27 rfl e26_4 e26_1)
  let e24_4 := S t 24 4 27 28 rfl e24_3 (R t 27 25 2 28 rfl e27_2 e27_1)
  let e24_5 := S t 24 5 28 29 rfl e24_4 (R t 28 25 4 29 rfl e28_4 e28_1)
  let e24_6 := S t 24 6 29 30 rfl e24_5 (R t 29 25 2 30 rfl e29_2 e29_1)
  let e24_7 := S t 24 7 30 31 rfl e24_6 (R t 30 25 2 31 rfl e30_2 e30_1)
  let e24_8 := S t 24 8 31 32 rfl e24_7 (R t 31 25 1 32 rfl e31_1 e31_1)
  let e23_2 := S t 23 2 24 32 rfl e23_1 (R t 24 24 8 32 rfl e24_8 e24_8)
  let e22_2 := S t 22 2 23 24 rfl e22_1 (R t 23 23 2 24 rfl e23_2 e23_1)
  let e22_3 := S t 22 3 24 31 rfl e22_2 (R t 24 23 8 31 rfl e24_8 e24_7)
  let e22_4 := S t 22 4 31 32 rfl e22_3 (R t 31 23 1 32 rfl e31_1 e31_1)
  let e21_2 := S t 21 2 22 24 rfl e21_1 (R t 22 22 4 24 rfl e22_4 e22_2)
  let e21_3 := S t 21 3 24 30 rfl e21_2 (R t 24 22 8 30 rfl e24_8 e24_6)
  let e21_4 := S t 21 4 30 32 rfl e21_3 (R t 30 22 2 32 rfl e30_2 e30_2)
  let e20_2 := S t 20 2 21 22 rfl e20_1 (R t 21 21 4 22 rfl e21_4 e21_1)
  let e20_3 := S t 20 3 22 23 rfl e20_2 (R t 22 21 4 23 rfl e22_4 e22_1)
  let e20_4 := S t 20 4 23 24 rfl e20_3 (R t 23 21 2 24 rfl e23_2 e23_1)
  let e20_5 := S t 20 5 24 29 rfl e20_4 (R t 24 21 8 29 rfl e24_8 e24_5)
  let e20_6 := S t 20 6 29 30 rfl e20_5 (R t 29 21 2 30 rfl e29_2 e29_1)
  let e20_7 := S t 20 7 30 31 rfl e20_6 (R t 30 21 2 31 rfl e30_2 e30_1)
  let e20_8 := S t 20 8 31 32 rfl e20_7 (R t 31 21 1 32 rfl e31_1 e31_1)
  let e19_2 := S t 19 2 20 24 rfl e19_1 (R t 20 20 8 24 rfl e20_8 e20_4)
  let e19_3 := S t 19 3 24 28 rfl e19_2 (R t 24 20 8 28 rfl e24_8 e24_4)
  let e19_4 := S t 19 4 28 32 rfl e19_3 (R t 28 20 4 32 rfl e28_4 e28_4)
  let e18_2 := S t 18 2 19 28 rfl e18_1 (R t 19 19 4 28 rfl e19_4 e19_3)
  let e18_3 := S t 18 3 28 31 rfl e18_2 (R t 28 19 4 31 rfl e28_4 e28_3)
  let e18_4 := S t 18 4 31 32 rfl e18_3 (R t 31 19 1 32 rfl e31_1 e31_1)
  let e17_2 := S t 17 2 18 28 rfl e17_1 (R t 18 18 4 28 rfl e18_4 e18_2)
  let e17_3 := S t 17 3 28 30 rfl e17_2 (R t 28 18 4 30 rfl e28_4 e28_2)
  let e17_4 := S t 17 4 30 32 rfl e17_3 (R t 30 18 2 32 rfl e30_2 e30_2)
  let e16_2 := S t 16 2 17 18 rfl e16_1 (R t 17 17 4 18 rfl e17_4 e17_1)
  let e16_3 := S t 16 3 18 19 rfl e16_2 (R t 18 17 4 19 rfl e18_4 e18_1)
  let e16_4 := S t 16 4 19 20 rfl e16_3 (R t 19 17 4 20 rfl e19_4 e19_1)
  let e16_5 := S t 16 5 20 21 rfl e16_4 (R t 20 17 8 21 rfl e20_8 e20_1)
  let e16_6 := S t 16 6 21 22 rfl e16_5 (R t 21 17 4 22 rfl e21_4 e21_1)
  let e16_7 := S t 16 7 22 23 rfl e16_6 (R t 22 17 4 23 rfl e22_4 e22_1)
  let e16_8 := S t 16 8 23 24 rfl e16_7 (R t 23 17 2 24 rfl e23_2 e23_1)
  let e16_9 := S t 16 9 24 25 rfl e16_8 (R t 24 17 8 25 rfl e24_8 e24_1)
  let e16_10 := S t 16 10 25 26 rfl e16_9 (R t 25 17 4 26 rfl e25_4 e25_1)
  let e16_11 := S t 16 11 26 27 rfl e16_10 (R t 26 17 4 27 rfl e26_4 e26_1)
  let e16_12 := S t 16 12 27 28 rfl e16_11 (R t 27 17 2 28 rfl e27_2 e27_1)
  let e16_13 := S t 16 13 28 29 rfl e16_12 (R t 28 17 4 29 rfl e28_4 e28_1)
  let e16_14 := S t 16 14 29 30 rfl e16_13 (R t 29 17 2 30 rfl e29_2 e29_1)
  let e16_15 := S t 16 15 30 31 rfl e16_14 (R t 30 17 2 31 rfl e30_2 e30_1)
  let e16_16 := S t 16 16 31 32 rfl e16_15 (R t 31 17 1 32 rfl e31_1 e31_1)
  let e15_2 := S t 15 2 16 32 rfl e15_1 e16_16
  let e14_2 := S t 14 2 15 16 rfl e14_1 (R t 15 15 2 16 rfl e15_2 e15_1)
  let e14_3 := S t 14 3 16 31 rfl e14_2 e16_15
  let e14_4 := S t 14 4 31 32 rfl e14_3 (R t 31 15 1 32 rfl e31_1 e31_1)
  let e13_2 := S t 13 2 14 16 rfl e13_1 (R t 14 14 4 16 rfl e14_4 e14_2)
  let e13_3 := S t 13 3 16 30 rfl e13_2 e16_14
  let e13_4 := S t 13 4 30 32 rfl e13_3 (R t 30 14 2 32 rfl e30_2 e30_2)
  let e12_2 := S t 12 2 13 14 rfl e12_1 (R t 13 13 4 14 rfl e13_4 e13_1)
  let e12_3 := S t 12 3 14 15 rfl e12_2 (R t 14 13 4 15 rfl e14_4 e14_1)
  let e12_4 := S t 12 4 15 16 rfl e12_3 (R t 15 13 2 16 rfl e15_2 e15_1)
  let e12_5 := S t 12 5 16 29 rfl e12_4 e16_13
  let e12_6 := S t 12 6 29 30 rfl e12_5 (R t 29 13 2 30 rfl e29_2 e29_1)
  let e12_7 := S t 12 7 30 31 rfl e12_6 (R t 30 13 2 31 rfl e30_2 e30_1)
  let e12_8 := S t 12 8 31 32 rfl e12_7 (R t 31 13 1 32 rfl e31_1 e31_1)
  let e11_2 := S t 11 2 12 16 rfl e11_1 (R t 12 12 8 16 rfl e12_8 e12_4)
  let e11_3 := S t 11 3 16 28 rfl e11_2 e16_12
  let e11_4 := S t 11 4 28 32 rfl e11_3 (R t 28 12 4 32 rfl e28_4 e28_4)
  let e10_2 := S t 10 2 11 28 rfl e10_1 (R t 11 11 4 28 rfl e11_4 e11_3)
  let e10_3 := S t 10 3 28 31 rfl e10_2 (R t 28 11 4 31 rfl e28_4 e28_3)
  let e10_4 := S t 10 4 31 32 rfl e10_3 (R t 31 11 1 32 rfl e31_1 e31_1)
  let e9_2 := S t 9 2 10 28 rfl e9_1 (R t 10 10 4 28 rfl e10_4 e10_2)
  let e9_3 := S t 9 3 28 30 rfl e9_2 (R t 28 10 4 30 rfl e28_4 e28_2)
  let e9_4 := S t 9 4 30 32 rfl e9_3 (R t 30 10 2 32 rfl e30_2 e30_2)
  let e8_2 := S t 8 2 9 10 rfl e8_1 (R t 9 9 4 10 rfl e9_4 e9_1)
  let e8_3 := S t 8 3 10 11 rfl e8_2 (R t 10 9 4 11 rfl e10_4 e10_1)
  let e8_4 := S t 8 4 11 12 rfl e8_3 (R t 11 9 4 12 rfl e11_4 e11_1)
  let e8_5 := S t 8 5 12 13 rfl e8_4 (R t 12 9 8 13 rfl e12_8 e12_1)
  let e8_6 := S t 8 6 13 14 rfl e8_5 (R t 13 9 4 14 rfl e13_4 e13_1)
  let e8_7 := S t 8 7 14 15 rfl e8_6 (R t 14 9 4 15 rfl e14_4 e14_1)
  let e8_8 := S t 8 8 15 16 rfl e8_7 (R t 15 9 2 16 rfl e15_2 e15_1)
  let e7_2 := S t 7 2 8 16 rfl e7_1 e8_8
  let e7_3 := S t 7 3 16 24 rfl e7_2 e16_8
  let e7_4 := S t 7 4 24 32 rfl e7_3 e24_8
  let e6_2 := S t 6 2 7 24 rfl e6_1 (R t 7 7 4 24 rfl e7_4 e7_3)
  let e6_3 := S t 6 3 24 31 rfl e6_2 e24_7
  let e6_4 := S t 6 4 31 32 rfl e6_3 (R t 31 7 1 32 rfl e31_1 e31_1)
  let e5_2 := S t 5 2 6 24 rfl e5_1 (R t 6 6 4 24 rfl e6_4 e6_2)
  let e5_3 := S t 5 3 24 30 rfl e5_2 e24_6
  let e5_4 := S t 5 4 30 32 rfl e5_3 (R t 30 6 2 32 rfl e30_2 e30_2)
  let e4_2 := S t 4 2 5 6 rfl e4_1 (R t 5 5 4 6 rfl e5_4 e5_1)
  let e4_3 := S t 4 3 6 7 rfl e4_2 (R t 6 5 4 7 rfl e6_4 e6_1)
  let e4_4 := S t 4 4 7 8 rfl e4_3 (R t 7 5 4 8 rfl e7_4 e7_1)
  let e3_2 := S t 3 2 4 8 rfl e3_1 e4_4
  let e3_3 := S t 3 3 8 12 rfl e3_2 e8_4
  let e2_2 := S t 2 2 3 12 rfl e2_1 e3_3
  let e1_2 := S t 1 2 2 12 rfl e1_1 e2_2
  let e1_3 := S t 1 3 12 14 rfl e1_2 e12_2
  let e1_4 := S t 1 4 14 16 rfl e1_3 e14_2
  let e2_3 := S t 2 3 12 15 rfl e2_2 e12_3
  let e2_4 := S t 2 4 15 16 rfl e2_3 (R t 15 3 2 16 rfl e15_2 e15_1)
  let e3_4 := S t 3 4 12 16 rfl e3_3 e12_4
  let e4_5 := S t 4 5 8 13 rfl e4_4 e8_5
  let e4_6 := S t 4 6 13 14 rfl e4_5 (R t 13 5 4 14 rfl e13_4 e13_1)
  let e4_7 := S t 4 7 14 15 rfl e4_6 (R t 14 5 4 15 rfl e14_4 e14_1)
  let e4_8 := S t 4 8 15 16 rfl e4_7 (R t 15 5 2 16 rfl e15_2 e15_1)
  ⟨e1_4, e2_4, e3_4, e4_4, e4_8, e5_4⟩

theorem small (T : Family) :
    F T 5 1 2 = 4 ∧ F T 5 2 2 = 4 ∧ F T 5 3 2 = 4 ∧
    F T 5 4 2 = 3 ∧ F T 5 4 3 = 4 ∧ F T 5 5 2 = 5 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := small5 (T 5)
  unfold F
  rw [show 2^2 = 4 from rfl, show 2^3 = 8 from rfl, h₁,h₂,h₃,h₄,h₅,h₆]
  decide

end LaverStacks

#print axioms LaverStacks.small
