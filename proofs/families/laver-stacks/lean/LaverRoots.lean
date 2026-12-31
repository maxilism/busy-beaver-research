-- maxilism | CC BY 4.0 for original contributions
/- Finite comparison of the ordered-stack endpoints of hzyhhzy's
   multicolor Laver machines. Representatives are positive throughout. -/
import LaverAction

namespace LaverStacks

def trial (T : Family) (n a : Nat) := (T n).op ((T n).op ((T n).op a 4) 5) 4

def testV (T : Family) (n a : Nat) := v n (trial T n a)

theorem inTiny {n a : Nat} (hn : 3 ≤ n) (ha : 1 ≤ a) (hu : a ≤ 8) : InRow n a :=
  InRow.lift (k := 3) ⟨ha,hu⟩ hn

theorem in4 {n : Nat} (hn : 3 ≤ n) : InRow n 4 := inTiny hn (by decide) (by decide)
theorem in5 {n : Nat} (hn : 3 ≤ n) : InRow n 5 := inTiny hn (by decide) (by decide)

theorem product4 (T : Family) {n a : Nat} (hn : 3 ≤ n) (ha : 1 ≤ a) (hu : a ≤ 5) :
    (T n).op a 4 = (T n).op ((T n).op ((T n).op (a+1) (a+1)) (a+1)) (a+1) := by
  have u : 8 ≤ 2^n := (inPow hn).2
  have h := (T n).next a
  rw [h 3 ha (by omega) (by decide) (by omega), h 2 ha (by omega) (by decide) (by omega),
      h 1 ha (by omega) (by decide) (by omega), (T n).first a ha (by omega)]

theorem testV_top (T : Family) {n a : Nat} (hn : 3 ≤ n) (h : InRow n a) :
    testV T n a = n ↔ trial T n a = 2^n := by
  have b := inOp T (inOp T (inOp T h (in4 hn)) (in5 hn)) (in4 hn)
  exact v_top b.1 b.2

theorem seven_test (T : Family) {n : Nat} (hn : 3 ≤ n) : Hit T seven n ↔ testV T n 5 ≠ n := by
  rw [Ne, testV_top T hn (in5 hn)]
  simp only [Hit, seven, List.foldl_cons, List.foldl_nil, (T n).top _ (by decide : 1 ≤ 6)
    (inTiny hn (by decide : 1 ≤ 6) (by decide)).2, trial, product4 T hn (by decide : 1 ≤ 5) (by decide)]

theorem ten_test (T : Family) {n : Nat} (hn : 3 ≤ n) : Hit T ten n ↔ testV T n 4 ≠ n := by
  rw [Ne, testV_top T hn (in4 hn)]
  simp only [Hit, ten, List.foldl_cons, List.foldl_nil, (T n).top _ (by decide : 1 ≤ 5) (in5 hn).2,
    trial, product4 T hn (by decide : 1 ≤ 4) (by decide)]

namespace Frame
variable {T : Family} (W : Frame T) {n k a : Nat}
include W

theorem cutTest (hk : 3 ≤ k) (g : k ≤ n) (h : InRow k a) :
    testV T k a = min k (testV T n a) := by
  have i := in4 hk
  have j := in5 hk
  have a' := h.lift g
  have i' := i.lift g
  have j' := j.lift g
  have x := inOp T a' i'
  have y := inOp T x j'
  unfold testV trial
  rw [← v_clip g, W.R g y.1 y.2 i'.1 i'.2, W.R g x.1 x.2 j'.1 j'.2,
      W.R g a'.1 a'.2 i'.1 i'.2, clip_id h.1 h.2, clip_id i.1 i.2, clip_id j.1 j.2]

theorem test_formula (hn : 3 ≤ n) (h : InRow n a) (g : 2 < F T n a 2) :
    testV T n a = F T n ((T n).op a 4) (F T n 5 2) := by
  have x := inOp T h (in4 hn)
  have fixed := W.fixed (r := 2) x g
  have z := W.ldF x (in5 hn) (by omega : 2 ≤ n)
  rw [fixed] at z
  exact z

end Frame
end LaverStacks

#print axioms LaverStacks.inTiny
#print axioms LaverStacks.in4
#print axioms LaverStacks.in5
#print axioms LaverStacks.product4
#print axioms LaverStacks.testV_top
#print axioms LaverStacks.seven_test
#print axioms LaverStacks.ten_test
#print axioms LaverStacks.Frame.cutTest
#print axioms LaverStacks.Frame.test_formula
