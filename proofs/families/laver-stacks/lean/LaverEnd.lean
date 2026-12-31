-- maxilism | CC BY 4.0 for original contributions
/- The 7×4 stack has hzyhhzy's row-1 endpoint. The 10×3 stack
   admits bounds in terms of the periods of rows 4 and 5. -/
import LaverPeriod

namespace LaverStacks

variable (T : Family) {n : Nat}

theorem five_full : F T 5 1 4 = 5 := by
  have a := (anchors T (Nat.le_refl 5)).2.2.2.2.2
  have b := (common T (Nat.le_refl 5)).2.2.2
  have m := (frame T).mono (in5 (by decide : 3 ≤ 5)) (by decide : 2 ≤ 3) (by decide : 3 ≤ 5)
  have y := F_le T 5 1 4
  omega

theorem seven_hit (hn : 3 ≤ n) :
    Hit T seven n ↔ ∃ i, First (RowPeriod T 1 5) i ∧ i ≤ n := by
  rw [seven_test T hn]
  rcases Nat.lt_or_ge n 5 with lt|ge
  · have z := (frame T).cutTest hn (Nat.le_of_lt lt) (in5 hn)
    rw [seven_value T (Nat.le_refl 5), five_full T, Nat.min_eq_left (Nat.le_of_lt lt)] at z
    exact iff_of_false (fun h => h z) fun ⟨_, h, l⟩ => (Nat.not_le_of_lt lt) (Nat.le_trans h.1.1 l)
  rw [seven_value T ge]
  constructor
  · intro ne
    have e : F T n 1 4 < n := Nat.lt_of_le_of_ne (F_le _ _ _ _) ne
    exact ⟨_, row_first T (inOne _) (by omega : 4 ≤ n) e, e⟩
  · rintro ⟨i, hi, le⟩
    have := row_lift T (r := 4) hi le (inOne n)
    omega

theorem seven_period (q : Nat) : Wins T seven q ↔ First (RowPeriod T 1 5) q := by
  constructor
  · rintro ⟨lo, hit, early⟩
    obtain ⟨i, hi, le⟩ := (seven_hit T lo).mp hit
    have il : 3 ≤ i := Nat.le_trans (by decide) hi.1.1
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact hi
    exact False.elim (early i il lt ((seven_hit T il).mpr ⟨i, hi, Nat.le_refl i⟩))
  · intro h
    have lo : 3 ≤ q := Nat.le_trans (by decide) h.1.1
    refine ⟨lo, (seven_hit T lo).mpr ⟨q, h, Nat.le_refl q⟩, ?_⟩
    intro j lj lt hit
    obtain ⟨i, hi, le⟩ := (seven_hit T lj).mp hit
    exact h.2 _ (Nat.lt_of_le_of_lt le lt) hi.1

section general
variable {a b k r : Nat}

theorem v_val (hk : k+1 ≤ n) (d : 2^k ∣ a) (nd : ¬ 2^(k+1) ∣ a) : v n a = k := by
  have := (le_v (by omega : k ≤ n)).mpr d
  have : ¬ k+1 ≤ v n a := fun g => nd ((le_v hk).mp g)
  omega

theorem clip_top (hk : k ≤ n) (h : k ≤ v n a) : clip k a = 2^k :=
  (v_top (clip_pos k a) (clip_le k a)).mp (by rw [v_clip hk, Nat.min_eq_left h])

/-- a*2 = (a+1)*(a+1), read as a critical index. -/
theorem F_two (ha : 1 ≤ a) (hA : a < 2^n) (h2 : 1 ≤ n) :
    F T n a 1 = F T n (a+1) (v n (a+1)) := by
  have g : 2 ≤ 2^n := (inPow h2).2
  have i : InRow n (a+1) := ⟨by omega, hA⟩
  rw [← (frame T).prod i i]
  show v n ((T n).op a 2) = _
  rw [(T n).next a 1 ha hA (by decide) g, (T n).first a ha hA]

theorem F_zero (ha : 1 ≤ a) (hA : a < 2^n) : F T n a 0 = v n (a+1) := by
  show v n ((T n).op a 1) = _
  rw [(T n).first a ha hA]

/-- At the order where a*4 vanishes, a*5 is a+1. -/
theorem drop (hn : 3 ≤ n) (ha : 1 ≤ a) (hA : a < 2^n) :
    clip (F T n a 2) ((T n).op a 5) = clip (F T n a 2) (a+1) := by
  have g : 8 ≤ 2^n := (inPow hn).2
  have i : InRow n a := ⟨ha, Nat.le_of_lt hA⟩
  have j : InRow n (a+1) := ⟨by omega, hA⟩
  have o := inOp T i (in4 hn)
  have le := F_le T n a 2
  have t : clip (F T n a 2) ((T n).op a 4) = 2^(F T n a 2) :=
    clip_top le (Nat.le_refl _)
  rw [(T n).next a 4 ha hA (by decide) (by omega), (frame T).R le o.1 o.2 j.1 j.2, t]
  exact (T _).top _ (clip_pos _ _) (clip_le _ _)

/-- Rows that agree modulo 2^k share critical indices below k. -/
theorem agree (hk : k ≤ n) (ha : InRow n a) (hb : InRow n b) (e : clip k a = clip k b)
    (hr : r ≤ k) (lt : F T n b r < k) : F T n a r = F T n b r := by
  have x := (frame T).cut hk ha hr
  have y := (frame T).cut hk hb hr
  rw [e, y] at x
  omega

end general

theorem low_rows (hn : 5 ≤ n) : F T n 1 1 = 2 ∧ F T n 5 1 = 3 ∧ F T n 6 1 = 3 ∧
    F T n 7 0 = 3 := by
  have g : 32 ≤ 2^n := (inPow hn).2
  have z7 := F_zero T (n := n) (a := 7) (by decide) (by omega)
  have z3 := F_zero T (n := n) (a := 3) (by decide) (by omega)
  rw [v_val (k := 3) (by omega) (by decide) (by decide)] at z7
  rw [v_val (k := 2) (by omega) (by decide) (by decide)] at z3
  have a1 := F_two T (n := n) (a := 1) (by decide) (by omega) (by omega)
  have a2 := F_two T (n := n) (a := 2) (by decide) (by omega) (by omega)
  have a5 := F_two T (n := n) (a := 5) (by decide) (by omega) (by omega)
  have a6 := F_two T (n := n) (a := 6) (by decide) (by omega) (by omega)
  rw [v_val (k := 1) (by omega) (by decide) (by decide)] at a1 a5
  rw [v_val (k := 0) (by omega) (by decide) (by decide)] at a2 a6
  simp only [Nat.reduceAdd] at a1 a2 a5 a6
  omega

/-- For a hit, the three row indices J(7,2), J(6,2), J(5,2) increase
    strictly. The last two terms below count the two resulting gaps. -/
theorem ten_gap (hn : 5 ≤ n) (lt : testV T n 4 < n) :
    5 ≤ F T n 7 2 ∧ F T n 7 2 < F T n 6 2 ∧ F T n 6 2 < F T n 5 2 ∧ F T n 5 2 < n ∧
    F T n 5 (F T n 5 2) + (F T n 5 2 - F T n 6 2) + (F T n 5 2 - F T n 7 2)
      ≤ testV T n 4 := by
  have H := frame T
  have g3 : 3 ≤ n := by omega
  have g : 32 ≤ 2^n := (inPow hn).2
  obtain ⟨o1,o5,o6,o7⟩ := low_rows T hn
  have I5 := in5 g3
  have I6 : InRow n 6 := inTiny g3 (by decide) (by decide)
  have I7 : InRow n 7 := inTiny g3 (by decide) (by decide)
  have s63 := H.succF (n := n) (a := 5) (r := 1) (by decide) (by omega) (by omega)
  have s73 := H.succF (n := n) (a := 6) (r := 1) (by decide) (by omega) (by omega)
  rw [o1,o5] at s63
  rw [o1,o6] at s73
  simp only [Nat.reduceAdd] at s63 s73
  have V := H.test_formula g3 (in4 g3) (by have := (anchors T hn).2.2.2.1; omega)
  rw [product4 T g3 (by decide : 1 ≤ 4) (by decide)] at V
  simp only [Nat.reduceAdd] at V
  have Z := inOp T I5 I5
  have Y := inOp T Z I5
  have X := inOp T Y I5
  -- Write Z = 5 ⋆ 5, Y = Z ⋆ 5 and X = Y ⋆ 5 = 4 ⋆ 4.
  have sV := H.above X (F_le T n 5 2)
  have ps := H.strict I6 (by decide : 2 < 3) g3
    (by have := H.mono I6 (by decide : 2 ≤ 3) g3; omega)
  have wp := H.strict I7 (by decide : 2 < 3) g3
    (by have := H.mono I7 (by decide : 2 ≤ 3) g3; omega)
  have w1 := H.strict I7 (by decide : 0 < 1) (by omega) (by omega)
  have w2 := H.strict I7 (by decide : 1 < 2) (by omega)
    (by have := H.mono I7 (by decide : 1 ≤ 2) (by omega); omega)
  -- Z and Y reduce to 6 and 7 at orders J(5,2) and J(6,2), respectively.
  have d5 := drop T g3 (a := 5) (by decide) (by omega)
  have d6 := drop T g3 (a := 6) (by decide) (by omega)
  have z2 := agree T (F_le T n 5 2) Z I6 d5 (by omega : 2 ≤ F T n 5 2) (by omega)
  have cy : clip (F T n 6 2) ((T n).op ((T n).op 5 5) 5) = clip (F T n 6 2) 7 := by
    have le := F_le T n 6 2
    have zz : clip (F T n 6 2) ((T n).op 5 5) = clip (F T n 6 2) 6 := by
      have c := congrArg (clip (F T n 6 2)) d5
      rwa [clip_clip (by omega), clip_clip (by omega)] at c
    rw [H.R le Z.1 Z.2 I5.1 I5.2, zz, ← H.R le I6.1 I6.2 I5.1 I5.2]
    exact d6
  have y2 := agree T (F_le T n 6 2) Y I7 cy (by omega : 2 ≤ F T n 6 2) (by omega)
  -- Left distributivity identifies the lower endpoint in each gap.
  have l1 := H.ldF Y I5 (by omega : 2 ≤ n)
  have l2 := H.ldF Z I5 (by omega : 2 ≤ n)
  have l3 := H.ldF I5 I5 (by omega : 2 ≤ n)
  rw [y2] at l1
  rw [z2] at l2
  have g1 := grow T X (by omega : F T n 7 2 ≤ F T n 5 2) (F_le _ _ _ _) (by omega)
  have g2 := grow T Y (by omega : F T n 6 2 ≤ F T n 5 2) (F_le _ _ _ _) (by omega)
  omega

/-- Every nonzero 10×3 trial at order n forces q(5,q(5,3)) to exist at least three orders below n. -/
theorem ten_forces_gap {n : Nat} (hn : 3 ≤ n) (hit : Hit ordinary ten n) :
    ∃ a q u, RowThreshold 1 5 a ∧ RowThreshold 5 3 q ∧ RowThreshold 5 q u ∧
      8 ≤ q ∧ q < a ∧ a + (q-4) ≤ u ∧ u + 3 ≤ n := by
  have hi : 5 ≤ n+5 := by omega
  have B := (frame ordinary).cutTest hn (by omega : n ≤ n+5) (in4 hn)
  rw [ten_test ordinary hn] at hit
  have G := ten_gap ordinary hi (by omega)
  have I5 := in5 (by omega : 3 ≤ n+5)
  have r5 := (common ordinary hi).2.2.2
  have gr := grow ordinary I5 (by omega : 3 ≤ F ordinary (n+5) 5 2) (F_le _ _ _ _) (by omega)
  have sr := (frame ordinary).strict I5 (by decide : 2 < 3) (by omega) (by omega)
  have fa := row_first ordinary (inOne (n+5)) (by omega : 4 ≤ n+5) (by omega)
  have fq := row_first ordinary I5 (by omega : 2 ≤ n+5) (by omega)
  have fu := row_first ordinary I5 (F_le ordinary (n+5) 5 2) (by omega)
  refine ⟨_, _, _, fa, fq, fu, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The 10×3 trial reads column 4 of row 4 ⋆ 5. -/
theorem ten_row (hn : 3 ≤ n) : testV T n 4 = F T n ((T n).op 4 5) 2 := by
  have g : 8 ≤ 2^n := (inPow hn).2
  have e := (T n).next 4 4 (by decide) (by omega) (by decide) (by omega)
  unfold testV trial
  rw [show (T n).op ((T n).op 4 4) 5 = (T n).op 4 5 from e.symm]
  rfl

/-- V ≤ J(4,J(5,2)), strictly if the trial succeeds. -/
theorem ten_upper_row (hn : 5 ≤ n) : testV T n 4 ≤ F T n 4 (F T n 5 2) ∧
    (testV T n 4 < n → testV T n 4 < F T n 4 (F T n 5 2)) := by
  have H := frame T
  have g3 : 3 ≤ n := by omega
  have U := inOp T (in4 g3) (in5 g3)
  have l := H.ldF (in4 g3) (in5 g3) (by omega : 2 ≤ n)
  rw [(anchors T hn).2.2.2.1] at l
  rw [ten_row T g3, ← l]
  exact ⟨H.mono U (by decide) g3, fun lt => H.strict U (by decide) g3 lt⟩

/-- q(5,3)=q and q(4,q)=u suffice, with the first hit before u. -/
theorem ten_exists_row {q u : Nat} (hq : RowThreshold 5 3 q) (hu : RowThreshold 4 q u) :
    ∃ n, Wins ordinary ten n ∧ n < u := by
  have qu := hu.1.1
  have g3 : 3 ≤ u+5 := by omega
  have eq := row_lift ordinary hq (by omega : q ≤ u+5) (in5 g3)
  subst eq
  have eu := row_lift ordinary hu (by omega : u ≤ u+5) (in4 g3)
  have hi : 5 ≤ u+5 := by omega
  have R := ten_upper_row ordinary hi
  have lt : testV ordinary (u+5) 4 < u+5 := by omega
  have G := ten_gap ordinary hi lt
  have R2 := R.2 lt
  have g : 3 ≤ u-1 := by omega
  have c := (frame ordinary).cutTest g (by omega : u-1 ≤ u+5) (in4 g)
  obtain ⟨n,h,w⟩ := first_win g ((ten_test ordinary g).mpr (by omega))
  exact ⟨n,w,by omega⟩

/-- Two periods of row 1 also suffice, with a quantitative comparison. -/
theorem first_row_suffices {a b : Nat} (ha : RowThreshold 1 5 a) (hb : RowThreshold 1 a b) :
    ∃ q u, RowThreshold 5 3 q ∧ RowThreshold 4 q u ∧ q < a ∧ u + (a-q) ≤ b := by
  have ab := hb.1.1
  have hi : 5 ≤ b+5 := by omega
  have g3 : 3 ≤ b+5 := by omega
  have ea := row_lift ordinary (r := 4) ha (by omega : a ≤ b+5) (inOne (b+5))
  subst ea
  have eb := row_lift ordinary hb (by omega : b ≤ b+5) (inOne (b+5))
  have r5 := (common ordinary hi).2.2.2
  have r4 := common_next ordinary hi
  have I5 := in5 g3
  have I4 := in4 g3
  have sr := (frame ordinary).strict I5 (by decide : 2 < 3) g3
    (by have := (frame ordinary).mono I5 (by decide : 2 ≤ 3) g3; omega)
  have gr := grow ordinary I4 (Nat.le_of_lt sr) (F_le _ _ _ _) (by rw [r5]; omega)
  rw [r5] at gr sr
  have fq := row_first ordinary I5 (by omega : 2 ≤ b+5) (by omega)
  have fu := row_first ordinary I4 (F_le ordinary (b+5) 5 2) (by omega)
  exact ⟨_,_,fq,fu,by omega,by omega⟩

end LaverStacks

#print axioms LaverStacks.five_full
#print axioms LaverStacks.seven_hit
#print axioms LaverStacks.seven_period
#print axioms LaverStacks.v_val
#print axioms LaverStacks.clip_top
#print axioms LaverStacks.F_two
#print axioms LaverStacks.F_zero
#print axioms LaverStacks.drop
#print axioms LaverStacks.agree
#print axioms LaverStacks.low_rows
#print axioms LaverStacks.ten_gap
#print axioms LaverStacks.ten_forces_gap
#print axioms LaverStacks.ten_row
#print axioms LaverStacks.ten_upper_row
#print axioms LaverStacks.ten_exists_row
#print axioms LaverStacks.first_row_suffices
