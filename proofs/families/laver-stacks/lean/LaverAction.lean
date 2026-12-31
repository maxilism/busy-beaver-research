-- maxilism | CC BY 4.0 for original contributions
import LaverShape
import LaverVal

namespace LaverStacks

theorem InRow.lift {k n a : Nat} (h : InRow k a) (g : k ≤ n) : InRow n a :=
  ⟨h.1,Nat.le_trans h.2 (inPow g).2⟩

theorem inClip (k a : Nat) : InRow k (clip k a) := ⟨clip_pos k a, clip_le k a⟩

theorem F_le (T : Family) (n a r : Nat) : F T n a r ≤ n := v_le _ _

theorem F_top (T : Family) {n a r : Nat} (h : InRow n a) (hr : r ≤ n) :
    F T n a r = n ↔ (T n).op a (2^r) = 2^n := by
  have g := inOp T h (inPow hr)
  exact v_top g.1 g.2

structure Frame (T : Family) : Prop where
  L : ∀ n, Last (T n)
  R : ∀ {n k a b : Nat}, k ≤ n → 1 ≤ a → a ≤ 2^n → 1 ≤ b → b ≤ 2^n →
    clip k ((T n).op a b) = (T k).op (clip k a) (clip k b)

namespace Frame
variable {T : Family} (W : Frame T) {n k a b r s : Nat}
include W

theorem cut (g : k ≤ n) (h : InRow n a) (hr : r ≤ k) :
    F T k (clip k a) r = min k (F T n a r) := by
  have z := inPow (Nat.le_trans hr g)
  have y := inPow hr
  unfold F
  rw [← v_clip g, W.R g h.1 h.2 z.1 z.2, clip_id y.1 y.2]

theorem restrictF (g : k ≤ n) (h : InRow k a) (hr : r ≤ k) :
    F T k a r = min k (F T n a r) := by
  have u := W.cut g (h.lift g) hr
  rw [clip_id h.1 h.2] at u
  exact u

/-- At each lower cut the vanishing columns are exactly a valuation threshold. -/
theorem threshold (g : k ≤ n) (h : InRow n a) :
    ∃ p, p ≤ k ∧ ∀ b, InRow n b → (k ≤ v n ((T n).op a b) ↔ p ≤ v n b) := by
  obtain ⟨p,hp,HP⟩ := p_exists T (W.L k) (inClip k a)
  refine ⟨p,hp,?_⟩
  intro b hb
  have e := W.R g h.1 h.2 hb.1 hb.2
  have u := v_top (clip_pos k ((T n).op a b)) (clip_le k ((T n).op a b))
  rw [v_clip g,e,HP _ (clip_pos k b) (clip_le k b),← le_v hp,v_clip g] at u
  omega

theorem prod (h : InRow n a) (hb : InRow n b) :
    v n ((T n).op a b) = F T n a (v n b) := by
  have eq (k : Nat) (g : k ≤ n) : k ≤ v n ((T n).op a b) ↔ k ≤ F T n a (v n b) := by
    obtain ⟨p,_,hp⟩ := W.threshold g h
    unfold F
    rw [hp b hb, hp _ (inPow (v_le _ _)), v_pow (v_le _ _)]
  exact Nat.le_antisymm ((eq _ (v_le _ _)).mp (Nat.le_refl _))
    ((eq _ (F_le _ _ _ _)).mpr (Nat.le_refl _))

theorem above (h : InRow n a) (hr : r ≤ n) : r ≤ F T n a r := by
  obtain ⟨p,hp,H⟩ := W.threshold hr h
  apply (H _ (inPow hr)).mpr
  rw [v_pow hr]; exact hp

theorem mono (h : InRow n a) (rs : r ≤ s) (hs : s ≤ n) : F T n a r ≤ F T n a s := by
  obtain ⟨p,_,H⟩ := W.threshold (F_le T n a r) h
  have hr := Nat.le_trans rs hs
  have v1 := (H _ (inPow hr)).mp (Nat.le_refl _)
  apply (H _ (inPow hs)).mpr
  rw [v_pow hr] at v1
  rw [v_pow hs]
  exact Nat.le_trans v1 rs

/-- Strict increase, up to saturation. -/
theorem strict (h : InRow n a) (rs : r < s) (hs : s ≤ n) (lt : F T n a r < n) :
    F T n a r < F T n a s := by
  have le := W.mono h (Nat.le_of_lt rs) hs
  rcases Nat.eq_or_lt_of_le le with e|g
  · have sk := W.above h hs
    let k := F T n a r
    have kn : k+1 ≤ n := lt
    have sk' : s ≤ k+1 := by unfold k; omega
    have atHalf (i : Nat) (hi : i ≤ k+1) (val : F T n a i = k) :
        (T (k+1)).op (clip (k+1) a) (2^i) = 2^k := by
      have f := W.cut kn h hi
      rw [val, Nat.min_eq_right (Nat.le_succ _)] at f
      apply half (inOp T (inClip _ _) (inPow hi))
      · intro z
        have := (F_top T (inClip _ _) hi).mpr z
        omega
      · exact (le_v (Nat.le_succ k)).mp (Nat.le_of_eq f.symm)
    have u := atHalf r (by omega) rfl
    have d := atHalf s sk' e.symm
    have nz : (T (k+1)).op (clip (k+1) a) (2^s) ≠ 2^(k+1) := by
      rw [d]; exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    have x := row_lt T (W.L _) (inClip _ _) rs sk' nz
    rw [u,d] at x
    exact False.elim (Nat.lt_irrefl _ x)
  · exact g

theorem fixed (h : InRow n a) (lt : r < v n a) : F T n a r = r := by
  have kn := Nat.le_trans lt (v_le _ _)
  have hr := Nat.le_succ r
  have E := (v_top (clip_pos (r+1) a) (clip_le (r+1) a)).mp
    (by rw [v_clip kn, Nat.min_eq_left lt])
  have z := W.cut kn h hr
  rw [E] at z
  have iden : F T (r+1) (2^(r+1)) r = r := by
    unfold F
    rw [(T (r+1)).top _ (inPow hr).1 (inPow hr).2, v_pow hr]
  rw [iden] at z
  omega

/-- The critical-index form of left distributivity. -/
theorem ldF (h : InRow n a) (g : InRow n b) (hr : r ≤ n) :
    F T n ((T n).op a b) (F T n a r) = F T n a (F T n b r) := by
  have y := inPow hr
  change F T n ((T n).op a b) (v n ((T n).op a (2^r))) = F T n a (v n ((T n).op b (2^r)))
  rw [← W.prod (inOp T h g) (inOp T h y), ← W.prod h (inOp T g y),
      ld (T n) (W.L n) _ _ _ h.1 h.2 g.1 g.2 y.1 y.2]

theorem succF (ha : 1 ≤ a) (ha' : a < 2^n) (hr : r ≤ n) :
    F T n (a+1) (F T n a r) = F T n a (F T n 1 r) := by
  have y := W.ldF ⟨ha, Nat.le_of_lt ha'⟩ (inOne n) hr
  rw [(T n).first a ha ha'] at y
  exact y

end Frame
end LaverStacks

#print axioms LaverStacks.InRow.lift
#print axioms LaverStacks.inClip
#print axioms LaverStacks.F_le
#print axioms LaverStacks.F_top
#print axioms LaverStacks.Frame.cut
#print axioms LaverStacks.Frame.restrictF
#print axioms LaverStacks.Frame.threshold
#print axioms LaverStacks.Frame.prod
#print axioms LaverStacks.Frame.above
#print axioms LaverStacks.Frame.mono
#print axioms LaverStacks.Frame.strict
#print axioms LaverStacks.Frame.fixed
#print axioms LaverStacks.Frame.ldF
#print axioms LaverStacks.Frame.succF
