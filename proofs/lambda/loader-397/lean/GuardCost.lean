-- maxilism | CC BY 4.0 for original contributions
import Rounds

/- Numerical transport for a guarded translation of a finite proof.
   The source threshold alone would not bound P if d = 0. -/
set_option autoImplicit false
namespace BBZ.DOne
open FiniteTypes BBZ.Free

/- No leaf rule can refute a context made entirely of double-negated
   existentials, and this property persists through thinning. -/
private theorem guardHeightAux {K P d : Nat} {g : Ctx} {Γ : Hyps g}
    (p : Tree K P d Γ)
    (h : ∀ a, a ∈ Γ → ∃ (k : Lev) (b : Form (k::g)), a = (Form.ex k b).neg.neg) : 1 ≤ d := by
  induction p with
  | clash a i j =>
    obtain ⟨_,_,rfl⟩ := h a i
    obtain ⟨_,_,e⟩ := h _ j
    cases e
  | arithmetic p =>
    refine False.elim (p (fun _ => 0) ?_ ?_)
    · intro a i; obtain ⟨_,_,e⟩ := h _ i; cases e
    · intro a i; obtain ⟨_,_,e⟩ := h _ i; cases e
  | ext _ _ _ _ _ i _ =>
    obtain ⟨_,_,e⟩ := h _ i
    cases e
  | thin l s _ ih => exact Nat.le_trans (ih fun a i => h a (s a i)) l
  | _ => exact Nat.succ_pos _

/-- A refutation of a negated numerical bound has positive height. -/
theorem guardHeight {K P d : Nat} {R : Nat → Nat → Prop}
    (p : Tree K P d [(bound R).neg]) : 1 ≤ d := by
  apply guardHeightAux p
  intro a i
  obtain rfl := List.mem_singleton.mp i
  exact ⟨_,_,rfl⟩


private theorem guardLinear {x : Nat} (hx : 100 ≤ x) : 500*x ≤ fgh 2 x :=
  Nat.le_trans (Nat.mul_le_mul_left 500 (Nat.le_mul_of_pos_right _ (by omega))) (f2_big hx)

/-- The input for the two translation estimates fits below f₄(k). -/
private theorem guardInput {k K P d : Nat} (hk : 100 ≤ k)
    (src : threshold K P d ≤ 2^(4*k+40)) (hd : 1 ≤ d) :
    K+P+2*d+2^d+1000 ≤ fgh 4 k := by
  let s := 2^(4*k+40)
  have hs : 100 ≤ s := Nat.le_trans (by omega : 100 ≤ 4*k+40+1) Nat.lt_two_pow_self
  have sk : s ≤ fgh 3 k := by
    have h : 4*k+40 ≤ fgh 2 k := by have := guardLinear hk; omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) h)
      (Nat.le_trans (fgh2_pow (by omega)) (fgh_two (by omega)))
  have h : K+P+2*d+2^d+1000 ≤ fgh 3 s := by
    unfold threshold at src
    have : d ≤ (4*P+14)*d := Nat.le_mul_of_pos_left _ (by omega)
    have hpd : 4*P+14 ≤ (4*P+14)*d := Nat.le_mul_of_pos_right _ hd
    have ds : d ≤ s := by omega
    have a : 2^d ≤ fgh 2 s := Nat.le_trans (Nat.pow_le_pow_right (by decide) ds) (fgh2_pow (by omega))
    have b := fgh_ge 2 s
    have c := guardLinear (x:=fgh 2 s) (by omega)
    exact Nat.le_trans (by omega) (fgh_two (j:=2) (by omega))
  exact Nat.le_trans h (Nat.le_trans (fgh_mono 3 sk) (fgh_two (by omega)))

private theorem guardOutput {y P M e δ : Nat} (hy : 100 ≤ y) (h : P ≤ y)
    (m : M ≤ y) (t : e ≤ y) (extra : δ ≤ y) :
    threshold (wid M) P (e+δ) ≤ fgh 2 y := by
  have l : (4*P+14)*(e+δ) ≤ (5*y)*(2*y) := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_mul_mul_comm 5] at l
  have yy : y ≤ y*y := Nat.le_mul_of_pos_right _ (by omega)
  unfold threshold wid
  exact Nat.le_trans (by omega) (f2_big hy)

/-- The translated width and auxiliary height may each cost f₉₀ of the
    expanded input. `guardHeight` supplies hd for the source of `Bd.tree`. -/
theorem guardCost {k K P d M e : Nat} (hk : 100 ≤ k)
    (src : threshold K P d ≤ 2^(4*k+40)) (hd : 1 ≤ d)
    (m : M ≤ fgh 90 (K+P+2*d+2^d+1000)) (t : e ≤ fgh 90 (K+P+2*d+2^d+1000)) :
    threshold (wid M) P (e + (40*d+400)*(d+1)) ≤ fgh 101 k := by
  let n := K+P+2*d+2^d+1000
  let y := fgh 90 n
  change M ≤ y at m
  change e ≤ y at t
  have hpow : 0 ≤ 2^d := Nat.zero_le _
  have hn : 100 ≤ n := by omega
  have ny : n ≤ y := fgh_ge _ _
  have hy : 100 ≤ y := by omega
  have extra : (40*d+400)*(d+1) ≤ y := by
    have l : (40*d+400)*(d+1) ≤ (40*n)*n := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_assoc] at l
    have l' : (40*d+400)*(d+1) ≤ 500*(n*n) := Nat.le_trans l (Nat.mul_le_mul_right _ (by decide))
    exact Nat.le_trans (Nat.le_trans l' (f2_big hn)) (fgh_lvl (j:=90) (by decide) (by omega))
  have py : P ≤ y := by omega
  have cost := guardOutput hy py m t extra
  have nk : n ≤ fgh 90 k := Nat.le_trans (guardInput hk src hd) (fgh_lvl (by decide) (by omega))
  have yk := fgh_mono 90 nk
  exact Nat.le_trans cost (Nat.le_trans (fgh_lvl (j:=90) (by decide) (by omega))
    (Nat.le_trans (fgh_mono 90 yk) (Nat.le_trans (fgh_three (by omega))
      (fgh_lvl (by decide) (by omega)))))

#print axioms guardCost
#print axioms guardHeight
end BBZ.DOne
