-- maxilism | CC BY 4.0
import KHier
import Raw

/-! Arithmetic of the fast-growing hierarchy of KHier.lean, and sizes along reductions. The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes

theorem fgh_all (j : Nat) : (∀ x, x ≤ fgh j x) ∧ (∀ x y, x ≤ y → fgh j x ≤ fgh j y) := by
  induction j with
  | zero => exact ⟨fun x => Nat.le_succ x,fun x y l => Nat.succ_le_succ l⟩
  | succ j ih =>
    have a : ∀ k x y, x ≤ y → rep (fgh j) k x ≤ rep (fgh j) k y := fun k x y l => by
      induction k with | zero => exact l | succ k h => exact ih.2 _ _ h
    have b : ∀ k x, x ≤ rep (fgh j) k x := fun k x => by
      induction k with | zero => exact Nat.le_refl _ | succ k h => exact Nat.le_trans h (ih.1 _)
    have c : ∀ k k' x, k ≤ k' → rep (fgh j) k x ≤ rep (fgh j) k' x := fun k k' x l => by
      induction l with | refl => exact Nat.le_refl _ | step _ h => exact Nat.le_trans h (ih.1 _)
    exact ⟨fun x => b x x,fun x y l => Nat.le_trans (a x x y l) (c x y y l)⟩
theorem fgh_ge (j x : Nat) : x ≤ fgh j x := (fgh_all j).1 x
theorem fgh_mono (j : Nat) {x y : Nat} (l : x ≤ y) : fgh j x ≤ fgh j y := (fgh_all j).2 x y l
theorem rep_le (j : Nat) {k k' : Nat} (l : k ≤ k') (x : Nat) : rep (fgh j) k x ≤ rep (fgh j) k' x := by
  induction l with | refl => exact Nat.le_refl _ | step _ h => exact Nat.le_trans h (fgh_ge _ _)
theorem fgh_rep {j k x : Nat} (l : k ≤ x) : rep (fgh j) k x ≤ fgh (j+1) x := rep_le j l x
theorem fgh_up {j x : Nat} (l : 1 ≤ x) : fgh j x ≤ fgh (j+1) x := fgh_rep (k:=1) l
theorem fgh_two {j x : Nat} (l : 2 ≤ x) : fgh j (fgh j x) ≤ fgh (j+1) x := fgh_rep (k:=2) l
theorem fgh_three {j x : Nat} (l : 3 ≤ x) : fgh j (fgh j (fgh j x)) ≤ fgh (j+1) x := fgh_rep (k:=3) l
theorem fgh_lvl {i j x : Nat} (l : i ≤ j) (h : 1 ≤ x) : fgh i x ≤ fgh j x := by
  induction l with | refl => exact Nat.le_refl _ | step _ ih => exact Nat.le_trans ih (fgh_up h)
theorem fgh_one (x : Nat) : fgh 1 x = 2*x := by
  have : ∀ k, rep (fgh 0) k x = x+k := fun k => by
    induction k with | zero => rfl | succ k ih => show rep (fgh 0) k x + 1 = _; omega
  show rep (fgh 0) x x = _; rw [this]; omega
theorem fgh_2 (x : Nat) : fgh 2 x = 2^x*x := by
  have : ∀ k, rep (fgh 1) k x = 2^k*x := fun k => by
    induction k with
    | zero => exact (Nat.one_mul x).symm
    | succ k ih => show fgh 1 (rep (fgh 1) k x) = _; rw [fgh_one,ih,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm 2]
  exact this x
theorem fgh2_pow {x : Nat} (h : 1 ≤ x) : 2^x ≤ fgh 2 x := by rw [fgh_2]; exact Nat.le_mul_of_pos_right _ h
/-- f₃ covers x^(2^x). -/
theorem fgh3_size {x : Nat} (h : 3 ≤ x) : x^(2^x) ≤ fgh 3 x := by
  have a : x^(2^x) ≤ 2^(2^x*x) := by
    rw [Nat.mul_comm,Nat.pow_mul]; exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
  rw [← fgh_2] at a
  exact Nat.le_trans a (Nat.le_trans (fgh2_pow (Nat.le_trans (by omega) (fgh_ge 2 x))) (fgh_two (by omega)))

/-! ### Sizes along reductions -/
namespace Tm
/-- Number of variable occurrences. -/
def lv : Tm → Nat
  | .star | .box => 0
  | .var _ => 1
  | .app f a | .lam f a | .pi f a | .cod f a => f.lv + a.lv
theorem lv_le (t : Tm) : t.lv ≤ t.size := by induction t <;> simp only [lv,size] <;> omega
theorem size_one (t : Tm) : 1 ≤ t.size := by cases t <;> simp only [size] <;> omega
theorem lv_ren (t : Tm) (ρ : Nat → Nat) : (t.ren ρ).lv = t.lv := by
  induction t generalizing ρ with
  | star | box | var => rfl
  | app f a p q | cod f a p q | lam f a p q | pi f a p q => simp only [ren,lv,p,q]
theorem size_ren_add (t : Tm) (ρ : Nat → Nat) (h : ∀ i, ρ i ≤ i+1) : (t.ren ρ).size ≤ t.size + t.lv := by
  have u : ∀ i, upr ρ i ≤ i+1 := fun i => by cases i with | zero => exact Nat.zero_le _ | succ i => exact Nat.succ_le_succ (h i)
  induction t generalizing ρ with
  | star | box => exact Nat.le_refl _
  | var i => have := h i; simp only [ren,size,lv]; omega
  | app f a p q | cod f a p q => have := p ρ h u; have := q ρ h u; simp only [ren,size,lv]; omega
  | lam f a p q | pi f a p q =>
    have := p ρ h u
    have := q (upr ρ) u (fun i => by cases i with | zero => exact Nat.zero_le _ | succ i => exact Nat.succ_le_succ (u i))
    simp only [ren,size,lv]; omega
theorem size_sub_mul (t : Tm) {A : Nat} (hA : 1 ≤ A) (σ : Nat → Tm) (h : ∀ i, (σ i).lv ≤ A ∧ (σ i).size ≤ (i+1)*A) : (t.sub σ).size ≤ t.size*A := by
  have u : ∀ i, (ups σ i).lv ≤ A ∧ (ups σ i).size ≤ (i+1)*A := fun i => by
    cases i with
    | zero => exact ⟨hA,by rw [Nat.one_mul]; exact hA⟩
    | succ i =>
      have a := h i; have b := size_ren_add (σ i) Nat.succ (fun i => Nat.le_refl _)
      simp only [ups,up]; rw [lv_ren,Nat.succ_mul (i+1)]; exact ⟨a.1,by omega⟩
  induction t generalizing σ with
  | star | box => simp only [sub,size]; omega
  | var i => exact (h i).2
  | app f a p q | cod f a p q => have := p σ h u; have := q σ h u; simp only [sub,size,Nat.add_mul]; omega
  | lam f a p q | pi f a p q =>
    have := p σ h u
    have := q (ups σ) u (fun i => by
      cases i with
      | zero => exact ⟨hA,by rw [Nat.one_mul]; exact hA⟩
      | succ i =>
        have a := u i; have b := size_ren_add (ups σ i) Nat.succ (fun i => Nat.le_refl _)
        simp only [ups,up] at *; rw [lv_ren,Nat.succ_mul (i+1)]; exact ⟨a.1,by omega⟩)
    simp only [sub,size,Nat.add_mul]; omega
theorem size_inst (t a : Tm) : (t.inst a).size ≤ t.size*a.size :=
  size_sub_mul t (size_one a) _ fun i => by
    cases i with
    | zero => exact ⟨lv_le a,by rw [Nat.one_mul]; exact Nat.le_refl _⟩
    | succ i => exact ⟨size_one a,by have := Nat.mul_le_mul_left (i+1+1) (size_one a); simp only [push,size]; omega⟩
end Tm
theorem Red.size {t u : Tm} (r : Red t u) : u.size ≤ t.size*t.size := by
  have two : ∀ x y : Nat, x*y ≤ (x+y)*(x+y) := fun x y => Nat.mul_le_mul (by omega) (by omega)
  have c1 : ∀ x x' y : Nat, x' ≤ x*x → x'+y+1 ≤ (x+y+1)*(x+y+1) := fun x x' y h => by
    have : (x+y+1)*(x+y+1) = x*x + x*(y+1) + (y+1)*(x+y+1) := by rw [show x+y+1 = x+(y+1) by omega,Nat.add_mul,Nat.mul_add]
    have := Nat.le_mul_of_pos_right (y+1) (show 0 < x+y+1 by omega); omega
  have c2 : ∀ x y y' : Nat, y' ≤ y*y → x+y'+1 ≤ (x+y+1)*(x+y+1) := fun x y y' h => by
    have := c1 y y' x h; rw [Nat.add_comm y' x,Nat.add_comm y x] at this; exact this
  induction r with
  | beta A t a | cod A t a =>
    refine Nat.le_trans (Tm.size_inst t a) ?_
    simp only [Tm.size]; exact Nat.mul_le_mul (by omega) (by omega)
  | app1 a _ ih | lam1 a _ ih | pi1 a _ ih | cod1 a _ ih => exact c1 _ _ _ ih
  | app2 a _ ih | lam2 a _ ih | pi2 a _ ih | cod2 a _ ih => exact c2 _ _ _ ih
/-- Sizes grow doubly exponentially in the length of the reduction. -/
theorem Reds.size {r t : Tm} (p : Reds r t) {m : Nat} (l : Len r m) : t.size ≤ r.size^(2^m) := by
  induction p generalizing m with
  | refl t => exact Nat.le_trans (Nat.le_of_eq (Nat.pow_one _).symm) (Nat.pow_le_pow_right t.size_one (Nat.one_le_pow _ _ (by decide)))
  | step r _ ih =>
    obtain ⟨k,rfl,l'⟩ := l.red r
    refine Nat.le_trans (ih l') ?_
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.pow_mul,Nat.pow_two]
    exact Nat.pow_le_pow_left r.size _
end FiniteTypes
