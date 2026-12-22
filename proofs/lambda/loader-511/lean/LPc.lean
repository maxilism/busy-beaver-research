-- maxilism | CC BY 4.0
import LPb

/-! The size of `accumulate`: codes of small terms, contexts and entries are below iterates of f₂.
    The proof method these files serve is hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace Loader
open FiniteTypes

/-- The k-th iterate of f₂ at Y. -/
def tw (Y k : Nat) : Nat := rep (fgh 2) k Y
theorem tw_succ (Y k : Nat) : tw Y (k+1) = fgh 2 (tw Y k) := rfl
theorem tw_mono (Y : Nat) {k k' : Nat} (l : k ≤ k') : tw Y k ≤ tw Y k' := rep_le 2 l Y
theorem f2_dbl {y : Nat} (h : 2 ≤ y) : 2*y+1 ≤ fgh 2 y := by
  rw [fgh_2]
  have := Nat.mul_le_mul_right y (Nat.le_trans (by decide : 4 ≤ 2^2) (Nat.pow_le_pow_right (by decide) h)); omega
theorem tw_ge {Y : Nat} (h : 2 ≤ Y) (k : Nat) : Y+k ≤ tw Y k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [tw_succ]; have := f2_dbl (y:=tw Y k) (by omega); omega
theorem pair_tw {Y k a b : Nat} (h : 2 ≤ Y) (ha : a ≤ tw Y k) (hb : b ≤ tw Y k) : pair a b ≤ tw Y (k+2) := by
  have g := f2_dbl (y:=tw Y k) (Nat.le_trans (by omega) (tw_ge h k))
  rw [tw_succ,tw_succ,fgh_2 (fgh 2 (tw Y k)),Nat.mul_comm]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
theorem enc_tw {Y : Nat} (h : 20 ≤ Y) (t : Tm) : enc t ≤ tw Y (4*t.size) := by
  have two : ∀ {tag k k' a b : Nat}, tag ≤ 2 → a ≤ tw Y (4*k) → b ≤ tw Y (4*k') → pair tag (pair a b) ≤ tw Y (4*(k+k'+1)) := fun {tag k k' a b} ht ha hb => by
    have p := pair_tw (Y:=Y) (k:=4*k+4*k') (by omega) (Nat.le_trans ha (tw_mono Y (by omega))) (Nat.le_trans hb (tw_mono Y (by omega)))
    have q := pair_tw (Y:=Y) (a:=tag) (by omega) (Nat.le_trans (by omega) (tw_ge (by omega) _)) p
    exact Nat.le_trans q (tw_mono Y (by omega))
  induction t with
  | star | box => exact Nat.le_trans (by simp only [enc]; omega) (tw_ge (by omega) _)
  | var i => exact Nat.le_trans (by simp only [enc,Tm.size]; omega) (tw_ge (by omega) _)
  | app a b p q | lam a b p q | pi a b p q => exact two (by decide) p q
  | cod => exact Nat.zero_le _
theorem encs_tw {Y s : Nat} (h : 20 ≤ Y) (Γ : List Tm) (g : ∀ A ∈ Γ, A.size ≤ s) : encs Γ ≤ tw Y (4*s+2*Γ.length) := by
  induction Γ with
  | nil => exact Nat.zero_le _
  | cons A Γ ih =>
    have a := Nat.le_trans (enc_tw h A) (tw_mono Y (show 4*A.size ≤ 4*s+2*Γ.length by have := g A (.head _); omega))
    exact Nat.le_trans (pair_tw (by omega) a (ih fun A m => g A (.tail _ m))) (tw_mono Y (by simp only [List.length_cons]; omega))
theorem push_tw {Y k : Nat} (h : 2 ≤ Y) (l : List St) (g : ∀ e ∈ l, ent e ≤ tw Y k) {acc : Nat} (ha : acc ≤ tw Y k) : push l acc ≤ tw Y (k+2*l.length) := by
  induction l with
  | nil => exact ha
  | cons e l ih =>
    exact Nat.le_trans (pair_tw h (Nat.le_trans (g e (.head _)) (tw_mono Y (by omega))) (ih fun e m => g e (.tail _ m))) (tw_mono Y (by simp only [List.length_cons]; omega))
theorem Rcd.short {c : Nat} {Γ : List Tm} {t T : Tm} (p : Rcd c Γ t T) : Γ.length ≤ c := by
  induction p <;> (try simp only [List.length_cons,List.length_nil] at *) <;> omega
/-- An entry whose terms have size at most s. -/
theorem ent_tw {Y s c : Nat} (h : 20 ≤ Y) {e : St} (g : Good c e) (x : e.xx ≤ Y)
    (size : ∀ c' Γ t T, c' ≤ c → Rcd c' Γ t T → t.size ≤ s ∧ T.size ≤ s ∧ ∀ A ∈ Γ, A.size ≤ s) : ent e ≤ tw Y (4*s+2*c+6) := by
  obtain ⟨c',Γ,t,T,l,p,h1,h2,h3⟩ := g
  obtain ⟨z1,z2,z3⟩ := size c' Γ t T l p
  have := p.short
  unfold ent; rw [h1,h2,h3]
  have Y2 : 2 ≤ Y := by omega
  have a1 := pair_tw Y2 (Nat.le_trans (Nat.le_trans x (Nat.le_add_right _ _)) (tw_ge Y2 (4*s+2*c))) (Nat.le_trans (encs_tw h Γ z3) (tw_mono Y (show 4*s+2*Γ.length ≤ 4*s+2*c by omega)))
  have a2 := pair_tw Y2 (Nat.le_trans (enc_tw h T) (tw_mono Y (show 4*T.size ≤ 4*s+2*c+2 by omega))) a1
  exact pair_tw Y2 (Nat.le_trans (enc_tw h t) (tw_mono Y (show 4*t.size ≤ 4*s+2*c+2+2 by omega))) a2

/-- One call of Derive. If all judgements with at most 5^(n+1) rules have size ≤ s, and the terms that must be
    normalized for them have bounded reductions, then Derive (n), started with `accumulate` = acc, returns a
    number below f₄(n+s+acc+20). -/
theorem derive_ok {n s acc : Nat}
    (size : ∀ c Γ t T, c ≤ 5^(n+1) → Rcd c Γ t T → t.size ≤ s ∧ T.size ≤ s ∧ ∀ A ∈ Γ, A.size ≤ s)
    (len : ∀ c c' Γ t u A B, c+c'+1 ≤ 5^(n+1) → Rcd c Γ t (.pi A B) → Rcd c' Γ u A → ∃ m, Len (.app t u) m ∧ Len (B.inst u) m) :
    ∃ f a, derive f acc n = some a ∧ a ≤ fgh 4 (n+s+acc+20) := by
  have le35 : 3^(n+1) ≤ 5^(n+1) := Nat.pow_le_pow_left (by decide) _
  obtain ⟨l,g,a,b⟩ := derive_rows (n:=n) (fun c c' Γ t u A B h => len c c' Γ t u A B (by omega))
  obtain ⟨f0,g⟩ := g acc
  refine ⟨f0,_,g f0 (Nat.le_refl _),?_⟩
  obtain ⟨w,ew⟩ : ∃ w, w = n+s+acc+20 := ⟨_,rfl⟩
  rw [← ew]
  have w20 : 20 ≤ w := by omega
  have P := push_tw (Y:=w) (k:=4*s+2*3^(n+1)+6) (by omega) l
    (fun e m => ent_tw w20 (b e m).1 (by have := (b e m).2; omega) (fun c' Γ t T h => size c' Γ t T (by omega)))
    (acc:=acc) (Nat.le_trans (by omega) (tw_ge (by omega) _))
  -- the number of iterations is below f₃(w)
  have K : 4*s+2*3^(n+1)+6+2*l.length ≤ fgh 3 w := by
    have c1 : 4*w ≤ fgh 2 w := by
      rw [fgh_2]; exact Nat.mul_le_mul_right w (Nat.le_trans (by decide : 4 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega)))
    have c2 : 2^(4*w) ≤ fgh 3 w :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) c1) (Nat.le_trans (fgh2_pow (Nat.le_trans (by omega) c1)) (fgh_two (by omega)))
    have c3 : 3^(n+1) ≤ 2^(2*(n+1)) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    have c4 : 3^n ≤ 3^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have c5 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2*(n+1) ≤ 2*w by omega)
    have c6 : 2*w < 2^(2*w) := Nat.lt_two_pow_self
    have c7 : 2^(4*w) = 2^(2*w)*2^(2*w) := by rw [← Nat.pow_add]; congr 1; omega
    have c8 := Nat.mul_le_mul_right (2^(2*w)) (show 8 ≤ 2^(2*w) by omega)
    omega
  refine Nat.le_trans P (Nat.le_trans (tw_mono w K) (Nat.le_trans (?_ : _ ≤ rep (fgh 2) (fgh 3 w) (fgh 3 w)) (fgh_two (j:=3) (by omega))))
  have mono : ∀ (k : Nat) {x y : Nat}, x ≤ y → rep (fgh 2) k x ≤ rep (fgh 2) k y := fun k => by
    induction k with
    | zero => exact fun h => h
    | succ k ih => exact fun h => fgh_mono 2 (ih h)
  exact mono _ (fgh_ge 3 w)
end Loader
