-- maxilism | CC BY 4.0
import FTerm

/-! Realizability of the labels of the 473-bit term, which are nested one-tuples. All statements quantify over arbitrary
    candidates, so they hold at every size, equal values included. The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace BBZ.Code
open BBZ.Head
variable {A B S R : Cand} {e : Env} {c x y : Cl} {t p q u v : E} {a b k l m n s : Nat}

/-! ### One-tuples -/
def boxed (A : Cand) : Cand := each fun S : Cand => (A ⇾ S) ⇾ S
def ladder (A : Cand) : Nat → Cand
  | 0 => A
  | i+1 => boxed (ladder A i)

/-- P is closed under `t ↦ λW. W t`, for every body t that ignores W. This is
    stronger than `Has e tupl (Step P)`: the machine tells `C x` and `λW. W x`
    apart, and the label successor `λz W. W (e z)` is of the second form. -/
def Cl1 (P : Nat → Cand) : Prop := ∀ (e : Env) (t : E) (i : Nat),
  (∀ w, Has (w::e) t (P i)) → Has e (.lam (0 ⬝ t)) (P (i+1))
theorem Cl1.step {P : Nat → Cand} (h : Cl1 P) (e : Env) : Has e tupl (Step P) := by
  apply universal; intro i
  apply lam; intro x hx
  exact h _ _ _ fun w => (hx.here _).there w
theorem Cl1.shift {P : Nat → Cand} (h : Cl1 P) (k : Nat) : Cl1 fun i => P (k+i) :=
  fun e t i a => h e t (k+i) a
theorem ladder_cl (A : Cand) : Cl1 (ladder A) := by
  intro e t i h
  apply universal; intro S
  apply lam; intro w hw
  exact ap (hw.here _) (h w)

/-- The crossing lemma. Two towers of tuples peel each other alternately. -/
theorem cross {k : Nat} (h0 : ∀ c, Real c A → Real c (ladder B k ⇾ S)) :
    ∀ n c, Real c (ladder A n) → Real c (ladder B (n+k) ⇾ S) := by
  intro n
  induction n with
  | zero => intro c h; rw [Nat.zero_add]; exact h0 c h
  | succ n ih =>
    intro c h
    rw [show n+1+k = (n+k)+1 by omega]
    rintro s d ⟨x,u,rfl,hx,b⟩
    refine (h.special S) ⟨x,u,rfl,?_,b⟩
    rintro s d ⟨y,v,rfl,hy,b'⟩
    exact (hx.special S) ⟨y,v,rfl,ih y hy,b'⟩

/-- The label n sends z to C^n z, at every type family closed under C. -/
def Lab (n : Nat) : Cand := fun s d =>
  ∃ P : Nat → Cand, Cl1 P ∧ (P 0 ⇾ P n) s d
theorem lab_use (h : Real c (Lab n)) (P : Nat → Cand) (st : Cl1 P) :
    Real c (P 0 ⇾ P n) := fun ⦃_ _⦄ b => h ⟨P,st,b⟩
theorem lab_from (h : Has e t (Lab n)) (P : Nat → Cand) (st : Cl1 P)
    (k : Nat) (hq : Has e q (P k)) : Has e (t ⬝ q) (P (k+n)) :=
  ap (lab_use h (fun j => P (k+j)) (st.shift k)) hq
theorem lab_up (h : Has e t (Lab n)) (hq : Has e q A) : Has e (t ⬝ q) (ladder A n) :=
  ap (lab_use h (ladder A) (ladder_cl A)) hq
theorem lab_more (h : Has e t (Lab n)) (hq : Has e q (ladder A k)) :
    Has e (t ⬝ q) (ladder A (k+n)) := lab_from h (ladder A) (ladder_cl A) k hq

theorem num_lab (h : Has e t (Num n)) : Has e (t ⬝ tupl) (Lab n) := by
  rintro s d ⟨P,st,b⟩
  exact ap (numeral h P) (st.step e) b

/-- A map that is correct on all labels. -/
def FnL (f : Nat → Nat) : Cand := each fun n => Lab n ⇾ Lab (f n)
theorem ident_lab : Has e ident (FnL id) := universal fun _ => identity _

theorem arrow_dom {X Y Z : Cand} (h : Real c (Y ⇾ Z)) (sub : ∀ x, Real x X → Real x Y) :
    Real c (X ⇾ Z) := by
  rintro s d ⟨x,u,rfl,hx,b⟩
  exact h ⟨x,u,rfl,sub x hx,b⟩

/-- Towers are monotone in their base. -/
theorem ladder_mono (h : ∀ c, Real c A → Real c B) : ∀ n c, Real c (ladder A n) → Real c (ladder B n)
  | 0, c, hc => h c hc
  | n+1, c, hc => by
    rintro s d ⟨S,k,u,rfl,hk,b⟩
    exact hc ⟨S,k,u,rfl,arrow_dom hk (ladder_mono h n),b⟩

/-- A label n adds n layers to a tower. -/
theorem lab_shift (h : Real c (Lab n)) (A : Cand) (k : Nat) : Real c (ladder A k ⇾ ladder A (k+n)) := by
  have u := lab_use h (fun j => ladder A (k+j)) ((ladder_cl A).shift k)
  simpa only [Nat.add_zero] using u
/-- A label n is a step of the family i ↦ tower of height n·i. -/
theorem lab_step (h : Real c (Lab n)) (A : Cand) : Real c (Step fun i => ladder A (n*i)) :=
  universal fun i => lab_shift h A (n*i)

/-! ### Order test on labels -/
/-- `C^a F (C^b G)` runs F when a ≤ b. -/
theorem ge_ok (le : a ≤ b) (hp : Has e p (ladder (anyC ⇾ S) a))
    (hq : Has e q (ladder anyC b)) : Has e (p ⬝ q) S := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  refine ap (cross ?_ a _ hp) hq
  rintro c h s d ⟨x,u,rfl,_,b⟩
  exact h ⟨x,u,rfl,trivialC _,b⟩

/-- `C^a F (C^b G)` runs G when b < a. -/
theorem lt_ok (lt : b < a) (hp : Has e p (ladder anyC a))
    (hq : Has e q (ladder (anyC ⇾ S) b)) : Has e (p ⬝ q) S := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt lt
  refine ap (hp.special S) (cross ?_ b _ hq)
  rintro c h s d ⟨x,u,rfl,_,b⟩
  exact h ⟨x,u,rfl,trivialC _,b⟩

/-- `C^a F (C^b G)` with b < a runs G on the remainder `C^(a-b-1)` of F's tower. -/
theorem lt_rem {M : Cand} (lt : b < a) (hp : Has e p (ladder M a))
    (hq : Has e q (ladder (ladder M (a-b-1) ⇾ S) b)) : Has e (p ⬝ q) S := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt lt
  have e1 : b + k + 1 - b - 1 = k := by omega
  rw [e1] at hq
  exact ap (hp.special S) (cross (A:=ladder M k ⇾ S) (B:=M) (k:=k) (fun _ h => h) b _ hq)

end BBZ.Code
