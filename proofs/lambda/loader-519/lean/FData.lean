-- maxilism | CC BY 4.0
import FTerm

/-! Realizability of the labels of the 519-bit term, which are nested one-tuples. All statements quantify over arbitrary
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

theorem tupl_ok (A : Cand) : Has e tupl (A ⇾ boxed A) := by
  apply lam; intro x hx
  apply universal; intro S
  apply lam; intro w hw
  exact ap (hw.here _) ((hx.here _).there _)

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
def FnL (f : Nat → Nat) : Cand := each fun n => Lab n ⇾ Lab (f n)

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

theorem ident_lab : Has e ident (FnL id) := universal fun _ => identity _
/-- The identity is the label 0. -/
theorem ident_zero : Has e ident (Lab 0) := by
  rintro s d ⟨P,_,b⟩
  exact identity (P 0) b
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

/-! ### Equality test on labels
`C^x I (C^a z) K₁ K₂`, where z is any label ≥ 1, runs K₂ when a = x and K₁ otherwise. -/
variable {z : Nat}
theorem lab_arg (pos : 1 ≤ z) (h : Real c (Lab z)) (A R : Cand) :
    Real c (A ⇾ (anyC ⇾ R) ⇾ R) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' pos
  rintro s d ⟨x,u,rfl,hx,y,v,rfl,hy,b⟩
  have r := (lab_use h (ladder A) (ladder_cl A))
  have k : (boxed (ladder A n)) (y::v) d :=
    ⟨R,y,v,rfl,fun ⦃_ _⦄ ⟨w,t,e,_,b'⟩ => hy ⟨w,t,e,trivialC _,b'⟩,b⟩
  exact r ⟨x,_,rfl,hx,k⟩

theorem equal_ok {w : E} (pos : 1 ≤ z) (hw : Has e w (Lab z))
    (hp : Has e p (Lab n)) (hq : Has e q (Lab n)) (hv : Has e v (anyC ⇾ R)) :
    Has e (p ⬝ ident ⬝ (q ⬝ w) ⬝ u ⬝ v) R := by
  let S : Cand := anyC ⇾ (anyC ⇾ R) ⇾ R
  have h := ap (cross (S:=S) (k:=0) (fun _ h => h) n _ (lab_up hp (identity S)))
    (lab_up hq (lab_arg pos hw anyC R))
  exact ap (ap h (trivialC _)) hv

theorem below_ok {w : E} (lt : a < b) (hp : Has e p (Lab a)) (hq : Has e q (Lab b))
    (hu : Has e u (anyC ⇾ anyC ⇾ R)) : Has e (p ⬝ ident ⬝ (q ⬝ w) ⬝ u ⬝ v) R := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt lt
  let S : Cand := (anyC ⇾ anyC ⇾ R) ⇾ anyC ⇾ R
  have hi : Has e ident (ladder anyC (k+1) ⇾ S) := by
    apply lam
    rintro c h s d ⟨x,u,rfl,hx,b⟩
    refine ((h.special (anyC ⇾ R)).here _) ⟨x,u,rfl,?_,b⟩
    rintro s d ⟨y,v,rfl,_,b'⟩
    exact hx ⟨y,v,rfl,trivialC _,b'⟩
  have h := ap (cross (S:=S) (k:=k+1) (fun _ h => h) a _ (lab_up hp hi))
    (lab_up (A:=anyC) (q:=w) hq (trivialC _))
  exact ap (ap h hu) (trivialC _)

theorem above_ok {w : E} (lt : b < a) (pos : 1 ≤ z) (hw : Has e w (Lab z))
    (hp : Has e p (Lab a)) (hq : Has e q (Lab b))
    (hu : Has e u (anyC ⇾ anyC ⇾ R)) : Has e (p ⬝ ident ⬝ (q ⬝ w) ⬝ u ⬝ v) R := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt lt
  let S : Cand := (anyC ⇾ anyC ⇾ R) ⇾ anyC ⇾ R
  have hz : Has e w (ladder anyC k ⇾ S) := by
    have g : 1 ≤ z := pos
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' g
    rintro s d ⟨x,t,rfl,hx,y,t',rfl,hy,b⟩
    have r := lab_use hw (ladder (ladder anyC k)) (ladder_cl _)
    refine r ⟨x,_,rfl,hx,anyC ⇾ R,y,t',rfl,?_,b⟩
    rintro s d ⟨y',v,rfl,_,b'⟩
    exact hy ⟨y',v,rfl,trivialC _,b'⟩
  have h := ap ((lab_up (A:=anyC) (q:=ident) hp (trivialC _)).special S)
    (cross (S:=S) (k:=k) (fun _ h => h) b _ (lab_up hq hz))
  exact ap (ap h hu) (trivialC _)

/-! ### The fused test of the term
`C^x I (C^y s) K₁ (C^l B) I`, with K₁ = λP Q q. q. When x = y and l < s it runs B
on two junk values and then the accumulator; otherwise it returns the accumulator.
s and l may be any labels, 0 included. -/

theorem keep_ok (X : Cand) : Has e keepTerm (anyC ⇾ anyC ⇾ X ⇾ X) :=
  lam fun _ _ => lam fun _ _ => lam fun _ h => h.here _

/-- Both candidates at once. -/
def both (X Y : Cand) : Cand := each fun b : Bool => cond b X Y
theorem both_intro {X Y : Cand} (hx : Real c X) (hy : Real c Y) : Real c (both X Y) := by
  apply universal; intro b; cases b
  · exact hy
  · exact hx

/-- What K₁ must do: drop two values and return the third, or drop two and
    apply the third to the accumulator. -/
def KB (A : Cand) : Cand := both (anyC ⇾ anyC ⇾ A ⇾ A) (anyC ⇾ anyC ⇾ (A ⇾ A) ⇾ A ⇾ A)
/-- The stack K₁, junk, I, accumulator. -/
def TK (A : Cand) : Cand := KB A ⇾ anyC ⇾ (A ⇾ A) ⇾ A ⇾ A
def MI (A : Cand) : Cand := KB A ⇾ KB A

theorem keep_kb (A : Cand) : Has e keepTerm (KB A) := both_intro (keep_ok A) (keep_ok (A ⇾ A))

theorem mi_tk {A : Cand} (h : Real c (MI A)) : Real c (TK A) := by
  rintro s d ⟨k,u,rfl,hk,x1,u1,rfl,h1,x2,u2,rfl,_,b⟩
  exact h ⟨k,_,rfl,hk,true,x1,_,rfl,h1,x2,u2,rfl,trivialC _,b⟩

/-- Every tower over the identity drops K₁'s arguments and returns the accumulator. -/
theorem tower_tk {A : Cand} : ∀ n (c : Cl), Real c (ladder (MI A) n) → Real c (TK A)
  | 0, _, h => mi_tk h
  | n+1, _, h => by
    rintro s d ⟨k,u,rfl,hk,b⟩
    have k2 : Real k (anyC ⇾ anyC ⇾ (A ⇾ A) ⇾ A ⇾ A) := hk.special false
    refine (h.special (anyC ⇾ (A ⇾ A) ⇾ A ⇾ A)) ⟨k,u,rfl,?_,b⟩
    rintro s' d' ⟨P,v,rfl,_,b'⟩
    exact k2 ⟨P,v,rfl,trivialC _,b'⟩

theorem tk_cl (A : Cand) : Cl1 fun _ => TK A := by
  intro e t i _
  show Has e (.lam (0 ⬝ t)) (TK A)
  apply lam; intro k hk
  have k2 : Has (k::e) 0 (anyC ⇾ anyC ⇾ (A ⇾ A) ⇾ A ⇾ A) := (hk.special false).here _
  exact ap k2 (trivialC _)

theorem arrow_dom {X Y Z : Cand} (h : Real c (Y ⇾ Z)) (sub : ∀ x, Real x X → Real x Y) :
    Real c (X ⇾ Z) := by
  rintro s d ⟨x,u,rfl,hx,b⟩
  exact h ⟨x,u,rfl,sub x hx,b⟩

/-- `C^a F (C^b G)` with b < a runs G on the remainder `C^(a-b-1)` of F's tower. -/
theorem lt_rem {M : Cand} (lt : b < a) (hp : Has e p (ladder M a))
    (hq : Has e q (ladder (ladder M (a-b-1) ⇾ S) b)) : Has e (p ⬝ q) S := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt lt
  have e1 : b + k + 1 - b - 1 = k := by omega
  rw [e1] at hq
  exact ap (hp.special S) (cross (A:=ladder M k ⇾ S) (B:=M) (k:=k) (fun _ h => h) b _ hq)

/-- The first comparison with equal values hands over s. -/
theorem fused_eq {w : E} (hp : Has e p (Lab n)) (hq : Has e q (Lab n)) (hw : Has e w (Lab z)) :
    Has e (p ⬝ ident ⬝ (q ⬝ w)) (Lab z) :=
  ap (cross (S:=Lab z) (k:=0) (fun _ h => h) n _ (lab_up hp (identity (Lab z)))) (lab_up hq hw)

theorem fused_hit {w u h : E} {L : Nat} (hp : Has e p (Lab n)) (hq : Has e q (Lab n))
    (hw : Has e w (Lab z)) (hu : Has e u (Lab L)) (lt : L < z)
    (hh : Has e h (anyC ⇾ anyC ⇾ S)) :
    Has e (p ⬝ ident ⬝ (q ⬝ w) ⬝ keepTerm ⬝ (u ⬝ h) ⬝ ident) S :=
  ap (lt_ok lt (lab_up (fused_eq hp hq hw) (trivialC _)) (lab_up hu hh)) (trivialC _)

theorem fused_keep {w u h : E} {L X Y : Nat} (hp : Has e p (Lab X)) (hq : Has e q (Lab Y))
    (hw : Has e w (Lab z)) (hu : Has e u (Lab L)) (no : X ≠ Y ∨ z ≤ L) :
    Has e (p ⬝ ident ⬝ (q ⬝ w) ⬝ keepTerm ⬝ (u ⬝ h) ⬝ ident) (A ⇾ A) := by
  rcases Nat.lt_trichotomy X Y with lt|eq|gt
  · exact ap (below_ok lt hp hq (keep_ok (A ⇾ A))) (identity A)
  · subst eq
    have le : z ≤ L := no.resolve_left (fun k => k rfl)
    exact ap (ge_ok le (lab_up (fused_eq hp hq hw) (keep_ok A)) (lab_up hu (trivialC _)))
      (trivialC _)
  · have hs : Has e w (ladder (MI A) (X-Y-1) ⇾ TK A) :=
      arrow_dom (lab_use hw (fun _ => TK A) (tk_cl A)) (tower_tk _)
    have t : Has e (p ⬝ ident ⬝ (q ⬝ w)) (TK A) :=
      lt_rem gt (lab_up hp (identity (KB A))) (lab_up hq hs)
    exact ap (ap (ap t (keep_kb A)) (trivialC _)) (identity A)

end BBZ.Code
