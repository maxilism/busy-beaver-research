-- maxilism | CC BY 4.0
import TCon
import Raw

/-! The elements on which type constructors are interpreted are tagged raw terms, coded by numbers. code false t is the
    term t, code true q is q as a type code. A number that is no code stands in no relation, so all leaves below hold
    for all numbers. Head expansion of applications needs this case. The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Tm

def pr (x y : Nat) : Nat := (x+y)*(x+y)+x
theorem pr_inj {x y x' y' : Nat} (e : pr x y = pr x' y') : x = x' ∧ y = y' := by
  unfold pr at e
  have key : ∀ {a b c d : Nat}, a ≤ c → b ≤ d → c < d → a*0+b*b ≥ 0 → c*c + 2*c < d*d := by
    intro a b c d _ _ h _
    have h1 : c+1 ≤ d := h
    have h2 := Nat.mul_le_mul h1 h1
    have h3 : (c+1)*(c+1) = c*c+2*c+1 := by rw [Nat.add_mul,Nat.mul_add]; omega
    omega
  have s : x+y = x'+y' := by
    rcases Nat.lt_trichotomy (x+y) (x'+y') with h|h|h
    · have := key (a:=0) (b:=0) (Nat.zero_le _) (Nat.zero_le _) h (Nat.zero_le _); omega
    · exact h
    · have := key (a:=0) (b:=0) (Nat.zero_le _) (Nat.zero_le _) h (Nat.zero_le _); omega
  rw [s] at e; omega
def cd : Tm → Nat
  | .star => 0
  | .box => 1
  | .var i => 7*i+2
  | .app f a => 7*pr (cd f) (cd a)+3
  | .lam f a => 7*pr (cd f) (cd a)+4
  | .pi f a => 7*pr (cd f) (cd a)+5
  | .cod f a => 7*pr (cd f) (cd a)+6
theorem cd_inj {t u : Tm} (e : cd t = cd u) : t = u := by
  induction t generalizing u with
  | star => cases u <;> simp only [cd] at e <;> first | rfl | omega
  | box => cases u <;> simp only [cd] at e <;> first | rfl | omega
  | var i => cases u <;> simp only [cd] at e <;> first | (congr 1; omega) | omega
  | app f a p q =>
    cases u with
    | app g b => simp only [cd] at e; obtain ⟨h,h'⟩ := pr_inj (show pr (cd f) (cd a) = pr (cd g) (cd b) by omega); rw [p h,q h']
    | _ => simp only [cd] at e; omega
  | lam f a p q =>
    cases u with
    | lam g b => simp only [cd] at e; obtain ⟨h,h'⟩ := pr_inj (show pr (cd f) (cd a) = pr (cd g) (cd b) by omega); rw [p h,q h']
    | _ => simp only [cd] at e; omega
  | pi f a p q =>
    cases u with
    | pi g b => simp only [cd] at e; obtain ⟨h,h'⟩ := pr_inj (show pr (cd f) (cd a) = pr (cd g) (cd b) by omega); rw [p h,q h']
    | _ => simp only [cd] at e; omega
  | cod f a p q =>
    cases u with
    | cod g b => simp only [cd] at e; obtain ⟨h,h'⟩ := pr_inj (show pr (cd f) (cd a) = pr (cd g) (cd b) by omega); rw [p h,q h']
    | _ => simp only [cd] at e; omega
def code (b : Bool) (t : Tm) : Nat := 2*cd t + (if b then 1 else 0)
theorem code_inj {b c : Bool} {t u : Tm} (e : code b t = code c u) : b = c ∧ t = u := by
  unfold code at e
  have : b = c := by cases b <;> cases c <;> simp at e <;> first | rfl | omega
  subst this
  exact ⟨rfl,cd_inj (by omega)⟩
/-- The term of a code. -/
noncomputable def tm (z : Nat) : Tm := open Classical in if h : ∃ t b, z = code b t then h.choose else .var 0
@[simp] theorem tm_code (b : Bool) (t : Tm) : tm (code b t) = t := by
  have h : ∃ t' b', code b t = code b' t' := ⟨t,b,rfl⟩
  unfold tm; rw [dite_eq_left h]
  obtain ⟨c,e⟩ := h.choose_spec
  exact (code_inj e).2.symm

/-- The relations of the interpretation, for raw terms. -/
def sys : Sys where
  len z m := ∃ b t, z = code b t ∧ Len t m
  act q z a w := match q with
    | false => ∃ b t u, z = code b t ∧ a = code false u ∧ w = code b (if b then .cod t u else .app t u)
    | true => ∃ t, z = code false t ∧ w = code true t
  nt z m := ∃ b t, z = code b t ∧ Ne t ∧ Len t m
  hd z z' m := ∃ b t t', z = code b t ∧ z' = code b t' ∧ Hd m m t t'

theorem lt_two (m : Nat) : m+1 ≤ 2^m := Nat.lt_two_pow_self
/-- A bound for sums of lengths, of the kind that the calculus can name. -/
def up2 (m m' : Nat) : Nat := 2^(max m m'+3)
theorem up2_ge (m m' : Nat) : 2*m+2*m'+4 ≤ up2 m m' := by
  have := lt_two (max m m'); unfold up2; rw [Nat.pow_add]; omega
theorem sys_len_mono {z m k : Nat} (p : sys.len z m) (l : m ≤ k) : sys.len z k := by
  obtain ⟨b,t,e,p⟩ := p; exact ⟨b,t,e,p.mono l⟩
theorem nt_len {z m : Nat} (p : sys.nt z m) : sys.len z m := by
  obtain ⟨b,t,e,_,p⟩ := p; exact ⟨b,t,e,p⟩
theorem hd_len {z z' m m' : Nat} (p : sys.hd z z' m) (q : sys.len z' m') : sys.len z (up2 m m') := by
  obtain ⟨b,t,t',rfl,rfl,h⟩ := p
  obtain ⟨c,u,e,l⟩ := q
  obtain ⟨rfl,rfl⟩ := code_inj e
  exact ⟨b,t,rfl,(h.len l).mono (by have := up2_ge m m'; omega)⟩
theorem hd_mono {z z' m k : Nat} (p : sys.hd z z' m) (l : m ≤ k) : sys.hd z z' k := by
  obtain ⟨b,t,t',e,e',h⟩ := p; exact ⟨b,t,t',e,e',h.mono l l⟩
theorem nt_act {q : Bool} {z a w m m' : Nat} (p : sys.nt z m) (l : sys.len a m') (h : sys.act q z a w) : sys.nt w (up2 m m') := by
  have big := up2_ge m m'
  obtain ⟨b,t,rfl,ne,lt⟩ := p
  cases q with
  | true =>
    obtain ⟨t',e,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := code_inj e
    exact ⟨_,_,rfl,ne,lt.mono (by omega)⟩
  | false =>
    obtain ⟨b',t',u,e,rfl,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := code_inj e
    obtain ⟨c,u',e',lu⟩ := l
    obtain ⟨_,rfl⟩ := code_inj e'
    cases b with
    | false => exact ⟨_,_,rfl,.app _ ne,(ne.len_app lt lu).mono (by omega)⟩
    | true => exact ⟨_,_,rfl,.cod _ ne,(ne.len_cod lt lu).mono (by omega)⟩
theorem pr_le {x y m : Nat} (hx : x ≤ m) (hy : y ≤ m) : pr x y ≤ 4*(m*m)+m := by
  have h : (x+y)*(x+y) ≤ (2*m)*(2*m) := Nat.mul_le_mul (by omega) (by omega)
  have e : (2*m)*(2*m) = 4*(m*m) := by rw [Nat.mul_mul_mul_comm]
  unfold pr; omega
theorem sq_le_exp (m : Nat) : 64*((m+1)*(m+1)) ≤ 2^(2^(m+3)) := by
  have a := lt_two m
  have b : 8*(m+1) ≤ 2^(m+3) := by rw [Nat.pow_add]; omega
  refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide) b)
  have c : (m+1)*(m+1) ≤ 2^m*2^m := Nat.mul_le_mul a a
  have d : 2^(8*(m+1)) = 2^(m+m)*2^(6*m+8) := by rw [← Nat.pow_add]; congr 1; omega
  have e : (64:Nat) ≤ 2^(6*m+8) := Nat.le_trans (by decide : 64 ≤ 2^8) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [d,Nat.pow_add,Nat.mul_comm]
  exact Nat.mul_le_mul c e
/-- The code of a node is bounded by the codes of its parts. -/
theorem node_le {x y b k m : Nat} (hx : x ≤ m) (hy : y ≤ m) (hb : b ≤ 1) (hk : k ≤ 6) :
    2*(7*pr x y+k)+b ≤ 2^(2^(m+3)) := by
  have h := pr_le hx hy
  have e : (m+1)*(m+1) = m*m+2*m+1 := by rw [Nat.add_mul,Nat.mul_add]; omega
  have := sq_le_exp m
  omega
theorem cd_le_code (b : Bool) (t : Tm) : cd t ≤ code b t := by unfold code; omega
theorem hd_act {q : Bool} {z z' a w m : Nat} (p : sys.hd z z' m) (h : sys.act q z a w) :
    ∃ w', w' ≤ 2^(2^(max z' a+3)) ∧ sys.act q z' a w' ∧ sys.hd w w' m := by
  obtain ⟨b,t,t',rfl,rfl,hd⟩ := p
  cases q with
  | true =>
    obtain ⟨u,e,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := code_inj e
    refine ⟨code true t',?_,⟨t',rfl,rfl⟩,⟨true,_,_,rfl,rfl,hd⟩⟩
    have := cd_le_code false t'
    have h := lt_two (max (code false t') a+3); have h' := lt_two (2^(max (code false t') a+3))
    unfold code at *; simp only [Bool.false_eq_true,ite_true,ite_false] at *; omega
  | false =>
    obtain ⟨b',s,u,e,rfl,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := code_inj e
    have h1 := cd_le_code b t'; have h2 := cd_le_code false u
    cases b with
    | false => exact ⟨code false (.app t' u),node_le (k:=3) (b:=0) (by omega) (by omega) (by omega) (by omega),⟨false,t',u,rfl,rfl,rfl⟩,⟨_,_,_,rfl,rfl,.app1 _ hd⟩⟩
    | true => exact ⟨code true (.cod t' u),node_le (k:=6) (b:=1) (by omega) (by omega) (by omega) (by omega),⟨true,t',u,rfl,rfl,rfl⟩,⟨_,_,_,rfl,rfl,.cod1 _ hd⟩⟩

/-! ### Codes of substituted terms -/
theorem size_pos (t : Tm) : 1 ≤ t.size := by cases t <;> simp only [size] <;> omega
theorem size_le_cd (t : Tm) : t.size ≤ cd t + 1 := by
  have h : ∀ x y, x+y ≤ pr x y + 0 := fun x y => by
    unfold pr
    rcases Nat.eq_zero_or_pos (x+y) with e|e
    · omega
    · have := Nat.le_mul_of_pos_left (x+y) e; omega
  induction t with
  | star | box | var => simp only [size,cd]; omega
  | app f a p q | lam f a p q | pi f a p q | cod f a p q =>
    have := h (cd f) (cd a); simp only [size,cd]; omega
theorem size_ren (t : Tm) (ρ : Nat → Nat) (k : Nat) (h : ∀ i, ρ i + 1 ≤ k*(i+1)) (hk : 1 ≤ k) : (t.ren ρ).size ≤ k*t.size := by
  induction t generalizing ρ with
  | star | box => simp only [ren,size]; omega
  | var i => exact h i
  | app f a p q | cod f a p q => have := p ρ h; have := q ρ h; simp only [ren,size,Nat.mul_add]; omega
  | lam f a p q | pi f a p q =>
    have := p ρ h
    have := q (upr ρ) (fun i => by
      cases i with
      | zero => simp only [upr]; omega
      | succ i => have := h i; simp only [upr]; rw [Nat.mul_add k (i+1)]; omega)
    simp only [ren,size,Nat.mul_add]; omega
theorem size_sub (r : Tm) (σ : Nat → Tm) (s : Nat) (h1 : 1 ≤ s) (h : ∀ i, (σ i).size ≤ s*(i+1)) : (r.sub σ).size ≤ s*4^r.size := by
  have pw : ∀ a b : Nat, 4^a + 2*4^b + 1 ≤ 4^(a+b+1) := by
    intro a b
    have ha : 1 ≤ 4^a := Nat.one_le_pow _ _ (by decide)
    have hb : 1 ≤ 4^b := Nat.one_le_pow _ _ (by decide)
    have e : 4^(a+b+1) = 4*(4^a*4^b) := by rw [Nat.pow_succ,Nat.pow_add,Nat.mul_comm]
    have h1 : 4^a ≤ 4^a*4^b := Nat.le_mul_of_pos_right _ hb
    have h2 : 4^b ≤ 4^a*4^b := Nat.le_mul_of_pos_left _ ha
    omega
  induction r generalizing σ s with
  | star | box => simp only [sub,size]; omega
  | var i =>
    refine Nat.le_trans (h i) (Nat.mul_le_mul_left s ?_)
    have : i+1 ≤ 2^(i+1) := Nat.le_of_lt Nat.lt_two_pow_self
    exact Nat.le_trans this (Nat.pow_le_pow_left (by decide) _)
  | app f a p q | cod f a p q =>
    have a1 := p σ s h1 h; have a2 := q σ s h1 h
    have := Nat.mul_le_mul_left s (pw f.size a.size)
    simp only [sub,size]; simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm s 2] at this; omega
  | lam f a p q | pi f a p q =>
    have a1 := p σ s h1 h
    have a2 := q (ups σ) (2*s) (by omega) (fun i => by
      cases i with
      | zero => simp only [ups,size]; omega
      | succ i =>
        have b := size_ren (σ i) Nat.succ 2 (fun i => by omega) (by omega)
        have c := h i
        have e : 2*s*(i+1+1) = 2*(s*(i+1))+2*s := by rw [Nat.mul_succ (2*s),Nat.mul_assoc]
        simp only [ups,up]; omega)
    have := Nat.mul_le_mul_left s (pw f.size a.size)
    simp only [sub,size]; simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm s 2,Nat.mul_assoc] at *; omega
theorem cd_le (t : Tm) : cd t ≤ 2^(2^(t.size+3)) := by
  have h : ∀ x y a b : Nat, 1 ≤ a → 1 ≤ b → x ≤ 2^(2^(a+3)) → y ≤ 2^(2^(b+3)) → 7*pr x y+6 ≤ 2^(2^(a+b+1+3)) := by
    intro x y a b ha hb hx hy
    have m1 : 2^(2^(a+3)) ≤ 2^(2^(a+b+2)) := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    have m2 : 2^(2^(b+3)) ≤ 2^(2^(a+b+2)) := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    have p := pr_le (Nat.le_trans hx m1) (Nat.le_trans hy m2)
    have e : 2^(2^(a+b+1+3)) = 2^(2^(a+b+2))*2^(2^(a+b+2))*(2^(2^(a+b+2))*2^(2^(a+b+2))) := by
      rw [← Nat.pow_add,← Nat.pow_add]; congr 1; rw [show a+b+1+3 = a+b+2+2 by omega,Nat.pow_add]; omega
    have big : 2^(2^4) ≤ 2^(2^(a+b+2)) := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (show 4 ≤ a+b+2 by omega))
    rw [e]
    generalize 2^(2^(a+b+2)) = N at *
    have q1 : N ≤ N*N := Nat.le_mul_of_pos_left _ (by omega)
    have q2 : 36*(N*N) ≤ N*N*(N*N) := by rw [Nat.mul_comm 36]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  induction t with
  | star | box => exact Nat.le_trans (by simp only [cd]; omega) (Nat.one_le_pow _ _ (by decide))
  | var i =>
    have a := lt_two i
    have b : 8*(i+1) ≤ 2^(i+3) := by rw [Nat.pow_add]; omega
    have c := lt_two (2^(i+3))
    refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by simp only [size]; omega : i+3 ≤ _)))
    simp only [cd]; omega
  | app f a p q | lam f a p q | pi f a p q | cod f a p q =>
    have := h _ _ _ _ (size_pos f) (size_pos a) p q; simp only [cd,size]; omega
/-- The value of a list of numbers as a substitution. Later variables move down. -/
noncomputable def asg : List Nat → Nat → Tm
  | [] => .var
  | z::vs => push (tm z) (asg vs)
theorem size_asg (vs : List Nat) (m : Nat) (h : ∀ z ∈ vs, z ≤ m) (i : Nat) : (asg vs i).size ≤ (m+1)*(i+1) := by
  have t : ∀ z, (tm z).size ≤ z+1 := by
    intro z
    unfold tm
    split
    · rename_i h
      obtain ⟨b,e⟩ := h.choose_spec
      have := size_le_cd h.choose; have := cd_le_code b h.choose; omega
    · simp only [size]; omega
  induction vs generalizing i with
  | nil => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  | cons z vs ih =>
    cases i with
    | zero => have := h z (.head _); have := t z; simp only [asg,push]; omega
    | succ i => exact Nat.le_trans (ih (fun z m => h z (.tail _ m)) i) (Nat.mul_le_mul_left _ (by omega))
/-- The bound for the code of a substituted term: three exponentials over the largest value. -/
theorem code_sub_le (b : Bool) (r : Tm) (vs : List Nat) (m : Nat) (h : ∀ z ∈ vs, z ≤ m) :
    code b (r.sub (asg vs)) ≤ 2^(2^(2^(m+(2*r.size+3)))) := by
  have a := size_sub r (asg vs) (m+1) (by omega) (size_asg vs m h)
  have c := cd_le (r.sub (asg vs))
  have d : (m+1)*4^r.size ≤ 2^(m+2*r.size) := by
    rw [Nat.pow_add,Nat.pow_mul]; exact Nat.mul_le_mul (lt_two m) (Nat.le_refl _)
  have p : 1 ≤ 2^(m+2*r.size) := Nat.one_le_pow _ _ (by decide)
  have e : (r.sub (asg vs)).size+3+1 ≤ 2^(m+(2*r.size+3)) := by
    rw [show m+(2*r.size+3) = m+2*r.size+3 by omega,Nat.pow_add]; omega
  have h8 : 2^3 ≤ 2^((r.sub (asg vs)).size+3) := Nat.pow_le_pow_right (by decide) (by omega)
  have f : 2^((r.sub (asg vs)).size+3)+2 ≤ 2^(2^(m+(2*r.size+3))) := by
    refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide) e)
    rw [Nat.pow_succ _ ((r.sub (asg vs)).size+3)]; omega
  refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide) f)
  have : 1 ≤ 2^(2^((r.sub (asg vs)).size+3)) := Nat.one_le_pow _ _ (by decide)
  rw [Nat.pow_add 2 _ 2]
  unfold code; split <;> omega
end FiniteTypes
