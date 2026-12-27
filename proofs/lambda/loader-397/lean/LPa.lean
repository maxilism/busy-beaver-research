-- maxilism | CC BY 4.0
import LTree
import Arith

/-! Loader's functions Right, Left, Subst, Lift and Apply compute the right things on codes of terms.
    The proof method these files serve is hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace Loader
open FiniteTypes

/-- From some fuel on, the function returns n. -/
def Ev {α : Type} (F : Nat → Option α) (n : α) : Prop := ∃ f0, ∀ f, f0 ≤ f → F f = some n

/-! ### Pairs -/
theorem pair_pos (y x : Nat) : 0 < pair y x := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
theorem right_pair (y x : Nat) : ∀ f, x+1 ≤ f → right f (pair y x) = some x := by
  induction x with
  | zero =>
    intro f h; obtain ⟨f,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
    have : pair y 0 % 2 = 1 := by unfold pair; omega
    rw [right,ite_eq_left this]
  | succ x ih =>
    intro f h; obtain ⟨f,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
    have e : pair y (x+1) = 2*pair y x := by unfold pair; rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 2]
    rw [right,ite_eq_right (by omega),e,Nat.mul_div_cancel_left _ (by decide),ih f (by omega)]
    show some (1+x) = _; rw [Nat.add_comm]
theorem left_pair (y x : Nat) : ∀ f, x+1 ≤ f → left f (pair y x) = some y := by
  intro f h
  unfold left; rw [right_pair y x f h]
  show some (pair y x/2/2^x) = some y
  rw [Nat.div_div_eq_div_mul,Nat.mul_comm 2,← Nat.div_div_eq_div_mul]; unfold pair
  rw [Nat.mul_div_cancel _ (Nat.two_pow_pos x)]; congr 1; omega
theorem pair_inj {a b c d : Nat} (e : pair a b = pair c d) : a = c ∧ b = d := by
  have h1 := right_pair a b (b+d+1) (by omega); have h2 := right_pair c d (b+d+1) (by omega)
  have h3 := left_pair a b (b+d+1) (by omega); have h4 := left_pair c d (b+d+1) (by omega)
  rw [e] at h1 h3
  exact ⟨Option.some.inj (h3.symm.trans h4),Option.some.inj (h1.symm.trans h2)⟩

/-! ### Terms -/
/-- No `cod`: the terms that Loader's program knows. -/
def Pure : Tm → Prop
  | .star | .box | .var _ => True
  | .app a b | .lam a b | .pi a b => Pure a ∧ Pure b
  | .cod _ _ => False
theorem Pure.ren {t : Tm} (h : Pure t) : ∀ ρ, Pure (t.ren ρ) := by
  induction t with
  | star | box | var => exact fun _ => trivial
  | app a b p q => exact fun ρ => ⟨p h.1 ρ,q h.2 ρ⟩
  | lam a b p q | pi a b p q => exact fun ρ => ⟨p h.1 ρ,q h.2 _⟩
  | cod => exact h.elim
theorem Pure.sub {t : Tm} (h : Pure t) : ∀ (s : Nat → Tm), (∀ i, Pure (s i)) → Pure (t.sub s) := by
  have u : ∀ (s : Nat → Tm), (∀ i, Pure (s i)) → ∀ i, Pure (Tm.ups s i) := fun s h i => by cases i with | zero => trivial | succ i => exact (h i).ren _
  induction t with
  | star | box => exact fun _ _ => trivial
  | var i => exact fun s k => k i
  | app a b p q => exact fun s k => ⟨p h.1 s k,q h.2 s k⟩
  | lam a b p q | pi a b p q => exact fun s k => ⟨p h.1 s k,q h.2 _ (u s k)⟩
  | cod => exact h.elim
theorem Pure.inst {t u : Tm} (h : Pure t) (k : Pure u) : Pure (t.inst u) := h.sub _ fun i => by cases i with | zero => exact k | succ i => trivial
theorem Pure.red {t u : Tm} (h : Pure t) (r : Red t u) : Pure u := by
  induction r with
  | beta A t a => exact h.1.2.inst h.2
  | cod => exact h.elim
  | app1 _ _ ih | lam1 _ _ ih | pi1 _ _ ih => exact ⟨ih h.1,h.2⟩
  | app2 _ _ ih | lam2 _ _ ih | pi2 _ _ ih => exact ⟨h.1,ih h.2⟩
  | cod1 | cod2 => exact h.elim
theorem Pure.reds {t u : Tm} (h : Pure t) (r : Reds t u) : Pure u := by
  induction r with | refl => exact h | step r _ ih => exact ih (h.red r)
theorem enc_star : enc .star = pair 3 0 := rfl
theorem enc_box : enc .box = pair 3 1 := rfl
theorem enc_var (i : Nat) : enc (.var i) = pair (4+2*i) 0 := by simp only [enc,pair]; omega
theorem enc_pos {t : Tm} (h : Pure t) : 0 < enc t := by
  cases t with
  | star | box => decide
  | var i => simp only [enc]; omega
  | cod => exact h.elim
  | _ => exact pair_pos _ _
theorem enc_inj {t u : Tm} (h : Pure t) (k : Pure u) (e : enc t = enc u) : t = u := by
  induction t generalizing u with
  | star => cases u with
    | star => rfl
    | box => simp only [enc] at e; omega
    | var i => simp only [enc] at e; omega
    | cod => exact k.elim
    | _ => rw [enc_star] at e; simp only [enc] at e; have := pair_inj e; omega
  | box => cases u with
    | box => rfl
    | star => simp only [enc] at e; omega
    | var i => simp only [enc] at e; omega
    | cod => exact k.elim
    | _ => rw [enc_box] at e; simp only [enc] at e; have := pair_inj e; omega
  | var i => cases u with
    | var j => simp only [enc] at e; congr 1; omega
    | star | box => simp only [enc] at e; omega
    | cod => exact k.elim
    | _ => rw [enc_var] at e; simp only [enc] at e; have := pair_inj e; omega
  | app a b p q => cases u with
    | app c d => simp only [enc] at e; have x := pair_inj (pair_inj e).2; rw [p h.1 k.1 x.1,q h.2 k.2 x.2]
    | star => rw [enc_star] at e; simp only [enc] at e; have := pair_inj e; omega
    | box => rw [enc_box] at e; simp only [enc] at e; have := pair_inj e; omega
    | var => rw [enc_var] at e; simp only [enc] at e; have := pair_inj e; omega
    | cod => exact k.elim
    | _ => simp only [enc] at e; have := pair_inj e; omega
  | lam a b p q => cases u with
    | lam c d => simp only [enc] at e; have x := pair_inj (pair_inj e).2; rw [p h.1 k.1 x.1,q h.2 k.2 x.2]
    | star => rw [enc_star] at e; simp only [enc] at e; have := pair_inj e; omega
    | box => rw [enc_box] at e; simp only [enc] at e; have := pair_inj e; omega
    | var => rw [enc_var] at e; simp only [enc] at e; have := pair_inj e; omega
    | cod => exact k.elim
    | _ => simp only [enc] at e; have := pair_inj e; omega
  | pi a b p q => cases u with
    | pi c d => simp only [enc] at e; have x := pair_inj (pair_inj e).2; rw [p h.1 k.1 x.1,q h.2 k.2 x.2]
    | star => rw [enc_star] at e; simp only [enc] at e; have := pair_inj e; omega
    | box => rw [enc_box] at e; simp only [enc] at e; have := pair_inj e; omega
    | var => rw [enc_var] at e; simp only [enc] at e; have := pair_inj e; omega
    | cod => exact k.elim
    | _ => simp only [enc] at e; have := pair_inj e; omega
  | cod => exact h.elim
theorem encs_inj {Γ Δ : List Tm} (h : ∀ A ∈ Γ, Pure A) (k : ∀ A ∈ Δ, Pure A) (e : encs Γ = encs Δ) : Γ = Δ := by
  induction Γ generalizing Δ with
  | nil => cases Δ with | nil => rfl | cons B Δ => have := pair_pos (enc B) (encs Δ); simp only [encs] at e; omega
  | cons A Γ ih => cases Δ with
    | nil => have := pair_pos (enc A) (encs Γ); simp only [encs] at e; omega
    | cons B Δ =>
      have x := pair_inj e
      rw [enc_inj (h _ (.head _)) (k _ (.head _)) x.1,ih (fun A m => h A (.tail _ m)) (fun A m => k A (.tail _ m)) x.2]

/-! ### The cases of Subst and Apply -/
theorem run_bin {vv yy : Nat} {c : Int} {tag a b x y l : Nat} (ht : tag < 2) (h1 : Ev (run · (.inl (vv,yy,c,a))) x) (h2 : Ev (run · (.inl (4,13,-4,yy))) l)
    (h3 : Ev (run · (.inl (vv+2,l,c,b))) y) : Ev (run · (.inl (vv,yy,c,pair tag (pair a b)))) (pair tag (pair x y)) := by
  obtain ⟨f1,h1⟩ := h1; obtain ⟨f2,h2⟩ := h2; obtain ⟨f3,h3⟩ := h3
  refine ⟨f1+f2+f3+pair a b+b+2,fun f hf => ?_⟩
  obtain ⟨f,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
  have h1 := h1 f (by omega); have h2 := h2 f (by omega); have h3 := h3 f (by omega)
  simp only at h1 h2 h3 ⊢
  rw [run]
  have e1 := left_pair tag (pair a b) f (by omega); have e2 := right_pair tag (pair a b) f (by omega)
  have e3 := left_pair a b f (by omega); have e4 := right_pair a b f (by omega)
  have t1 : ¬ tag = 2 := by omega
  have t2 : ¬ tag > 2 := by omega
  simp only [e1,e2,e3,e4,h1,h2,h3,Option.bind_eq_bind,Option.bind_some,ite_eq_right t1,ite_eq_right t2]
theorem run_app {vv yy : Nat} {c : Int} {a b x y z : Nat} (h1 : Ev (run · (.inl (vv,yy,c,a))) x)
    (h2 : Ev (run · (.inl (vv,yy,c,b))) y) (h3 : Ev (run · (.inr (x,y))) z) : Ev (run · (.inl (vv,yy,c,pair 2 (pair a b)))) z := by
  obtain ⟨f1,h1⟩ := h1; obtain ⟨f2,h2⟩ := h2; obtain ⟨f3,h3⟩ := h3
  refine ⟨f1+f2+f3+pair a b+b+2,fun f hf => ?_⟩
  obtain ⟨f,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
  have h1 := h1 f (by omega); have h2 := h2 f (by omega); have h3 := h3 f (by omega)
  simp only at h1 h2 h3 ⊢
  rw [run]
  have e1 := left_pair 2 (pair a b) f (by omega); have e2 := right_pair 2 (pair a b) f (by omega)
  have e3 := left_pair a b f (by omega); have e4 := right_pair a b f (by omega)
  simp only [e1,e2,e3,e4,h1,h2,h3,Option.bind_eq_bind,Option.bind_some,ite_true]
/-- Leaves: x is the tag of the term, 3 for the sorts. -/
theorem run_leaf {vv yy : Nat} {c : Int} (x r : Nat) (hx : 2 < x) : Ev (run · (.inl (vv,yy,c,pair x r)))
    (if x ≠ vv then ((pair x r:Int) - (if x > vv then c else 0)).toNat else yy) := by
  refine ⟨r+2,fun f hf => ?_⟩
  obtain ⟨f,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
  simp only
  rw [run]
  have e1 := left_pair x r f (by omega); have e2 := right_pair x r f (by omega)
  have t1 : ¬ x = 2 := by omega
  simp only [e1,e2,Option.bind_eq_bind,Option.bind_some,ite_eq_right t1,ite_eq_left hx]
  split <;> rfl
theorem apply_beta {a b x z : Nat} (h : Ev (run · (.inl (4,x,4,b))) z) : Ev (run · (.inr (pair 1 (pair a b),x))) z := by
  obtain ⟨f1,h1⟩ := h
  refine ⟨f1+pair a b+b+2,fun f hf => ?_⟩
  obtain ⟨f,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
  have h1 := h1 f (by omega)
  simp only at h1 ⊢
  rw [run]
  have e1 := left_pair 1 (pair a b) f (by omega); have e2 := right_pair 1 (pair a b) f (by omega); have e4 := right_pair a b f (by omega)
  simp only [e1,e2,e4,h1,Option.bind_eq_bind,Option.bind_some]
  rfl
theorem apply_ne {tag r x : Nat} (h : tag ≠ 1) : Ev (run · (.inr (pair tag r,x))) (pair 2 (pair (pair tag r) x)) := by
  refine ⟨r+2,fun f hf => ?_⟩
  obtain ⟨f,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
  simp only
  rw [run]
  have e1 := left_pair tag r f (by omega)
  simp only [e1,Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left h]; rfl
/-- A code that is no abstraction. -/
theorem enc_tag {t : Tm} (h : Pure t) (n : ∀ A b, t ≠ .lam A b) : ∃ tag r, enc t = pair tag r ∧ tag ≠ 1 := by
  cases t with
  | star => exact ⟨3,0,rfl,by decide⟩
  | box => exact ⟨3,1,rfl,by decide⟩
  | var i => exact ⟨_,_,enc_var i,by omega⟩
  | app a b => exact ⟨_,_,rfl,by decide⟩
  | pi a b => exact ⟨_,_,rfl,by decide⟩
  | lam a b => exact absurd rfl (n a b)
  | cod => exact h.elim

/-! ### Lift -/
def upk : Nat → Nat → Nat
  | 0 => Nat.succ
  | k+1 => Tm.upr (upk k)
theorem upk_eq (k i : Nat) : upk k i = if i < k then i else i+1 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => cases i with
    | zero => rfl
    | succ i => simp only [upk,Tm.upr,ih]; split <;> split <;> omega
theorem Normal.sub1 {a b : Tm} (h : Normal (.app a b)) : Normal a ∧ Normal b ∧ ∀ A c, a ≠ .lam A c :=
  ⟨fun _ r => h _ (.app1 _ r),fun _ r => h _ (.app2 _ r),fun A c e => by subst e; exact h _ (.beta A c b)⟩
theorem lift_ok (t : Tm) (h : Pure t) (n : Normal t) : ∀ k, Ev (run · (.inl (4+2*k,enc (.var (k+1)),-4,enc t))) (enc (t.ren (upk k))) := by
  have vr : ∀ k i, Ev (run · (.inl (4+2*k,enc (.var (k+1)),-4,enc (.var i)))) (enc (.var (upk k i))) := fun k i => by
    have := run_leaf (vv:=4+2*k) (yy:=enc (.var (k+1))) (c:=-4) (4+2*i) 0 (by omega)
    rw [← enc_var] at this
    refine cast (congrArg (Ev _) ?_) this
    rw [upk_eq]; simp only [enc]
    by_cases c : i = k
    · subst c; simp
    · rw [ite_eq_left (by omega)]
      by_cases d : i < k
      · rw [ite_eq_right (by omega),ite_eq_left d]; omega
      · rw [ite_eq_left (by omega),ite_eq_right d]; omega
  induction t with
  | star => intro k; have := run_leaf (vv:=4+2*k) (yy:=enc (.var (k+1))) (c:=-4) 3 0 (by omega); rw [ite_eq_left (by omega),ite_eq_right (by omega)] at this; exact this
  | box => intro k; have := run_leaf (vv:=4+2*k) (yy:=enc (.var (k+1))) (c:=-4) 3 1 (by omega); rw [ite_eq_left (by omega),ite_eq_right (by omega)] at this; exact this
  | var i => intro k; exact vr k i
  | app a b p q =>
    intro k
    obtain ⟨na,nb,nl⟩ := Normal.sub1 n
    obtain ⟨tag,r,e,ht⟩ := enc_tag (h.1.ren (upk k)) (fun A c e => by cases a with | lam A' c' => exact nl _ _ rfl | _ => cases e)
    refine run_app (p h.1 na k) (q h.2 nb k) ?_
    have := apply_ne (r:=r) (x:=enc (b.ren (upk k))) ht
    rw [← e] at this; exact this
  | lam a b p q =>
    intro k
    exact run_bin (by decide) (p h.1 (fun _ r => n _ (.lam1 _ r)) k) (vr 0 (k+1)) (q h.2 (fun _ r => n _ (.lam2 _ r)) (k+1))
  | pi a b p q =>
    intro k
    exact run_bin (by decide) (p h.1 (fun _ r => n _ (.pi1 _ r)) k) (vr 0 (k+1)) (q h.2 (fun _ r => n _ (.pi2 _ r)) (k+1))
  | cod => exact h.elim
theorem lift_up {t : Tm} (h : Pure t) (n : Normal t) : Ev (run · (.inl (4,13,-4,enc t))) (enc t.up) := lift_ok t h n 0

/-! ### Subst -/
/-- Replaces variable k by v and lowers the variables above k. -/
def sgl (k : Nat) (v : Tm) (i : Nat) : Tm := if i < k then .var i else if i = k then v else .var (i-1)
theorem sgl_ups (k : Nat) (v : Tm) : Tm.ups (sgl k v) = sgl (k+1) v.up := by
  funext i; cases i with
  | zero => rfl
  | succ i =>
    show (sgl k v i).up = sgl (k+1) v.up (i+1)
    unfold sgl
    by_cases c : i < k
    · rw [ite_eq_left c,ite_eq_left (Nat.succ_lt_succ c)]; rfl
    · rw [ite_eq_right c,ite_eq_right (fun h => c (Nat.lt_of_succ_lt_succ h))]
      by_cases d : i = k
      · rw [ite_eq_left d,ite_eq_left (by omega)]
      · rw [ite_eq_right d,ite_eq_right (fun h => d (Nat.succ.inj h))]
        show Tm.var (i-1+1) = _; congr 1; omega
theorem sgl_zero (v : Tm) : sgl 0 v = Tm.push v .var := by
  funext i; cases i with
  | zero => rfl
  | succ i => simp only [sgl,Tm.push]; rw [ite_eq_right (by omega),ite_eq_right (by omega)]; rfl
theorem Normal.up' {t : Tm} (h : Normal t) : Normal t.up := by
  have back : ∀ {t : Tm} {ρ : Nat → Nat} {u : Tm}, Red (t.ren ρ) u → ∃ v, Red t v := by
    intro t
    induction t with
    | star | box | var => intro ρ u r; cases r
    | app f a p q =>
      intro ρ u r
      cases f with
      | lam A b => exact ⟨_,.beta A b a⟩
      | _ => cases r with
        | app1 _ r => obtain ⟨v,h⟩ := p r; exact ⟨_,.app1 _ h⟩
        | app2 _ r => obtain ⟨v,h⟩ := q r; exact ⟨_,.app2 _ h⟩
    | cod f a p q =>
      intro ρ u r
      cases f with
      | pi A b => exact ⟨_,.cod A b a⟩
      | _ => cases r with
        | cod1 _ r => obtain ⟨v,h⟩ := p r; exact ⟨_,.cod1 _ h⟩
        | cod2 _ r => obtain ⟨v,h⟩ := q r; exact ⟨_,.cod2 _ h⟩
    | lam f a p q =>
      intro ρ u r
      cases r with
      | lam1 _ r => obtain ⟨v,h⟩ := p r; exact ⟨_,.lam1 _ h⟩
      | lam2 _ r => obtain ⟨v,h⟩ := q r; exact ⟨_,.lam2 _ h⟩
    | pi f a p q =>
      intro ρ u r
      cases r with
      | pi1 _ r => obtain ⟨v,h⟩ := p r; exact ⟨_,.pi1 _ h⟩
      | pi2 _ r => obtain ⟨v,h⟩ := q r; exact ⟨_,.pi2 _ h⟩
  intro u r; obtain ⟨v,h'⟩ := back r; exact h v h'
/-- What Apply does to normal terms, if Subst is right for shorter reductions. -/
theorem apply_of {m : Nat} (ih : ∀ k t v, k < m → Pure t → Pure v → Normal v → Len (t.inst v) k → ∃ r, Ev (run · (.inl (4,enc v,4,enc t))) (enc r) ∧ NF (t.inst v) r)
    {a b : Tm} (ha : Pure a) (hb : Pure b) (na : Normal a) (nb : Normal b) (l : Len (.app a b) m) : ∃ r, Ev (run · (.inr (enc a,enc b))) (enc r) ∧ NF (.app a b) r := by
  by_cases c : ∃ A t, a = .lam A t
  · obtain ⟨A,t,rfl⟩ := c
    obtain ⟨k,rfl,l'⟩ := l.red (.beta A t b)
    obtain ⟨r,e,n⟩ := ih k t b (by omega) ha.2 hb nb l'
    exact ⟨r,apply_beta e,.step (.beta A t b) n.1,n.2⟩
  · have c' : ∀ A t, a ≠ .lam A t := fun A t e => c ⟨A,t,e⟩
    obtain ⟨tag,r,e,ht⟩ := enc_tag ha c'
    refine ⟨.app a b,?_,.refl _,fun u r => ?_⟩
    · have := apply_ne (r:=r) (x:=enc b) ht; rw [← e] at this; exact this
    · cases r with
      | beta A t _ => exact c' _ _ rfl
      | app1 _ r => exact na _ r
      | app2 _ r => exact nb _ r
/-- Subst returns the normal form if reductions are bounded. -/
theorem sub_ok (m : Nat) : ∀ (t : Tm) (k : Nat) (v : Tm), Pure t → Pure v → Normal v → Len (t.sub (sgl k v)) m →
    ∃ r, Ev (run · (.inl (4+2*k,enc v,4,enc t))) (enc r) ∧ NF (t.sub (sgl k v)) r := by
  induction m using Nat.strongRecOn with
  | ind m ihm =>
  have ihA : ∀ k t v, k < m → Pure t → Pure v → Normal v → Len (t.inst v) k → ∃ r, Ev (run · (.inl (4,enc v,4,enc t))) (enc r) ∧ NF (t.inst v) r :=
    fun k t v l h1 h2 h3 h4 => by have := ihm k l t 0 v h1 h2 h3 (by rw [sgl_zero]; exact h4); rw [sgl_zero] at this; exact this
  have srt : ∀ (k j : Nat) (v : Tm), Ev (run · (.inl (4+2*k,enc v,4,pair 3 j))) (pair 3 j) := fun k j v => by
    have := run_leaf (vv:=4+2*k) (yy:=enc v) (c:=4) 3 j (by omega); rw [ite_eq_left (by omega),ite_eq_right (by omega)] at this
    exact cast (congrArg (Ev _) (by omega)) this
  have fin : ∀ {t r : Tm}, Reds t r → Normal r → NF t r := fun a b => ⟨a,b⟩
  intro t
  induction t with
  | star => intro k v _ _ _ _; exact ⟨.star,srt k 0 v,.refl _,fun _ r => by cases r⟩
  | box => intro k v _ _ _ _; exact ⟨.box,srt k 1 v,.refl _,fun _ r => by cases r⟩
  | var i =>
    intro k v _ hv nv _
    have L := run_leaf (vv:=4+2*k) (yy:=enc v) (c:=4) (4+2*i) 0 (by omega)
    rw [← enc_var] at L
    simp only [Tm.sub,sgl]
    by_cases c : i < k
    · rw [ite_eq_left c]
      refine ⟨.var i,cast (congrArg (Ev _) ?_) L,.refl _,fun _ r => by cases r⟩
      rw [ite_eq_left (by omega),ite_eq_right (by omega)]; omega
    · rw [ite_eq_right c]
      by_cases d : i = k
      · rw [ite_eq_left d]
        refine ⟨v,cast (congrArg (Ev _) ?_) L,.refl _,nv⟩
        rw [ite_eq_right (by omega)]
      · rw [ite_eq_right d]
        refine ⟨.var (i-1),cast (congrArg (Ev _) ?_) L,.refl _,fun _ r => by cases r⟩
        rw [ite_eq_left (by omega),ite_eq_left (by omega)]; simp only [enc]; omega
  | app a b p q =>
    intro k v h hv nv l
    obtain ⟨a',ea,na⟩ := p k v h.1 hv nv (l.back (.app · _) (.app1 _))
    obtain ⟨b',eb,nb⟩ := q k v h.2 hv nv (l.back (.app _ ·) (.app2 _))
    have R := Reds.app na.1 nb.1
    have pv : ∀ i, Pure (sgl k v i) := fun i => by unfold sgl; split; trivial; split; exact hv; trivial
    obtain ⟨r,e,n⟩ := apply_of ihA ((h.1.sub _ pv).reds na.1) ((h.2.sub _ pv).reds nb.1) na.2 nb.2 (l.reds R)
    exact ⟨r,run_app ea eb e,R.trans n.1,n.2⟩
  | lam a b p q =>
    intro k v h hv nv l
    obtain ⟨a',ea,na⟩ := p k v h.1 hv nv (l.back (.lam · _) (.lam1 _))
    have lb := l.back (.lam _ ·) (.lam2 _)
    rw [sgl_ups] at lb
    obtain ⟨b',eb,nb⟩ := q (k+1) v.up h.2 (hv.ren _) (Normal.up' nv) lb
    refine ⟨.lam a' b',run_bin (by decide) ea (lift_up hv nv) eb,?_,fun u r => ?_⟩
    · simp only [Tm.sub]; rw [sgl_ups]; exact .lam na.1 nb.1
    · cases r with | lam1 _ r => exact na.2 _ r | lam2 _ r => exact nb.2 _ r
  | pi a b p q =>
    intro k v h hv nv l
    obtain ⟨a',ea,na⟩ := p k v h.1 hv nv (l.back (.pi · _) (.pi1 _))
    have lb := l.back (.pi _ ·) (.pi2 _)
    rw [sgl_ups] at lb
    obtain ⟨b',eb,nb⟩ := q (k+1) v.up h.2 (hv.ren _) (Normal.up' nv) lb
    refine ⟨.pi a' b',run_bin (by decide) ea (lift_up hv nv) eb,?_,fun u r => ?_⟩
    · simp only [Tm.sub]; rw [sgl_ups]; exact .pi na.1 nb.1
    · cases r with | pi1 _ r => exact na.2 _ r | pi2 _ r => exact nb.2 _ r
  | cod => intro _ _ h; exact h.elim
theorem subst_ok {m : Nat} {t v : Tm} (h : Pure t) (hv : Pure v) (nv : Normal v) (l : Len (t.inst v) m) :
    ∃ r, Ev (fun f => subst f 4 (enc v) 4 (enc t)) (enc r) ∧ NF (t.inst v) r := by
  have := sub_ok m t 0 v h hv nv (by rw [sgl_zero]; exact l); rw [sgl_zero] at this; exact this
theorem apply_ok {m : Nat} {a b : Tm} (ha : Pure a) (hb : Pure b) (na : Normal a) (nb : Normal b) (l : Len (.app a b) m) :
    ∃ r, Ev (fun f => apply f (enc a) (enc b)) (enc r) ∧ NF (.app a b) r :=
  apply_of (fun _ _ _ _ h1 h2 h3 h4 => subst_ok h1 h2 h3 h4) ha hb na nb l
end Loader
