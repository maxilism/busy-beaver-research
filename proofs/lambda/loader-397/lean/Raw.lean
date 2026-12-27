-- maxilism | CC BY 4.0
/-! Raw terms of the Calculus of Constructions with one extra destructor `cod`, reduction, and the
    lengths of reductions. No calculus here, only elementary syntax. The method (extracting bounds
    from refutations in the finite-order calculus) is due to hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes

/-- `cod q a`: the codomain of the product q at a. It reduces by cod (Π A. B) a → B[a]. It lets the raw type
    of an application be written with additive size. Loader's program never sees it. -/
inductive Tm where
  | star | box
  | var (i : Nat)
  | app (f a : Tm)
  | lam (A t : Tm)
  | pi (A B : Tm)
  | cod (q a : Tm)
  deriving DecidableEq, Repr
namespace Tm
def upr (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1
def ren : (Nat → Nat) → Tm → Tm
  | _, .star => .star
  | _, .box => .box
  | ρ, .var i => .var (ρ i)
  | ρ, .app f a => .app (f.ren ρ) (a.ren ρ)
  | ρ, .lam A t => .lam (A.ren ρ) (t.ren (upr ρ))
  | ρ, .pi A t => .pi (A.ren ρ) (t.ren (upr ρ))
  | ρ, .cod q a => .cod (q.ren ρ) (a.ren ρ)
/-- Loader's Lift. -/
abbrev up (t : Tm) : Tm := t.ren Nat.succ
def ups (σ : Nat → Tm) : Nat → Tm
  | 0 => .var 0
  | i+1 => (σ i).up
def sub : (Nat → Tm) → Tm → Tm
  | _, .star => .star
  | _, .box => .box
  | σ, .var i => σ i
  | σ, .app f a => .app (f.sub σ) (a.sub σ)
  | σ, .lam A t => .lam (A.sub σ) (t.sub (ups σ))
  | σ, .pi A t => .pi (A.sub σ) (t.sub (ups σ))
  | σ, .cod q a => .cod (q.sub σ) (a.sub σ)
/-- σ with a new value for variable 0. -/
def push (a : Tm) (σ : Nat → Tm) : Nat → Tm
  | 0 => a
  | i+1 => σ i
abbrev inst (t a : Tm) : Tm := t.sub (push a .var)
/-- Nodes, a variable i counts i+1. -/
def size : Tm → Nat
  | .star | .box => 1
  | .var i => i+1
  | .app f a | .lam f a | .pi f a | .cod f a => f.size + a.size + 1

/-! ### Substitution algebra -/
theorem sub_ext {σ σ' : Nat → Tm} (t : Tm) (e : ∀ i, σ i = σ' i) : t.sub σ = t.sub σ' := by
  have : σ = σ' := funext e
  rw [this]
theorem upr_upr (ρ ρ' : Nat → Nat) : (fun i => upr ρ' (upr ρ i)) = upr fun i => ρ' (ρ i) := by
  funext i; cases i <;> rfl
theorem ren_ren (t : Tm) (ρ ρ' : Nat → Nat) : (t.ren ρ).ren ρ' = t.ren fun i => ρ' (ρ i) := by
  induction t generalizing ρ ρ' with
  | star | box | var => rfl
  | app f a p q | cod f a p q => simp only [ren,p,q]
  | lam f a p q | pi f a p q => simp only [ren,p,q,upr_upr]
theorem ups_upr (ρ : Nat → Nat) (σ : Nat → Tm) : (fun i => ups σ (upr ρ i)) = ups fun i => σ (ρ i) := by
  funext i; cases i <;> rfl
theorem ren_sub (t : Tm) (ρ : Nat → Nat) (σ : Nat → Tm) : (t.ren ρ).sub σ = t.sub fun i => σ (ρ i) := by
  induction t generalizing ρ σ with
  | star | box | var => rfl
  | app f a p q | cod f a p q => simp only [ren,sub,p,q]
  | lam f a p q | pi f a p q => simp only [ren,sub,p,q,ups_upr]
theorem ups_ren (σ : Nat → Tm) (ρ : Nat → Nat) : (fun i => (ups σ i).ren (upr ρ)) = ups fun i => (σ i).ren ρ := by
  funext i; cases i with
  | zero => rfl
  | succ i => simp only [ups,up,ren_ren]; rfl
theorem sub_ren (t : Tm) (σ : Nat → Tm) (ρ : Nat → Nat) : (t.sub σ).ren ρ = t.sub fun i => (σ i).ren ρ := by
  induction t generalizing ρ σ with
  | star | box | var => rfl
  | app f a p q | cod f a p q => simp only [ren,sub,p,q]
  | lam f a p q | pi f a p q => simp only [ren,sub,p,q,ups_ren]
theorem ups_ups (σ τ : Nat → Tm) : (fun i => (ups σ i).sub (ups τ)) = ups fun i => (σ i).sub τ := by
  funext i; cases i with
  | zero => rfl
  | succ i => simp only [ups,up,ren_sub,sub_ren]
theorem sub_sub (t : Tm) (σ τ : Nat → Tm) : (t.sub σ).sub τ = t.sub fun i => (σ i).sub τ := by
  induction t generalizing σ τ with
  | star | box | var => rfl
  | app f a p q | cod f a p q => simp only [sub,p,q]
  | lam f a p q | pi f a p q => simp only [sub,p,q,ups_ups]
theorem ups_var : ups .var = .var := by funext i; cases i <;> rfl
theorem sub_var (t : Tm) : t.sub .var = t := by
  induction t with
  | star | box | var => rfl
  | app f a p q | cod f a p q => simp only [sub,p,q]
  | lam f a p q | pi f a p q => simp only [sub,p,q,ups_var]
/-- Substituting under a binder and then for the bound variable. -/
theorem sub_push (t a : Tm) (σ : Nat → Tm) : (t.sub (ups σ)).inst a = t.sub (push a σ) := by
  rw [inst,sub_sub]; refine sub_ext t fun i => ?_
  cases i with
  | zero => rfl
  | succ i => simp only [ups,up,ren_sub,push]; exact sub_var _
theorem inst_sub (t a : Tm) (σ : Nat → Tm) : (t.inst a).sub σ = (t.sub (ups σ)).inst (a.sub σ) := by
  rw [sub_push,inst,sub_sub]; refine sub_ext t fun i => ?_
  cases i <;> rfl
theorem up_push (t a : Tm) (σ : Nat → Tm) : t.up.sub (push a σ) = t.sub σ := ren_sub _ _ _
theorem inst_ren (t a : Tm) (ρ : Nat → Nat) : (t.inst a).ren ρ = (t.ren (upr ρ)).inst (a.ren ρ) := by
  rw [inst,sub_ren,inst,ren_sub]; refine sub_ext t fun i => ?_
  cases i <;> rfl
end Tm

/-! ### Reduction -/
inductive Red : Tm → Tm → Prop where
  | beta (A t a : Tm) : Red (.app (.lam A t) a) (t.inst a)
  | cod (A B a : Tm) : Red (.cod (.pi A B) a) (B.inst a)
  | app1 {f f' : Tm} (a : Tm) : Red f f' → Red (.app f a) (.app f' a)
  | app2 (f : Tm) {a a' : Tm} : Red a a' → Red (.app f a) (.app f a')
  | lam1 {A A' : Tm} (t : Tm) : Red A A' → Red (.lam A t) (.lam A' t)
  | lam2 (A : Tm) {t t' : Tm} : Red t t' → Red (.lam A t) (.lam A t')
  | pi1 {A A' : Tm} (t : Tm) : Red A A' → Red (.pi A t) (.pi A' t)
  | pi2 (A : Tm) {t t' : Tm} : Red t t' → Red (.pi A t) (.pi A t')
  | cod1 {f f' : Tm} (a : Tm) : Red f f' → Red (.cod f a) (.cod f' a)
  | cod2 (f : Tm) {a a' : Tm} : Red a a' → Red (.cod f a) (.cod f a')
inductive Reds : Tm → Tm → Prop where
  | refl (t : Tm) : Reds t t
  | step {t u v : Tm} : Red t u → Reds u v → Reds t v
def Normal (t : Tm) : Prop := ∀ u, ¬ Red t u
/-- u is a normal form of t. -/
def NF (t u : Tm) : Prop := Reds t u ∧ Normal u
/-- Every reduction sequence from t has at most m steps. -/
def Len : Tm → Nat → Prop
  | t, 0 => Normal t
  | t, m+1 => ∀ u, Red t u → Len u m

theorem Reds.trans {t u v : Tm} (p : Reds t u) (q : Reds u v) : Reds t v := by
  induction p with
  | refl => exact q
  | step r _ ih => exact .step r (ih q)
theorem Reds.map {t u : Tm} (F : Tm → Tm) (f : ∀ {a b : Tm}, Red a b → Red (F a) (F b)) (p : Reds t u) : Reds (F t) (F u) := by
  induction p with
  | refl => exact .refl _
  | step r _ ih => exact .step (f r) ih
theorem Reds.app {f f' a a' : Tm} (p : Reds f f') (q : Reds a a') : Reds (.app f a) (.app f' a') :=
  (p.map (.app · a) (.app1 a)).trans (q.map (.app f') (.app2 f'))
theorem Reds.lam {f f' a a' : Tm} (p : Reds f f') (q : Reds a a') : Reds (.lam f a) (.lam f' a') :=
  (p.map (.lam · a) (.lam1 a)).trans (q.map (.lam f') (.lam2 f'))
theorem Reds.pi {f f' a a' : Tm} (p : Reds f f') (q : Reds a a') : Reds (.pi f a) (.pi f' a') :=
  (p.map (.pi · a) (.pi1 a)).trans (q.map (.pi f') (.pi2 f'))
theorem Reds.cod {f f' a a' : Tm} (p : Reds f f') (q : Reds a a') : Reds (.cod f a) (.cod f' a') :=
  (p.map (.cod · a) (.cod1 a)).trans (q.map (.cod f') (.cod2 f'))
theorem Red.ren {t u : Tm} (r : Red t u) (ρ : Nat → Nat) : Red (t.ren ρ) (u.ren ρ) := by
  induction r generalizing ρ with
  | beta A t a => rw [Tm.inst_ren]; exact .beta _ _ _
  | cod A t a => rw [Tm.inst_ren]; exact .cod _ _ _
  | app1 a _ ih => exact .app1 _ (ih ρ)
  | app2 a _ ih => exact .app2 _ (ih ρ)
  | lam1 a _ ih => exact .lam1 _ (ih ρ)
  | lam2 a _ ih => exact .lam2 _ (ih _)
  | pi1 a _ ih => exact .pi1 _ (ih ρ)
  | pi2 a _ ih => exact .pi2 _ (ih _)
  | cod1 a _ ih => exact .cod1 _ (ih ρ)
  | cod2 a _ ih => exact .cod2 _ (ih ρ)
theorem Red.sub {t u : Tm} (r : Red t u) (σ : Nat → Tm) : Red (t.sub σ) (u.sub σ) := by
  induction r generalizing σ with
  | beta A t a => rw [Tm.inst_sub]; exact .beta _ _ _
  | cod A t a => rw [Tm.inst_sub]; exact .cod _ _ _
  | app1 a _ ih => exact .app1 _ (ih σ)
  | app2 a _ ih => exact .app2 _ (ih σ)
  | lam1 a _ ih => exact .lam1 _ (ih σ)
  | lam2 a _ ih => exact .lam2 _ (ih _)
  | pi1 a _ ih => exact .pi1 _ (ih σ)
  | pi2 a _ ih => exact .pi2 _ (ih _)
  | cod1 a _ ih => exact .cod1 _ (ih σ)
  | cod2 a _ ih => exact .cod2 _ (ih σ)
theorem Reds.sub {t u : Tm} (r : Reds t u) (σ : Nat → Tm) : Reds (t.sub σ) (u.sub σ) := r.map (Tm.sub σ) fun r => r.sub σ
theorem Reds.ren {t u : Tm} (r : Reds t u) (ρ : Nat → Nat) : Reds (t.ren ρ) (u.ren ρ) := r.map (Tm.ren ρ) fun r => r.ren ρ
/-- Reduction inside the substituted terms. -/
theorem reds_subst (t : Tm) {σ τ : Nat → Tm} (h : ∀ i, Reds (σ i) (τ i)) : Reds (t.sub σ) (t.sub τ) := by
  induction t generalizing σ τ with
  | star => exact .refl _
  | box => exact .refl _
  | var i => exact h i
  | app f a p q => exact .app (p h) (q h)
  | cod f a p q => exact .cod (p h) (q h)
  | lam f a p q => exact .lam (p h) (q fun i => by cases i with | zero => exact .refl _ | succ i => exact (h i).ren _)
  | pi f a p q => exact .pi (p h) (q fun i => by cases i with | zero => exact .refl _ | succ i => exact (h i).ren _)
theorem reds_inst (t : Tm) {a b : Tm} (r : Reds a b) : Reds (t.inst a) (t.inst b) :=
  reds_subst t fun i => by cases i with | zero => exact r | succ i => exact .refl _

/-! ### Lengths -/
theorem Len.mono {t : Tm} {m m' : Nat} (p : Len t m) (l : m ≤ m') : Len t m' := by
  induction m' generalizing t m with
  | zero => cases Nat.le_zero.mp l; exact p
  | succ k ih =>
    intro u r
    cases m with
    | zero => exact absurd r (p u)
    | succ m => exact ih (p u r) (by omega)
theorem Len.red {t u : Tm} {m : Nat} (p : Len t m) (r : Red t u) : ∃ k, m = k+1 ∧ Len u k := by
  cases m with
  | zero => exact absurd r (p u)
  | succ m => exact ⟨m,rfl,p u r⟩
theorem Len.reds {t u : Tm} {m : Nat} (p : Len t m) (r : Reds t u) : Len u m := by
  induction r with
  | refl => exact p
  | step r _ ih => obtain ⟨k,rfl,q⟩ := p.red r; exact ih (q.mono (Nat.le_succ k))
/-- A map that keeps steps can only make sequences longer. -/
theorem Len.back (F : Tm → Tm) (f : ∀ {a b : Tm}, Red a b → Red (F a) (F b)) {t : Tm} {m : Nat} (p : Len (F t) m) : Len t m := by
  induction m generalizing t with
  | zero => exact fun u r => p _ (f r)
  | succ m ih => exact fun u r => ih (p _ (f r))
theorem Len.sub_back {t : Tm} {σ : Nat → Tm} {m : Nat} (p : Len (t.sub σ) m) : Len t m := p.back (Tm.sub σ) fun r => r.sub σ
theorem Len.lam {A t : Tm} {m m' : Nat} (p : Len A m) (q : Len t m') : Len (.lam A t) (m+m') := by
  induction h : m+m' generalizing A t m m' with
  | zero =>
    obtain ⟨rfl,rfl⟩ : m = 0 ∧ m' = 0 := by omega
    intro u r; cases r with | lam1 _ r => exact p _ r | lam2 _ r => exact q _ r
  | succ k ih =>
    intro u r
    cases r with
    | lam1 _ r => obtain ⟨j,rfl,p'⟩ := p.red r; exact ih p' q (by omega)
    | lam2 _ r => obtain ⟨j,rfl,q'⟩ := q.red r; exact ih p q' (by omega)
theorem Len.pi {A t : Tm} {m m' : Nat} (p : Len A m) (q : Len t m') : Len (.pi A t) (m+m') := by
  induction h : m+m' generalizing A t m m' with
  | zero =>
    obtain ⟨rfl,rfl⟩ : m = 0 ∧ m' = 0 := by omega
    intro u r; cases r with | pi1 _ r => exact p _ r | pi2 _ r => exact q _ r
  | succ k ih =>
    intro u r
    cases r with
    | pi1 _ r => obtain ⟨j,rfl,p'⟩ := p.red r; exact ih p' q (by omega)
    | pi2 _ r => obtain ⟨j,rfl,q'⟩ := q.red r; exact ih p q' (by omega)

/-- Neutral: a variable under applications and codomains. -/
inductive Ne : Tm → Prop where
  | var (i : Nat) : Ne (.var i)
  | app {f : Tm} (a : Tm) : Ne f → Ne (.app f a)
  | cod {f : Tm} (a : Tm) : Ne f → Ne (.cod f a)
theorem Ne.red {t u : Tm} (h : Ne t) (r : Red t u) : Ne u := by
  induction h generalizing u with
  | var i => cases r
  | app a n ih => cases r with
    | beta A t a => cases n
    | app1 _ r => exact .app _ (ih r)
    | app2 _ r => exact .app _ n
  | cod a n ih => cases r with
    | cod A t a => cases n
    | cod1 _ r => exact .cod _ (ih r)
    | cod2 _ r => exact .cod _ n
theorem Ne.len_app {f a : Tm} {m m' : Nat} (n : Ne f) (p : Len f m) (q : Len a m') : Len (.app f a) (m+m') := by
  induction h : m+m' generalizing f a m m' with
  | zero =>
    obtain ⟨rfl,rfl⟩ : m = 0 ∧ m' = 0 := by omega
    intro u r; cases r with | beta => cases n | app1 _ r => exact p _ r | app2 _ r => exact q _ r
  | succ k ih =>
    intro u r
    cases r with
    | beta => cases n
    | app1 _ r => obtain ⟨j,rfl,p'⟩ := p.red r; exact ih (n.red r) p' q (by omega)
    | app2 _ r => obtain ⟨j,rfl,q'⟩ := q.red r; exact ih n p q' (by omega)
theorem Ne.len_cod {f a : Tm} {m m' : Nat} (n : Ne f) (p : Len f m) (q : Len a m') : Len (.cod f a) (m+m') := by
  induction h : m+m' generalizing f a m m' with
  | zero =>
    obtain ⟨rfl,rfl⟩ : m = 0 ∧ m' = 0 := by omega
    intro u r; cases r with | cod => cases n | cod1 _ r => exact p _ r | cod2 _ r => exact q _ r
  | succ k ih =>
    intro u r
    cases r with
    | cod => cases n
    | cod1 _ r => obtain ⟨j,rfl,p'⟩ := p.red r; exact ih (n.red r) p' q (by omega)
    | cod2 _ r => obtain ⟨j,rfl,q'⟩ := q.red r; exact ih n p q' (by omega)

/-- Head step t → t'. What the contraction can discard are A and a, with lengths at most m and m'. -/
inductive Hd : Nat → Nat → Tm → Tm → Prop where
  | beta {m m' : Nat} {A a : Tm} (t : Tm) : Len A m → Len a m' → Hd m m' (.app (.lam A t) a) (t.inst a)
  | cod {m m' : Nat} {A a : Tm} (t : Tm) : Len A m → Len a m' → Hd m m' (.cod (.pi A t) a) (t.inst a)
  | app1 {m m' : Nat} {f f' : Tm} (a : Tm) : Hd m m' f f' → Hd m m' (.app f a) (.app f' a)
  | cod1 {m m' : Nat} {f f' : Tm} (a : Tm) : Hd m m' f f' → Hd m m' (.cod f a) (.cod f' a)
theorem Hd.mono {m m' k k' : Nat} {t t' : Tm} (h : Hd m m' t t') (l : m ≤ k) (l' : m' ≤ k') : Hd k k' t t' := by
  induction h with
  | beta t p q => exact .beta t (p.mono l) (q.mono l')
  | cod t p q => exact .cod t (p.mono l) (q.mono l')
  | app1 a _ ih => exact .app1 a ih
  | cod1 a _ ih => exact .cod1 a ih
/-- Any other step from t can be matched after the head step. -/
theorem Hd.step {m m' : Nat} {t t' s : Tm} (h : Hd m m' t t') (r : Red t s) :
    s = t' ∨ ∃ k k' s', Hd k k' s s' ∧ ((k+k' < m+m' ∧ Reds t' s') ∨ (k+k' = m+m' ∧ Red t' s')) := by
  induction h generalizing s with
  | @beta A a t p q =>
    cases r with
    | beta => exact .inl rfl
    | app1 _ r =>
      cases r with
      | lam1 _ r => obtain ⟨k,rfl,p'⟩ := p.red r; exact .inr ⟨_,_,_,.beta t p' q,.inl ⟨by omega,.refl _⟩⟩
      | lam2 _ r => exact .inr ⟨_,_,_,.beta _ p q,.inr ⟨rfl,r.sub _⟩⟩
    | app2 _ r => obtain ⟨k,rfl,q'⟩ := q.red r; exact .inr ⟨_,_,_,.beta t p q',.inl ⟨by omega,reds_inst t (.step r (.refl _))⟩⟩
  | @cod A a t p q =>
    cases r with
    | cod => exact .inl rfl
    | cod1 _ r =>
      cases r with
      | pi1 _ r => obtain ⟨k,rfl,p'⟩ := p.red r; exact .inr ⟨_,_,_,.cod t p' q,.inl ⟨by omega,.refl _⟩⟩
      | pi2 _ r => exact .inr ⟨_,_,_,.cod _ p q,.inr ⟨rfl,r.sub _⟩⟩
    | cod2 _ r => obtain ⟨k,rfl,q'⟩ := q.red r; exact .inr ⟨_,_,_,.cod t p q',.inl ⟨by omega,reds_inst t (.step r (.refl _))⟩⟩
  | app1 a h ih =>
    cases r with
    | beta => cases h
    | app1 _ r =>
      rcases ih r with rfl|⟨k,k',s',h',c⟩
      · exact .inl rfl
      · exact .inr ⟨k,k',_,.app1 a h',c.imp (fun c => ⟨c.1,c.2.app (.refl a)⟩) (fun c => ⟨c.1,.app1 a c.2⟩)⟩
    | app2 _ r => exact .inr ⟨_,_,_,.app1 _ h,.inr ⟨rfl,.app2 _ r⟩⟩
  | cod1 a h ih =>
    cases r with
    | cod => cases h
    | cod1 _ r =>
      rcases ih r with rfl|⟨k,k',s',h',c⟩
      · exact .inl rfl
      · exact .inr ⟨k,k',_,.cod1 a h',c.imp (fun c => ⟨c.1,c.2.cod (.refl a)⟩) (fun c => ⟨c.1,.cod1 a c.2⟩)⟩
    | cod2 _ r => exact .inr ⟨_,_,_,.cod1 _ h,.inr ⟨rfl,.cod2 _ r⟩⟩
/-- Head expansion: lengths grow by what is discarded, plus one. -/
theorem Hd.len {m m' k : Nat} {t t' : Tm} (h : Hd m m' t t') (p : Len t' k) : Len t (m+m'+k+1) := by
  induction e : m+m'+k generalizing m m' k t t' with
  | zero =>
    intro s r
    rcases h.step r with rfl|⟨j,j',s',h',c|c⟩
    · exact p.mono (by omega)
    · omega
    · obtain ⟨i,rfl,_⟩ := p.red c.2; omega
  | succ N ih =>
    intro s r
    rcases h.step r with rfl|⟨j,j',s',h',c|c⟩
    · exact p.mono (by omega)
    · exact ih (k:=N-(j+j')) h' ((p.reds c.2).mono (by omega)) (by omega)
    · obtain ⟨i,rfl,q⟩ := p.red c.2
      exact ih h' q (by omega)
end FiniteTypes
