-- maxilism | CC BY 4.0
import LPa

/-! Derive returns, and every entry it appends to `accumulate` is a judgement of the calculus `Rcd` with a bounded
    number of rules. The proof method these files serve is hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace Loader
open FiniteTypes

/-! ### Judgements consist of normal terms without `cod` -/
def Fine (t : Tm) : Prop := Pure t ∧ Normal t
theorem Fine.up {t : Tm} (h : Fine t) : Fine t.up := ⟨h.1.ren _,Normal.up' h.2⟩
theorem Fine.lam {A t : Tm} (h : Fine A) (k : Fine t) : Fine (.lam A t) :=
  ⟨⟨h.1,k.1⟩,fun u r => by cases r with | lam1 _ r => exact h.2 _ r | lam2 _ r => exact k.2 _ r⟩
theorem Fine.pi {A t : Tm} (h : Fine A) (k : Fine t) : Fine (.pi A t) :=
  ⟨⟨h.1,k.1⟩,fun u r => by cases r with | pi1 _ r => exact h.2 _ r | pi2 _ r => exact k.2 _ r⟩
theorem Fine.pi_inv {A t : Tm} (h : Fine (.pi A t)) : Fine A ∧ Fine t :=
  ⟨⟨h.1.1,fun _ r => h.2 _ (.pi1 _ r)⟩,h.1.2,fun _ r => h.2 _ (.pi2 _ r)⟩
theorem Rcd.fine {c : Nat} {Γ : List Tm} {t T : Tm} (p : Rcd c Γ t T) : Fine t ∧ Fine T ∧ ∀ A ∈ Γ, Fine A := by
  induction p with
  | ax => exact ⟨⟨trivial,fun _ r => by cases r⟩,⟨trivial,fun _ r => by cases r⟩,fun _ h => by cases h⟩
  | @app _ _ _ t u _ _ _ _ _ _ n n' ih ih' =>
    have b := ih.2.1.pi_inv.2
    have ap : Pure (.app t u) := ⟨ih.1.1,ih'.1.1⟩
    exact ⟨⟨ap.reds n.1,n.2⟩,⟨Pure.reds (b.1.inst ih'.1.1) n'.1,n'.2⟩,ih.2.2⟩
  | weak _ _ _ ih ih' => exact ⟨ih.1.up,ih.2.1.up,fun A h => by rcases List.mem_cons.mp h with rfl|h; exact ih'.1; exact ih.2.2 _ h⟩
  | lam _ ih => exact ⟨(ih.2.2 _ (.head _)).lam ih.1,(ih.2.2 _ (.head _)).pi ih.2.1,fun A h => ih.2.2 _ (.tail _ h)⟩
  | pi _ _ ih => exact ⟨(ih.2.2 _ (.head _)).pi ih.1,ih.2.1,fun A h => ih.2.2 _ (.tail _ h)⟩
  | var _ _ ih => exact ⟨⟨trivial,fun _ r => by cases r⟩,ih.1.up,fun A h => by rcases List.mem_cons.mp h with rfl|h; exact ih.1; exact ih.2.2 _ h⟩

/-! ### Running a program with enough fuel -/
theorem Ev.pure {α : Type} (a : α) : Ev (fun _ => some a) a := ⟨0,fun _ _ => rfl⟩
theorem Ev.bind {α β : Type} {F : Nat → Option α} {K : Nat → α → Option β} {a : α} {b : β} (p : Ev F a) (q : Ev (fun f => K f a) b) : Ev (fun f => F f >>= K f) b := by
  obtain ⟨f1,p⟩ := p; obtain ⟨f2,q⟩ := q
  exact ⟨f1+f2,fun f h => by show (F f >>= K f) = _; rw [p f (by omega)]; exact q f (by omega)⟩
theorem ev_left (y x : Nat) : Ev (fun f => left f (pair y x)) y := ⟨x+1,left_pair y x⟩
theorem ev_right (y x : Nat) : Ev (fun f => right f (pair y x)) x := ⟨x+1,right_pair y x⟩
theorem sort_iff {t : Tm} (h : Pure t) : enc t/2%2 = 1 ↔ sort t = true := by
  have bin : ∀ (tag a b : Nat), 0 < a → pair tag (pair a b)/2%2 = 1 → False := fun tag a b ha h => by
    have : 3 ≤ pair a b := by
      have := Nat.mul_le_mul_left (2*a+1) (Nat.one_le_two_pow (n:=b))
      show 3 ≤ (2*a+1)*2^b; omega
    obtain ⟨m,e⟩ : ∃ m, pair a b = m+2 := ⟨pair a b-2,by omega⟩
    have q : pair tag (m+2) = 4*((2*tag+1)*2^m) := by
      unfold pair; rw [Nat.pow_add,← Nat.mul_assoc,Nat.mul_comm]
    rw [e,q] at h; omega
  cases t with
  | star | box => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | var i => exact ⟨fun h => by simp only [enc] at h; omega,fun h => by simp [sort] at h⟩
  | app a b | lam a b | pi a b => exact ⟨fun k => (bin _ _ _ (enc_pos h.1) k).elim,fun h => by simp [sort] at h⟩
  | cod => exact h.elim
/-- Products are the codes with left part 0. -/
theorem enc_npi {t : Tm} (h : Pure t) (n : ∀ A B, t ≠ .pi A B) : ∃ tag r, enc t = pair tag r ∧ tag ≠ 0 := by
  cases t with
  | star => exact ⟨3,0,rfl,by decide⟩
  | box => exact ⟨3,1,rfl,by decide⟩
  | var i => exact ⟨_,_,enc_var i,by omega⟩
  | app a b => exact ⟨_,_,rfl,by decide⟩
  | lam a b => exact ⟨_,_,rfl,by decide⟩
  | pi a b => exact absurd rfl (n a b)
  | cod => exact h.elim

/-! ### The state of the while loop -/
/-- The local variables context, term, type hold a judgement with at most c rules. -/
def Good (c : Nat) (s : St) : Prop := ∃ c' Γ t T, c' ≤ c ∧ Rcd c' Γ t T ∧ s.context = encs Γ ∧ s.term = enc t ∧ s.type = enc T
theorem Good.mono {c d : Nat} {s : St} (h : Good c s) (l : c ≤ d) : Good d s := by
  obtain ⟨c',Γ,t,T,h,r⟩ := h; exact ⟨c',Γ,t,T,by omega,r⟩
theorem Good.xx {c : Nat} {s : St} (h : Good c s) (x : Nat) : Good c {s with xx := x} := h

/-- Reductions of what must be normalized are bounded for judgements with at most N rules. -/
def Fin (N : Nat) : Prop := ∀ c c' Γ t u A B, c+c'+1 ≤ N → Rcd c Γ t (.pi A B) → Rcd c' Γ u A → ∃ m, Len (.app t u) m ∧ Len (B.inst u) m

theorem two_ok {N : Nat} (fin : Fin N) {c cr : Nat} {s r : St} (h : Good c s) (k : Good cr r) (l : c+2*cr+2 ≤ N) :
    ∃ s', Ev (fun f => two f r.term r.type r.context s) s' ∧ Good (c+2*cr+2) s' ∧ s'.xx ≤ s.xx := by
  obtain ⟨x,ctx,tm,ty⟩ := s; obtain ⟨xr,ctxr,u,a⟩ := r
  obtain ⟨c1,Γ,t,T,l1,p,h1,h2,h3⟩ := h; obtain ⟨c2,Δ,u',A,l2,q,k1,k2,k3⟩ := k
  simp only at h1 h2 h3 k1 k2 k3 ⊢; subst h1 h2 h3 k1 k2 k3
  have fp := p.fine; have fq := q.fine
  by_cases e : encs Γ = encs Δ
  case neg => exact ⟨_,⟨0,fun f _ => by unfold two; exact ite_eq_left e⟩,⟨c1,Γ,t,T,by omega,p,rfl,rfl,rfl⟩,Nat.le_refl _⟩
  obtain rfl := encs_inj (fun A m => (fp.2.2 A m).1) (fun A m => (fq.2.2 A m).1) e
  -- the application rule
  have first : ∃ s' : St, Ev (fun f => (do
      if (← left f (enc T)) ≠ 0 then return ⟨x,encs Γ,enc t,enc T⟩
      let r ← right f (enc T)
      if (← left f r) ≠ enc A then return ⟨x,encs Γ,enc t,enc T⟩
      let xx := x/2
      if xx%2 = 0 then return ⟨xx,encs Γ,enc t,enc T⟩
      let type ← subst f 4 (enc u') 4 (← right f r)
      let term ← apply f (enc t) (enc u')
      return ⟨xx,encs Γ,term,type⟩ : Option St)) s' ∧ s'.xx ≤ x ∧ ∃ c' t' T', c' ≤ c+cr+1 ∧ Rcd c' Γ t' T' ∧ s'.context = encs Γ ∧ s'.term = enc t' ∧ s'.type = enc T' := by
    by_cases np : ∃ A' B, T = .pi A' B
    case neg =>
      obtain ⟨tag,r,e1,e2⟩ := enc_npi fp.2.1.1 (fun A B e => np ⟨A,B,e⟩)
      refine ⟨⟨x,encs Γ,enc t,enc T⟩,?_,Nat.le_refl _,c1,t,T,by omega,p,rfl,rfl,rfl⟩
      have L := ev_left tag r; rw [← e1] at L
      refine L.bind ?_
      simp only [ite_eq_left e2]; exact .pure _
    obtain ⟨A',B,rfl⟩ := np
    have L : Ev (fun f => left f (enc (.pi A' B))) 0 := ev_left _ _
    have R : Ev (fun f => right f (enc (.pi A' B))) (pair (enc A') (enc B)) := ev_right _ _
    have keep : Good c ⟨x,encs Γ,enc t,enc (.pi A' B)⟩ := ⟨c1,Γ,t,_,l1,p,rfl,rfl,rfl⟩
    by_cases ea : enc A' = enc A
    case neg =>
      refine ⟨⟨x,encs Γ,enc t,enc (.pi A' B)⟩,?_,Nat.le_refl _,c1,t,_,by omega,p,rfl,rfl,rfl⟩
      refine L.bind ?_
      simp only [ne_eq,not_true_eq_false,ite_false]
      refine R.bind ((ev_left _ _).bind ?_)
      simp only [ite_eq_left ea]; exact .pure _
    obtain rfl := enc_inj fp.2.1.pi_inv.1.1 fq.2.1.1 ea
    by_cases ex : x/2%2 = 0
    · refine ⟨⟨x/2,encs Γ,enc t,enc (.pi A' B)⟩,?_,Nat.div_le_self _ _,c1,t,_,by omega,p,rfl,rfl,rfl⟩
      refine L.bind ?_
      simp only [ne_eq,not_true_eq_false,ite_false]
      refine R.bind ((ev_left _ _).bind ?_)
      simp only [not_true_eq_false,ite_false,ite_eq_left ex]; exact .pure _
    · obtain ⟨m,m1,m2⟩ := fin c1 c2 Γ t u' A' B (by omega) p q
      obtain ⟨T',e1,n1⟩ := subst_ok fp.2.1.pi_inv.2.1 fq.1.1 fq.1.2 m2
      obtain ⟨t',e2,n2⟩ := apply_ok fp.1.1 fq.1.1 fp.1.2 fq.1.2 m1
      refine ⟨⟨x/2,encs Γ,enc t',enc T'⟩,?_,Nat.div_le_self _ _,c1+c2+1,t',T',by omega,.app p q n2 n1,rfl,rfl,rfl⟩
      refine L.bind ?_
      simp only [ne_eq,not_true_eq_false,ite_false]
      refine R.bind ((ev_left _ _).bind ?_)
      simp only [not_true_eq_false,ite_false,ite_eq_right ex]
      exact (ev_right _ _).bind (e1.bind (e2.bind (.pure _)))
  obtain ⟨⟨x1,ctx1,tm1,ty1⟩,E,lx,c3,t',T',l3,p',g1,g2,g3⟩ := first
  simp only at lx g1 g2 g3; subst g1 g2 g3
  have fp' := p'.fine
  -- the weakening rule
  by_cases w : enc A/2%2 = 1 ∧ x1/2%2 = 1
  · refine ⟨⟨x1/2,encs (u'::Γ),enc t'.up,enc T'.up⟩,?_,⟨c3+c2+1,u'::Γ,t'.up,T'.up,by omega,.weak p' q ((sort_iff fq.2.1.1).mp w.1),rfl,rfl,rfl⟩,by show x1/2 ≤ x; omega⟩
    unfold two; simp only [ne_eq,not_true_eq_false,ite_false]
    refine Ev.bind E ?_
    simp only [ite_eq_left w]
    exact (lift_up fp'.1.1 fp'.1.2).bind ((lift_up fp'.2.1.1 fp'.2.1.2).bind (.pure _))
  · refine ⟨⟨x1/2,encs Γ,enc t',enc T'⟩,?_,⟨c3,Γ,t',T',by omega,p',rfl,rfl,rfl⟩,by show x1/2 ≤ x; omega⟩
    unfold two; simp only [ne_eq,not_true_eq_false,ite_false]
    refine Ev.bind E ?_
    simp only [ite_eq_right w]; exact .pure _

theorem bind_ok {c : Nat} {s : St} (h : Good c s) : ∃ s', Ev (fun f => Loader.bind f s) s' ∧ Good (c+1) s' ∧ s'.xx ≤ s.xx := by
  obtain ⟨x,ctx,tm,ty⟩ := s
  obtain ⟨c1,Γ,t,T,l1,p,h1,h2,h3⟩ := h
  simp only at h1 h2 h3 ⊢; subst h1 h2 h3
  have fp := p.fine
  cases Γ with
  | nil => exact ⟨_,⟨0,fun f _ => by unfold Loader.bind; exact ite_eq_left rfl⟩,⟨c1,[],t,T,by omega,p,rfl,rfl,rfl⟩,Nat.le_refl _⟩
  | cons A Γ =>
    have e0 : ¬ encs (A::Γ) = 0 := Nat.ne_of_gt (pair_pos _ _)
    by_cases e1 : x/2%2 = 0
    · refine ⟨⟨x/2,encs (A::Γ),enc t,enc T⟩,?_,⟨c1,A::Γ,t,T,by omega,p,rfl,rfl,rfl⟩,Nat.div_le_self _ _⟩
      unfold Loader.bind; simp only [ite_eq_right e0,ite_eq_left e1]; exact .pure _
    · by_cases e2 : enc T/2%2 = 0 ∨ x/2/2%2 = 1
      · refine ⟨⟨x/2/2,encs Γ,enc (.lam A t),enc (.pi A T)⟩,?_,⟨c1+1,Γ,_,_,by omega,.lam p,rfl,rfl,rfl⟩,by show x/2/2 ≤ x; omega⟩
        unfold Loader.bind; simp only [ite_eq_right e0,ite_eq_right e1,ite_eq_left e2]
        refine (ev_left _ _).bind ((ev_right _ _).bind ?_)
        have : enc (.pi A T) = 2^(pair (enc A) (enc T)) := by simp only [enc]; rw [pair]; omega
        rw [this]; exact .pure _
      · refine ⟨⟨x/2/2,encs Γ,enc (.pi A t),enc T⟩,?_,⟨c1+1,Γ,_,_,by omega,.pi p ((sort_iff fp.2.1.1).mp (by omega)),rfl,rfl,rfl⟩,by show x/2/2 ≤ x; omega⟩
        unfold Loader.bind; simp only [ite_eq_right e0,ite_eq_right e1,ite_eq_right e2]
        exact (ev_left _ _).bind ((ev_right _ _).bind (.pure _))

theorem var_ok {c : Nat} {s : St} (h : Good c s) : ∃ s', Ev (fun f => var f s) s' ∧ Good (c+1) s' ∧ s'.xx ≤ s.xx := by
  obtain ⟨x,ctx,tm,ty⟩ := s
  obtain ⟨c1,Γ,t,T,l1,p,h1,h2,h3⟩ := h
  simp only at h1 h2 h3 ⊢; subst h1 h2 h3
  have fp := p.fine
  by_cases w : enc T/2%2 = 1 ∧ x/2%2 = 1
  · refine ⟨⟨x/2,encs (t::Γ),enc (.var 0),enc t.up⟩,?_,⟨c1+1,_,_,_,by omega,.var p ((sort_iff fp.2.1.1).mp w.1),rfl,rfl,rfl⟩,Nat.div_le_self _ _⟩
    unfold var; simp only [ite_eq_left w]
    exact (lift_up fp.1.1 fp.1.2).bind (.pure _)
  · refine ⟨⟨x/2,encs Γ,enc t,enc T⟩,?_,⟨c1,Γ,t,T,by omega,p,rfl,rfl,rfl⟩,Nat.div_le_self _ _⟩
    unfold var; simp only [ite_eq_right w]; exact .pure _

/-! ### Derive -/
/-- One entry of `accumulate`. -/
def ent (s : St) : Nat := pair s.term (pair s.type (pair s.xx s.context))
/-- `accumulate` after the entries l, newest first. -/
def push (l : List St) (acc : Nat) : Nat := l.foldr (fun s a => pair (ent s) a) acc
theorem push_app (l l' : List St) (acc : Nat) : push (l ++ l') acc = push l (push l' acc) := List.foldr_append ..

/-- The while loop from a state with stream x and a judgement with c rules. -/
theorem go_ok {N : Nat} (fin : Fin N) (x : Nat) : ∀ (c : Nat) (s : St), s.xx = x → 1 ≤ c → Good c s → c + 3^(x+1) ≤ N+3 →
    ∃ r l, (∀ acc, Ev (fun f => go f acc (.inr s)) (push (r::l) acc)) ∧ r.xx ≤ x/2 ∧ (r::l).length ≤ 3^x ∧ ∀ e ∈ r::l, Good (c+3^(x+1)-3) e ∧ e.xx ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
  intro c s hx hc h hN
  subst hx
  have pw : ∀ y, 3^(y+1) = 3*3^y := fun y => by rw [Nat.pow_succ,Nat.mul_comm]
  have ps : ∀ y : Nat, 1 ≤ 3^y := fun y => Nat.one_le_pow _ _ (by decide)
  have pm : ∀ {y z : Nat}, y ≤ z → 3^y ≤ 3^z := fun l => Nat.pow_le_pow_right (by decide) l
  -- a call of Derive with a smaller argument
  have start : ∀ y, y < s.xx → 1+3^(y+1) ≤ N+3 → ∃ r l, (∀ acc, Ev (fun f => go f acc (.inl y)) (push (r::l) acc)) ∧ r.xx ≤ y/2 ∧ (r::l).length ≤ 3^y ∧
      ∀ e ∈ r::l, Good (1+3^(y+1)-3) e ∧ e.xx ≤ y := fun y hy hN => by
    obtain ⟨r,l,g,a⟩ := ih y hy 1 ⟨y,0,7,14⟩ rfl (Nat.le_refl _) ⟨1,[],.star,.box,Nat.le_refl _,.ax,rfl,rfl,rfl⟩ hN
    refine ⟨r,l,fun acc => ?_,a⟩
    obtain ⟨f0,g⟩ := g acc
    refine ⟨f0+1,fun f hf => ?_⟩
    obtain ⟨f,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
    exact g f (by omega)
  -- Derive (xx - 1)
  obtain ⟨l0,g0,n0,e0⟩ : ∃ l0, (∀ acc, Ev (fun f => if s.xx = 0 then some acc else go f acc (.inl (s.xx-1))) (push l0 acc)) ∧ (l0.length + 2*(if s.xx = 0 then 0 else 3^(s.xx-1)) + (if s.xx = 0 then 1 else 0) ≤ 3^s.xx) ∧
      ∀ e ∈ l0, Good (c+3^(s.xx+1)-3) e ∧ e.xx ≤ s.xx := by
    by_cases z : s.xx = 0
    · exact ⟨[],fun acc => by simp only [ite_eq_left z]; exact .pure _,by simp only [ite_eq_left z,List.length_nil]; have := ps s.xx; omega,fun _ h => by cases h⟩
    · have e : s.xx-1+1 = s.xx := by omega
      have p1 := pw s.xx; have p2 := ps s.xx; have p3 := pw (s.xx-1); rw [e] at p3
      obtain ⟨r,l,g,_,a,b⟩ := start (s.xx-1) (by omega) (by rw [e]; omega)
      refine ⟨r::l,fun acc => by simp only [ite_eq_right z]; exact g acc,by simp only [ite_eq_right z]; omega,fun x m => ?_⟩
      have := b x m; rw [e] at this
      exact ⟨this.1.mono (by omega),by omega⟩
  -- one round of the loop, given the rest
  have unr : ∀ {acc res : Nat}, Ev (fun f => (if s.xx = 0 then some acc else go f acc (.inl (s.xx-1))) >>= fun acc => (do
      let xx := s.xx/2
      if xx%2 = 0 then return pair (pair s.term (pair s.type (pair xx s.context))) acc
      let acc ← go f acc (.inl xx)
      let r ← left f acc
      let auxTerm ← left f r
      let r ← right f r
      let aux ← left f r
      let r ← right f r
      let xx ← left f r
      let ctx2 ← right f r
      let s ← two f auxTerm aux ctx2 {s with xx := xx}
      let s ← Loader.bind f s
      let s ← var f s
      go f acc (.inr s) : Option Nat)) res → Ev (fun f => go f acc (.inr s)) res := fun {acc res} g => by
    obtain ⟨f0,g⟩ := g
    refine ⟨f0+1,fun f hf => ?_⟩
    obtain ⟨f,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
    have g := g f (by omega)
    show go (f+1) acc (.inr s) = _
    rw [go]
    by_cases z : s.xx = 0
    · simp only [ite_eq_left z] at g ⊢; exact g
    · simp only [ite_eq_right z] at g ⊢; exact g
  by_cases ex : s.xx/2%2 = 0
  · refine ⟨{s with xx := s.xx/2},l0,fun acc => unr ?_,Nat.le_refl _,?_,fun e m => ?_⟩
    · refine (g0 acc).bind ?_
      simp only [ite_eq_left ex]; exact .pure _
    · simp only [List.length_cons]
      by_cases z : s.xx = 0
      · simp only [ite_eq_left z] at n0; omega
      · simp only [ite_eq_right z] at n0; have := ps (s.xx-1); omega
    · rcases List.mem_cons.mp m with rfl|m
      · exact ⟨h.mono (by have := pw s.xx; have := ps s.xx; omega),Nat.div_le_self _ _⟩
      · exact e0 e m
  · have big : 2 ≤ s.xx := by omega
    have z : ¬ s.xx = 0 := by omega
    simp only [ite_eq_right z] at n0
    -- powers of 3
    have q1 := pw s.xx; have q2 := pw (s.xx-1); rw [show s.xx-1+1 = s.xx by omega] at q2
    have q3 := pm (show s.xx/2+1 ≤ s.xx by omega)
    have q4 := pm (show s.xx/2 ≤ s.xx-1 by omega)
    have q5 := pm (show s.xx/2/2+1 ≤ s.xx-1 by omega)
    have q6 := pw (s.xx/2/2); have q7 := ps (s.xx/2/2); have q8 := pw (s.xx/2); have q9 := ps (s.xx/2)
    obtain ⟨r,l1,g1,rx,n1,e1⟩ := start (s.xx/2) (by omega) (by omega)
    have gr := (e1 r (.head _)).1
    obtain ⟨s2,E2,G2,x2⟩ := two_ok fin (s:={s with xx := r.xx}) h gr (by omega)
    obtain ⟨s3,E3,G3,x3⟩ := bind_ok G2
    obtain ⟨s4,E4,G4,x4⟩ := var_ok G3
    have x5 : s4.xx ≤ s.xx/2/2 := Nat.le_trans x4 (Nat.le_trans x3 (Nat.le_trans x2 rx))
    have w1 := pm (Nat.add_le_add_right x5 1); have w2 := pm x5
    obtain ⟨r5,l5,g5,rx5,n5,e5⟩ := ih s4.xx (by omega) _ s4 rfl (by omega) G4 (by omega)
    refine ⟨r5,l5++(r::l1)++l0,fun acc => unr ?_,by omega,?_,fun e m => ?_⟩
    · rw [show r5::(l5++(r::l1)++l0) = (r5::l5)++((r::l1)++l0) by simp,push_app,push_app]
      refine (g0 acc).bind ?_
      simp only [ite_eq_right ex]
      refine (g1 _).bind ?_
      refine (ev_left (ent r) _).bind ((ev_left r.term _).bind ((ev_right r.term _).bind ((ev_left r.type _).bind ((ev_right r.type _).bind ((ev_left r.xx _).bind ((ev_right r.xx _).bind ?_))))))
      exact E2.bind (E3.bind (E4.bind (g5 _)))
    · simp only [List.length_cons,List.length_append] at n1 n5 ⊢; omega
    · rw [show r5::(l5++(r::l1)++l0) = (r5::l5)++((r::l1)++l0) by simp] at m
      rcases List.mem_append.mp m with m|m
      · have := e5 e m; exact ⟨this.1.mono (by omega),by omega⟩
      · rcases List.mem_append.mp m with m|m
        · have := e1 e m; exact ⟨this.1.mono (by omega),by omega⟩
        · exact e0 e m
/-- Derive (n) returns; the entries it appends are judgements with at most 3^(n+1) rules, at most 3^n of them. -/
theorem derive_rows {n : Nat} (fin : Fin (3^(n+1))) :
    ∃ l : List St, (∀ acc, Ev (fun f => derive f acc n) (push l acc)) ∧ l.length ≤ 3^n ∧ ∀ e ∈ l, Good (3^(n+1)) e ∧ e.xx ≤ n := by
  obtain ⟨r,l,g,_,a,b⟩ := go_ok fin n 1 ⟨n,0,7,14⟩ rfl (Nat.le_refl _) ⟨1,[],.star,.box,Nat.le_refl _,.ax,rfl,rfl,rfl⟩ (by omega)
  refine ⟨r::l,fun acc => ?_,a,fun e m => ⟨(b e m).1.mono (by omega),(b e m).2⟩⟩
  obtain ⟨f0,g⟩ := g acc
  refine ⟨f0+1,fun f hf => ?_⟩
  obtain ⟨f,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
  exact g f (by omega)
end Loader
