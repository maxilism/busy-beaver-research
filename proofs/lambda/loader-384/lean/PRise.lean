-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import PGap
set_option autoImplicit false
namespace BBZ.DOne.Port384
open Phys
open Driver (pow_ge)

section Certified
variable [L : Ladder]

abbrev act (o n : Nat) (t : Row) : Nat → Nat := prename o n (sh o t) (pl o t.k)

/-- What an accepted gate does to the names of the table. No size is mentioned. -/
def Clean (o n : Nat) (T : Tab) (t : Row) : Prop := ∀ x k, Nam o T x k →
  (k < t.k ∧ x = pl o k ∧ act o n t x = x) ∨
  (∃ s ∈ t.src, s.k = k ∧ t.k < k ∧ k < o ∧ x = t.f (s.f (pl o s.k)) ∧ act o n t x = s.f (pl o s.k)) ∨
  (act o n t x = n*x ∧ ¬Nam o t.src (n*x) k ∧ n*x ≠ pl o k)

mutual
  /-- A finished run in which every accepted gate is clean. -/
  inductive RunC (o : Nat) : Nat → Tab → Nat → Nat → Prop where
    | zero {T : Tab} {n : Nat} : RunC o 0 T n (n^o)
    | next {k n m y : Nat} {T : Tab} : SweepC o k T n T n m → RunC o k (put k T) m y → RunC o (k+1) T n y
  inductive SweepC (o : Nat) : Nat → Tab → Nat → Tab → Nat → Nat → Prop where
    | done {k n m : Nat} {T : Tab} : SweepC o k T n [] m m
    | reject {k n m y : Nat} {T A : Tab} {t : Row} : 2 * pl o t.k ≤ t.f (pl o t.k) →
        SweepC o k T n A (m^n) y → SweepC o k T n (t::A) m y
    | invoke {k n m z y : Nat} {T A : Tab} {t : Row} : t.f (pl o t.k) = pl o t.k →
        Clean o n T t → m ≤ z → RunC o t.k (ret o n T t) m z →
        SweepC o k T n A z y → SweepC o k T n (t::A) m y
end

variable {o K h k n m x y j : Nat} {T A : Tab} {J : JTab} {t : JRow}

theorem nam_joint {U : Tab} (e : Nam o U x j) : ∀ J : JTab, U = lt J → ∃ y, JNam o J x y j := by
  induction e with
  | tag m =>
    intro J q; subst q
    obtain ⟨t,b,rfl⟩ := lt_inv m
    exact ⟨_,.tag b⟩
  | image m _ ih =>
    intro J q; subst q
    obtain ⟨t,b,rfl⟩ := lt_inv m
    obtain ⟨y,r⟩ := ih t.src rfl
    exact ⟨_,.image b r⟩

/-- `Local` at an accepted row gives cleanness there. -/
theorem clean_of (ho : 2 ≤ o) (hK : K ≤ o) (g : Good o K) (v : Inv o K J) (ht : t ∈ J)
    (loc : Local o K n (lt J) (lr t)) : Clean o n (lt J) (lr t) := by
  intro x k e
  obtain ⟨y,e'⟩ := nam_joint e J rfl
  have D := v.deep.flat
  have S := (v.deep.sub ht).flat
  have kt : t.k < K := D.lt (.tag ht)
  have ks : ∀ s ∈ t.src, s.k < K := fun s m => S.lt (.tag m)
  have jk := D.lt e'
  rcases phys_probe (n:=n) ho g D ht kt ks (D.pow e') with ⟨miss,p⟩|⟨s,m,⟨eq,l⟩,p⟩
  · by_cases c : x < pl o t.k
    · have xe : x = pl o k := loc.small e c
      refine .inl ⟨?_,xe,p.trans (ite_eq_left c)⟩
      rw [xe] at c; exact (g.iff jk kt).mp c
    · have f := loc.fresh e (Nat.le_of_not_lt c) (by
        intro s q r
        obtain ⟨s,q',rfl⟩ := lt_inv q
        exact miss s q' r)
      exact .inr (.inr ⟨p.trans (ite_eq_right c),fun q => f.1 q rfl,f.2 k jk⟩)
  · have q := JNam.image ht (JNam.tag (o:=o) m)
    have w := (D.inj q e').mp eq
    obtain ⟨B,b⟩ := v.bound
    have ty := (b (e'.use ho)).1
    have tr := (b (q.use ho)).1
    rw [w] at tr
    have sk := ks s m
    have same : k = s.k := glev_inj (by omega) (by omega) (ty.unique ho tr)
    exact .inr (.inl ⟨lr s,lt_mem m,same.symm,by rw [same]; exact l,by omega,eq.symm,p⟩)

omit L in
theorem raise_pow {a b : Nat} (p : ∃ i, a = o^i) : ∃ i, a^b = o^i := by
  obtain ⟨i,p⟩ := p; exact ⟨i*b,by rw [Nat.pow_mul,← p]⟩

theorem sweep_pow (s : SweepG o k T n A m y) (p : ∃ i, m = o^i) : ∃ i, y = o^i := by
  induction A generalizing m with
  | nil => cases s; exact p
  | cons t A ih =>
    cases s with
    | reject _ r => exact ih r (raise_pow p)
    | invoke _ _ _ c r => exact ih r (run_pow c p)

/-- A finished run whose real visits satisfy `Local` is clean at every accepted gate. -/
theorem certify (ho : 2 ≤ o) (hK : K ≤ o) (g : Good o K) (r : RunG o h T n y) :
    ∀ J : JTab, T = lt J → h ≤ K → (0 < h → Inv o K J) → 2 ≤ n → (∃ a, n = o^a) →
    (∀ U N, Visit o h T n U N → ∀ t ∈ U, t.f (pl o t.k) = pl o t.k → Local o K N U t) →
    RunC o h T n y := by
  induction r using RunG.rec
    (motive_2 := fun k T n A m y _ => ∀ (J : JTab) (A0 : Tab), T = lt J → T = A0 ++ A →
      SweepG o k T n A0 n m → k < K → Inv o K J → 2 ≤ n → (∃ a, n = o^a) → 2 ≤ m → (∃ a, m = o^a) →
      (∀ U N, Visit o (k+1) T n U N → ∀ t ∈ U, t.f (pl o t.k) = pl o t.k → Local o K N U t) →
      SweepC o k T n A m y) with
  | zero => intro _ _ _ _ _ _ _; exact .zero
  | next s r ih ig =>
    intro J e hh inv hn pn vis
    have I := inv (Nat.succ_pos _)
    have hm := Nat.le_trans hn (advance ho s hn hn)
    refine .next (ih J [] e rfl .done hh I hn pn hn pn vis) ?_
    refine ig (jput _ J) (by rw [lt_put,e]) (Nat.le_of_lt hh) (fun p => I.grow ho hK g p hh) hm
      (sweep_pow s pn) ?_
    intro U N v
    exact vis U N (.grow s v)
  | done => intros; exact .done
  | reject b s ih =>
    rename_i J A0 e cut pre hk I hn pn hm pm vis
    refine .reject b (ih J (A0++[_]) e (by rw [cut]; simp) (sweep_append pre (.reject b .done)) hk I hn pn
      ?_ (raise_pow pm) vis)
    exact Nat.le_trans hm (pow_ge hm (by omega))
  | invoke op w big r s ih ig =>
    rename_i k T' n' m t0 js z y' J A0 e cut pre hk I hn pn hm pm vis
    have mem : t0 ∈ T' := by rw [cut]; exact List.mem_append_right _ (.head _)
    subst e
    obtain ⟨t,ht,rfl⟩ := lt_inv mem
    have loc := vis _ _ .here (lr t) mem op
    obtain ⟨q,_,I',_⟩ := I.ret (h:=0) ho hK g ht (by omega) pn op loc
    have kt : t.k < K := I.deep.flat.lt (.tag ht)
    have hz := progress ho r hm
    refine .invoke op (clean_of ho hK g I ht loc) hz ?_ ?_
    · refine ih _ lt_ret.symm (Nat.le_of_lt kt) (fun _ => I') hm pm ?_
      intro U N v
      exact vis U N (.ret cut pre op v)
    · exact ig J (A0++[_]) rfl (by rw [cut]; simp) (sweep_append pre (.invoke op w big r .done)) hk I hn pn
        (Nat.le_trans hm hz) (run_pow r pm) vis
end Certified

section Embedding
variable [L : Ladder]
open Classical

abbrev Map := Nat → Nat → Nat
def Bare (o : Nat) (ρ : Map) := ∀ k, ρ k (pl o k) = pl o k

/-- T sits inside U at equal heights. ρ k x is the large name of the small name x at height k. -/
inductive Emb (o : Nat) : Map → Tab → Tab → Prop where
  | nil {ρ : Map} {U : Tab} : Emb o ρ [] U
  | skip {ρ : Map} {T U : Tab} {u : Row} : Emb o ρ T U → Emb o ρ T (u::U)
  | pair {ρ σ : Map} {T U : Tab} {t u : Row} : u.k = t.k → Bare o σ →
      ρ t.k (t.f (pl o t.k)) = u.f (pl o t.k) →
      (∀ x k, Nam o t.src x k → ρ k (t.f x) = u.f (σ k x)) → Emb o σ t.src u.src →
      Emb o ρ T U → Emb o ρ (t::T) (u::U)

structure Link (o : Nat) (ρ : Map) (t u : Row) (σ : Map) : Prop where
  ht : u.k = t.k
  bare : Bare o σ
  tag : ρ t.k (t.f (pl o t.k)) = u.f (pl o t.k)
  map : ∀ x k, Nam o t.src x k → ρ k (t.f x) = u.f (σ k x)
  src : Emb o σ t.src u.src

variable {o n N k : Nat} {ρ σ τ : Map} {T U A B : Tab} {t u s : Row} {g v : Nat → Nat}

theorem Emb.append (p : Emb o ρ T U) (q : Emb o ρ A B) : Emb o ρ (T++A) (U++B) := by
  induction p with
  | @nil _ U =>
    induction U with
    | nil => exact q
    | cons _ _ ih => exact .skip ih
  | skip _ ih => exact .skip (ih q)
  | pair a b c d e _ _ ih => exact .pair a b c d e (ih q)

theorem Emb.grow (p : Emb o ρ T U) (q : Bare o ρ) (k : Nat) : Emb o ρ (put k T) (put k U) :=
  p.append (.pair rfl q (q k) (fun _ _ _ => rfl) p .nil)

theorem nam_tail {x k : Nat} (e : Nam o T x k) : Nam o (t::T) x k := by
  cases e with
  | tag b => exact .tag (.tail _ b)
  | image b w => exact .image (.tail _ b) w

theorem Emb.shift (p : Emb o ρ T U) (e : ∀ x k, Nam o T x k → τ k (g x) = v (ρ k x)) :
    Emb o τ (T.map (Row.shift g)) (U.map (Row.shift v)) := by
  induction p with
  | nil => exact .nil
  | skip _ ih => exact .skip (ih e)
  | pair a b c d f _ _ ih =>
    refine .pair a b ?_ ?_ f (ih fun _ _ w => e _ _ (nam_tail w))
    · exact (e _ _ (.tag (.head _))).trans (congrArg v c)
    · intro x k w
      exact (e _ _ (.image (.head _) w)).trans (congrArg v (d x k w))

theorem Emb.weak (p : Emb o ρ T U) (e : ∀ x k, Nam o T x k → τ k x = ρ k x) : Emb o τ T U := by
  have q := p.shift (g:=id) (v:=id) (τ:=τ) e
  have i : Row.shift id = id := funext shift_id
  simpa only [i,List.map_id] using q

theorem Emb.tag (p : Emb o ρ T U) (b : s ∈ T) :
    ∃ z ∈ U, z.k = s.k ∧ ρ s.k (s.f (pl o s.k)) = z.f (pl o z.k) := by
  induction p with
  | nil => cases b
  | skip _ ih => obtain ⟨z,h,e⟩ := ih b; exact ⟨z,.tail _ h,e⟩
  | pair a _ c _ _ _ _ ih =>
    rcases List.mem_cons.mp b with rfl|m
    · exact ⟨_,.head _,a,by rw [a]; exact c⟩
    · obtain ⟨z,h,e⟩ := ih m; exact ⟨z,.tail _ h,e⟩

theorem Link.gate (l : Link o ρ t u σ) (p : Bare o ρ) (e : t.f (pl o t.k) = pl o t.k) :
    u.f (pl o u.k) = pl o u.k := by
  have w := l.tag
  rw [e,p] at w
  rw [l.ht]; exact w.symm

/-- Matched returns are embedded again. The large side supplies only its own `Laws`. -/
theorem Link.ret (hn : 0 < n) (l : Link o ρ t u σ) (p : Bare o ρ) (e : Emb o ρ T U)
    (c : Clean o n T t) (w : Laws o N u) :
    ∃ τ, Bare o τ ∧ Emb o τ (ret o n T t) (ret o N U u) := by
  let new : Map := fun k x =>
    if h : ∃ z, Nam o T z k ∧ n*z = x then act o N u (ρ k h.choose) else x
  let τ : Map := fun k x => if Nam o t.src x k then σ k x else if x = pl o k then x else new k x
  have old {x k} (h : Nam o t.src x k) : τ k x = σ k x := ite_eq_left h
  have uo : u.k < o := w.lt
  refine ⟨τ,?_,?_⟩
  · intro k
    by_cases h : Nam o t.src (pl o k) k
    · exact (old h).trans (l.bare k)
    · exact (ite_eq_right h).trans (ite_eq_left rfl)
  have bare : Bare o τ := by
    intro k
    by_cases h : Nam o t.src (pl o k) k
    · exact (old h).trans (l.bare k)
    · exact (ite_eq_right h).trans (ite_eq_left rfl)
  unfold Phys.ret glue
  refine (l.src.weak fun _ _ h => old h).append (e.shift ?_)
  intro x k h
  change τ k (act o n t x) = act o N u (ρ k x)
  rcases c x k h with ⟨a,xe,b⟩|⟨s,m,sk,a,ko,xe,b⟩|⟨b,i,j⟩
  · rw [b,xe,bare k,p k]
    have a' : k < u.k := by rw [l.ht]; exact a
    exact (w.higher (j:=lev o k) (by unfold lev; omega) (by unfold lev; omega)).symm
  · subst sk
    have z : Nam o t.src (s.f (pl o s.k)) s.k := .tag m
    obtain ⟨s',m',hk,q⟩ := l.src.tag m
    rw [b,old z,xe,l.map _ _ z,q]
    have a' : u.k < s.k := by rw [l.ht]; exact a
    exact (w.undo m' (by unfold lev; omega)).symm
  · have ex : ∃ z, Nam o T z k ∧ n*z = n*x := ⟨x,h,rfl⟩
    have same : ex.choose = x := Nat.eq_of_mul_eq_mul_left hn ex.choose_spec.2
    rw [b]
    show (if Nam o t.src (n*x) k then _ else if n*x = pl o k then n*x else new k (n*x)) = _
    rw [ite_eq_right i,ite_eq_right j]
    show (if h : ∃ z, Nam o T z k ∧ n*z = n*x then act o N u (ρ k h.choose) else _) = _
    rw [dite_eq_left ex,same]
end Embedding

section Comparison
variable [L : Ladder]
variable {c o n N m M h k y Y : Nat} {ρ : Map} {T U A V : Tab} {t : Row}

omit L in
theorem scale (hm : 1 ≤ m) (hc : 1 ≤ c) (hn : 1 ≤ n) (a : c*m ≤ M) (b : n ≤ N) : c*m^n ≤ M^N := by
  have pos : 1 ≤ c*m := Nat.mul_pos hc hm
  calc
    c*m^n ≤ c^n*m^n := Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hc hn)
    _ = (c*m)^n := (Nat.mul_pow ..).symm
    _ ≤ M^n := Nat.pow_le_pow_left a n
    _ ≤ M^N := Nat.pow_le_pow_right (by omega) b

/-- Skip the unmatched jobs of the large run. -/
theorem seek (p : Emb o ρ (t::A) V) (hN : 2 ≤ N) (hM : 2 ≤ M) (s : SweepG o k U N V M Y) :
    ∃ u σ B X, Link o ρ t u σ ∧ Emb o ρ A B ∧ M ≤ X ∧ SweepG o k U N (u::B) X Y := by
  induction V generalizing M with
  | nil => cases p
  | cons u V ih =>
    cases p with
    | pair a b c d e f => exact ⟨_,_,_,M,⟨a,b,c,d,e⟩,f,Nat.le_refl _,s⟩
    | skip p =>
      obtain ⟨X,l,r⟩ := charge s (Nat.le_refl _) hN hM
      have g : M ≤ X := Nat.le_trans (pow_ge hM (by decide)) l
      obtain ⟨v,σ,B,Z,d,e,f,z⟩ := ih p (Nat.le_trans hM g) r
      exact ⟨v,σ,B,Z,d,e,Nat.le_trans g f,z⟩

/-- A clean run is dominated, with any constant factor, by every finished run at the same height whose
    table contains the same rows. -/
theorem compare (ho : 2 ≤ o) (hc : 1 ≤ c) (r : RunC o h T n y) :
    ∀ {ρ U N Y}, Bare o ρ → Emb o ρ T U → 2 ≤ n → c*n ≤ N → RunG o h U N Y → c*y ≤ Y ∧ n ≤ y := by
  have up {a b} (e : c*a ≤ b) : a ≤ b := Nat.le_trans (Nat.le_mul_of_pos_left a hc) e
  induction r using RunC.rec (motive_2 := fun k T n A m y _ => ∀ {ρ U N V M Y}, Bare o ρ → Emb o ρ T U →
      Emb o ρ A V → 2 ≤ n → n ≤ m → n ≤ N → c*m ≤ M → SweepG o k U N V M Y → c*y ≤ Y ∧ m ≤ y) with
  | zero =>
    intro ρ U N Y _ _ hn e r
    cases r; exact ⟨scale (by omega) hc (by omega) e (Nat.le_refl _),pow_ge hn (by omega)⟩
  | next _ _ ih ig =>
    intro ρ U N Y p e hn l r
    cases r with
    | next a b =>
      obtain ⟨x,x'⟩ := ih p e e hn (Nat.le_refl _) (up l) l a
      obtain ⟨z,z'⟩ := ig p (e.grow p _) (Nat.le_trans hn x') x b
      exact ⟨z,Nat.le_trans x' z'⟩
  | done =>
    rename_i ρ U N V M Y _ _ _ hn nm nN l s
    exact ⟨Nat.le_trans l (advance ho s (by omega) (by have := up l; omega)),Nat.le_refl _⟩
  | reject _ _ ih =>
    rename_i ρ U N V M Y p e q hn nm nN l s
    have mM := up l
    obtain ⟨u,σ,B,X,_,tail,mx,s⟩ := seek q (by omega) (by omega) s
    have hm := pow_ge (Nat.le_trans hn nm) (show 1 ≤ _ from Nat.le_trans (by decide) hn)
    have fin {Z} (a : c*(_^_) ≤ Z) (s : SweepG o _ U N B Z Y) :=
      ih p e tail hn (Nat.le_trans nm hm) nN a s
    cases s with
    | reject _ s =>
      obtain ⟨a,b⟩ := fin (scale (by omega) hc (by omega) (Nat.le_trans l mx) nN) s
      exact ⟨a,Nat.le_trans hm b⟩
    | invoke _ _ g _ s =>
      obtain ⟨a,b⟩ := fin (Nat.le_trans (scale (by omega) hc (by omega) (Nat.le_trans l mx) (by omega)) g) s
      exact ⟨a,Nat.le_trans hm b⟩
  | invoke eq cl mz _ _ ih ig =>
    rename_i ρ U N V M Y p e q hn nm nN l s
    have mM := up l
    obtain ⟨u,σ,B,X,link,tail,mx,s⟩ := seek q (by omega) (by omega) s
    have hm := Nat.le_trans hn nm
    cases s with
    | reject bad _ => exact (disjoint ho (link.gate p eq) bad).elim
    | invoke _ laws _ call s =>
      obtain ⟨τ,pτ,eτ⟩ := link.ret (by omega) p e cl laws
      rw [link.ht] at call
      have z := (ih pτ eτ hm (Nat.le_trans l mx) call).1
      obtain ⟨a,b⟩ := ig p e tail hn (Nat.le_trans nm mz) nN z s
      exact ⟨a,Nat.le_trans mz b⟩

/-- The next empty round is larger by a factor o. -/
theorem gap (ho : 2 ≤ o) (hh : 0 < h) (r : RunC o h [] o y) (R : RunG o (h+1) [] o Y) : o*y ≤ Y := by
  obtain ⟨j,rfl⟩ : ∃ j, h = j+1 := ⟨h-1,by omega⟩
  cases R with
  | next s R =>
    cases s
    cases R with
    | next s R =>
      cases r with
      | next e r =>
        cases e
        obtain ⟨X,l,s⟩ := charge s ho (Nat.le_refl _) (Nat.le_refl _)
        have oo : o*o ≤ X := by
          refine Nat.le_trans ?_ l
          rw [←Nat.pow_two]; exact Nat.pow_le_pow_right (by omega) ho
        cases s
        refine (compare (ρ:=fun _ x => x) ho (by omega) r (fun _ => rfl) ?_ ho oo R).1
        exact Emb.append (T:=[]) .nil (.pair rfl (fun _ => rfl) rfl (fun _ _ _ => rfl) .nil .nil)
end Comparison

section Order
variable [L : Ladder] {o K k : Nat}

def Order (o K : Nat) : Prop := ∀ i j, i < j → j < K → pl o i < pl o j

/-- `Local` on the sweeps really started by the empty round of height K. -/
def Clears (o K : Nat) : Prop :=
  ∀ U N, Visit o K [] o U N → ∀ t ∈ U, t.f (pl o t.k) = pl o t.k → Local o K N U t

end Order
end BBZ.DOne.Port384
