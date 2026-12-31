-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import PGap
set_option autoImplicit false
namespace BBZ.DOne.Port384.Tiny
open Phys

section
variable [L : Ladder]
variable {o K h n m N x y z i j : Nat} {T U A : Tab} {t s r : Row}

abbrev Live (o : Nat) (t : Row) : Prop := t.f (pl o t.k) = pl o t.k


def Miss (o : Nat) (t : Row) (x : Nat) : Prop := ∀ s ∈ t.src, t.k < s.k → t.f (s.f (pl o s.k)) ≠ x

/-- The clause `fresh` of `Local`, alone. -/
def FreshAt (o K n : Nat) (T : Tab) (t : Row) : Prop := ∀ x j, Nam o T x j → pl o t.k ≤ x → Miss o t x →
  (∀ z i, Nam o t.src z i → n*x ≠ z) ∧ ∀ i, i < K → n*x ≠ pl o i

/-- `small`: against open rows of the table itself. `floor`: against EVERY row, for its own saved table. -/
structure Tame (o K : Nat) (T : Tab) : Prop where
  pow : ∀ {x j}, Nam o T x j → ∃ a, x = o^a
  low : ∀ {x j}, Nam o T x j → pl o j ≤ x
  rng : ∀ {x j}, Nam o T x j → 0 < j ∧ j < K
  uniq : ∀ {x i j}, Nam o T x i → Nam o T x j → i = j
  other : ∀ {x j i}, Nam o T x j → i < K → x = pl o i → i = j
  small : ∀ {t x j}, t ∈ T → Live o t → Nam o T x j → x ≠ pl o j → pl o t.k ≤ x
  floor : ∀ {t x j}, t ∈ T → Nam o t.src x j → x ≠ pl o j → pl o t.k ≤ x

/-- Saved tables are tame at every depth, and their open rows are paid for by the counter. -/
inductive Hist (o K n : Nat) : Tab → Prop where
  | mk {T : Tab} : Tame o K T → (∀ t ∈ T, Hist o K n t.src) →
      (∀ t ∈ T, ∀ s ∈ t.src, Live o s → pl o s.k ≤ n) → Hist o K n T

theorem Hist.tame (d : Hist o K n T) : Tame o K T := by cases d; assumption
theorem Hist.sub (d : Hist o K n T) (e : t ∈ T) : Hist o K n t.src := by cases d with | mk _ a _ => exact a t e
theorem Hist.paid (d : Hist o K n T) (e : t ∈ T) (m : s ∈ t.src) (l : Live o s) : pl o s.k ≤ n := by
  cases d with | mk _ _ a => exact a t e s m l
theorem Hist.up (d : Hist o K n T) (l : n ≤ m) : Hist o K m T := by
  induction d with
  | mk a _ c ih => exact .mk a ih fun t e s q p => Nat.le_trans (c t e s q p) l

theorem put_nam (e : Nam o (put h T) x j) : Nam o T x j ∨ (x = pl o h ∧ j = h) := by
  cases e with
  | tag m =>
    rcases List.mem_append.mp m with m|m
    · exact .inl (.tag m)
    · cases List.mem_singleton.mp m; exact .inr ⟨rfl,rfl⟩
  | image m q =>
    rcases List.mem_append.mp m with m|m
    · exact .inl (.image m q)
    · cases List.mem_singleton.mp m; exact .inl q

theorem glue_nam {S : Tab} {u : Nat → Nat} (e : Nam o (glue S T u) x j) :
    Nam o S x j ∨ ∃ a, Nam o T a j ∧ x = u a := by
  cases e with
  | tag m =>
    rcases List.mem_append.mp m with m|m
    · exact .inl (.tag m)
    · obtain ⟨a,m',rfl⟩ := List.mem_map.mp m
      exact .inr ⟨_,.tag (t:=a) m',rfl⟩
  | image m q =>
    rcases List.mem_append.mp m with m|m
    · exact .inl (.image m q)
    · obtain ⟨a,m',rfl⟩ := List.mem_map.mp m
      exact .inr ⟨_,.image (t:=a) m' q,rfl⟩

/-- A kept name is bare and below the actor. A new name is a product and is fresh. -/
def Moved (o K n : Nat) (T : Tab) (t : Row) (x j : Nat) : Prop :=
  (Nam o T x j ∧ x = pl o j ∧ x < pl o t.k) ∨
  ∃ y, Nam o T y j ∧ pl o t.k ≤ y ∧ x = n*y ∧ (∀ z i, Nam o t.src z i → x ≠ z) ∧ ∀ i, i < K → x ≠ pl o i

abbrev act (o n : Nat) (t : Row) : Nat → Nat := prename o n (sh o t) (pl o t.k)

/-- What an accepted row does to one name. Restoring gives the tag of a saved row of the SAME height. -/
theorem act_kind (ho : 2 ≤ o) (g : Good o K) (d : Tame o K T) (ht : t ∈ T) (op : Live o t)
    (f : FreshAt o K n T t) (e : Nam o T x j) :
    (∃ s ∈ t.src, act o n t x = s.f (pl o s.k) ∧ j = s.k) ∨ Moved o K n T t (act o n t x) j := by
  have test {s : Row} (m : s ∈ t.src) : pmatch o (sh o t) (pl o t.k) x (sh o s) ↔
      t.f (s.f (pl o s.k)) = x ∧ t.k < s.k := by
    have a := Nam.image ht (Nam.tag (o:=o) m)
    have q := Tow.phit (i:=pl o t.k) ho (d.pow e) (d.pow a) (d.low a)
    simp only [gt_iff_lt] at q
    rw [g.iff (d.rng (.tag ht)).2 (d.rng a).2] at q
    exact q
  rcases prename_spec o n (sh o t) (pl o t.k) x with ⟨none,q⟩|⟨r,m,hit,q⟩
  · have miss : Miss o t x := fun s m l eq => none _ (submem o m) ((test m).mpr ⟨eq,l⟩)
    right
    by_cases c : x < pl o t.k
    · have b : x = pl o j := Decidable.byContradiction fun b => by have := d.small ht op e b; omega
      have q : act o n t x = x := q.trans (ite_eq_left c)
      rw [q]; exact .inl ⟨e,b,c⟩
    · have q : act o n t x = n*x := q.trans (ite_eq_right c)
      obtain ⟨a,b⟩ := f x j e (Nat.le_of_not_lt c) miss
      rw [q]; exact .inr ⟨x,e,Nat.le_of_not_lt c,rfl,a,b⟩
  · rw [sh_src,shade_map] at m
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
    obtain ⟨eq,_⟩ := (test ms).mp hit
    have a := Nam.image ht (Nam.tag (o:=o) ms)
    rw [eq] at a
    exact .inl ⟨s,ms,q,d.uniq e a⟩

theorem ret_kind (ho : 2 ≤ o) (g : Good o K) (d : Tame o K T) (ht : t ∈ T) (op : Live o t)
    (f : FreshAt o K n T t) (e : Nam o (ret o n T t) x j) : Nam o t.src x j ∨ Moved o K n T t x j := by
  rcases glue_nam e with e1|⟨a,e1,rfl⟩
  · exact .inl e1
  · rcases act_kind ho g d ht op f e1 with ⟨s,m,q,rfl⟩|q
    · left
      change Nam o t.src (act o n t a) s.k
      rw [q]; exact .tag m
    · exact .inr q

theorem Tame.ret (ho : 2 ≤ o) (g : Good o K) (hn : 0 < n) (pn : ∃ a, n = o^a) (d : Tame o K T)
    (S : Tame o K t.src) (ht : t ∈ T) (op : Live o t) (f : FreshAt o K n T t)
    (paid : ∀ s ∈ t.src, Live o s → pl o s.k ≤ n) : Tame o K (ret o n T t) := by
  have k {x j} (e : Nam o (Phys.ret o n T t) x j) := ret_kind ho g d ht op f e
  have I0 : 0 < pl o t.k := Ladder.pos ho
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x j e
    rcases k e with e1|⟨e1,_,_⟩|⟨y,e1,_,rfl,_,_⟩
    · exact S.pow e1
    · exact d.pow e1
    · obtain ⟨a,p⟩ := pn
      obtain ⟨c,q⟩ := d.pow e1
      exact ⟨a+c,by rw [p,q,Nat.pow_add]⟩
  · intro x j e
    rcases k e with e1|⟨e1,_,_⟩|⟨y,e1,_,rfl,_,_⟩
    · exact S.low e1
    · exact d.low e1
    · exact Nat.le_trans (d.low e1) (Nat.le_mul_of_pos_left _ hn)
  · intro x j e
    rcases k e with e|⟨e,_,_⟩|⟨y,e,_,_,_,_⟩
    · exact S.rng e
    · exact d.rng e
    · exact d.rng e
  · intro x i j e e'
    rcases k e with e|⟨e,p,_⟩|⟨y,e,_,p,a,b⟩ <;> rcases k e' with e'|⟨e',p',_⟩|⟨y',e',_,p',a',b'⟩
    · exact S.uniq e e'
    · exact (S.other e (d.rng e').2 p').symm
    · exact (a' _ _ e rfl).elim
    · exact S.other e' (d.rng e).2 p
    · exact d.uniq e e'
    · exact (b' _ (d.rng e).2 p).elim
    · exact (a _ _ e' rfl).elim
    · exact (b _ (d.rng e').2 p').elim
    · have : y = y' := Nat.eq_of_mul_eq_mul_left hn (p.symm.trans p')
      subst this; exact d.uniq e e'
  · intro x j i e l q
    rcases k e with e|⟨e,_,_⟩|⟨y,e,_,_,_,b⟩
    · exact S.other e l q
    · exact d.other e l q
    · exact (b _ l q).elim
  · intro r x j m live e ne
    have tall : ∀ s ∈ t.src, Live o s → pl o s.k ≤ x := by
      intro s ms ls
      rcases k e with e|⟨_,p,_⟩|⟨y,_,l,p,_,_⟩
      · exact S.small ms ls e ne
      · exact (ne p).elim
      · have := paid s ms ls
        have := Nat.le_mul_of_pos_right n (show 0 < y by omega)
        omega
    rcases List.mem_append.mp m with m|m
    · exact tall r m live
    · obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
      have live : act o n t (r.f (pl o r.k)) = pl o r.k := live
      change pl o r.k ≤ x
      rcases act_kind ho g d ht op f (.tag mr) with ⟨s,ms,q,hk⟩|⟨_,_,l⟩|⟨_,_,_,_,_,b⟩
      · rw [live,hk] at q
        rw [hk]; exact tall s ms q.symm
      · rw [live] at l
        rcases k e with e|⟨_,p,_⟩|⟨y,_,l',p,_,_⟩
        · have := d.floor ht e ne; omega
        · exact (ne p).elim
        · have := Nat.le_mul_of_pos_left y hn; omega
      · exact (b _ (d.rng (.tag mr)).2 live).elim
  · intro r x j m e ne
    rcases List.mem_append.mp m with m|m
    · exact S.floor m e ne
    · obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
      exact d.floor (t:=r) mr e ne

/-- State of a call at height h with counter n. -/
structure State (o K h n : Nat) (T : Tab) : Prop where
  hist : Hist o K n T
  floor : ∀ {i x j}, i < K → i ≤ h → Nam o T x j → x ≠ pl o j → pl o i ≤ x
  ge : o ≤ n
  pow : ∃ a, n = o^a

theorem State.root (o K : Nat) : State o K K o [] := by
  refine ⟨.mk ⟨?_,?_,?_,?_,?_,?_,?_⟩ (fun _ m => nomatch m) (fun _ m => nomatch m),?_,Nat.le_refl _,1,
    (Nat.pow_one o).symm⟩
  · intro _ _ e; exact (nam_nil e).elim
  · intro _ _ e; exact (nam_nil e).elim
  · intro _ _ e; exact (nam_nil e).elim
  · intro _ _ _ e; exact (nam_nil e).elim
  · intro _ _ _ e; exact (nam_nil e).elim
  · intro _ _ _ m; cases m
  · intro _ _ _ m; cases m
  · intro _ _ _ _ _ e; exact (nam_nil e).elim

theorem sweep_pow {k : Nat} (s : SweepG o k T n A m y) (p : ∃ a, m = o^a) : ∃ a, y = o^a := by
  induction A generalizing m with
  | nil => cases s; exact p
  | cons t A ih =>
    cases s with
    | reject _ s => obtain ⟨a,p⟩ := p; exact ih s ⟨a*n,by rw [Nat.pow_mul,←p]⟩
    | invoke _ _ _ r s => exact ih s (run_pow r p)


theorem State.ret (ho : 2 ≤ o) (g : Good o K) (st : State o K h n T) (ht : t ∈ T) (op : Live o t)
    (f : FreshAt o K n T t) (nm : n ≤ m) (pm : ∃ a, m = o^a) : State o K t.k m (ret o n T t) := by
  have d := st.hist.tame
  have hn : 0 < n := by have := st.ge; omega
  have S := st.hist.sub ht
  refine ⟨.mk (d.ret ho g hn st.pow S.tame ht op f fun s m l => st.hist.paid ht m l) ?_ ?_,?_,
    Nat.le_trans st.ge nm,pm⟩
  · intro r m
    rcases List.mem_append.mp m with m|m
    · exact (S.sub m).up nm
    · obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
      exact (st.hist.sub (t:=r) mr).up nm
  · intro r m u mu lu
    rcases List.mem_append.mp m with m|m
    · exact Nat.le_trans (S.paid m mu lu) nm
    · obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
      exact Nat.le_trans (st.hist.paid (t:=r) mr mu lu) nm
  · intro i x j a b e ne
    have kt := (d.rng (.tag ht)).2
    have le : pl o i ≤ pl o t.k := by
      rcases Nat.lt_or_eq_of_le b with c|c
      · exact Nat.le_of_lt (g.mono c kt)
      · rw [c]; exact Nat.le_refl _
    refine Nat.le_trans le ?_
    rcases ret_kind ho g d ht op f e with e|⟨_,p,_⟩|⟨y,_,l,p,_,_⟩
    · exact d.floor ht e ne
    · exact (ne p).elim
    · have := Nat.le_mul_of_pos_left y hn; omega

end
end BBZ.DOne.Port384.Tiny
