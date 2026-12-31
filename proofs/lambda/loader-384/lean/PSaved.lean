-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import PGap
set_option autoImplicit false
namespace BBZ.DOne.Port384
open Udigit (tm Later tm_lt tm_zero tm_two)
open Phys

section Tables
variable [L : Ladder] {o K h n m x z i j : Nat} {T U A C : Tab} {t : Row}

/-- Names of saved tables at every depth. -/
inductive Dn (o : Nat) : Tab → Nat → Nat → Prop where
  | here {T : Tab} {t : Row} {z i : Nat} : t ∈ T → Nam o t.src z i → Dn o T z i
  | deep {T : Tab} {t : Row} {z i : Nat} : t ∈ T → Dn o t.src z i → Dn o T z i

/-- In every nested table the first row was saved over the empty table. -/
inductive Head : Tab → Prop where
  | mk {T : Tab} : (∀ t C, T = t::C → t.src = []) → (∀ t ∈ T, Head t.src) → Head T
omit L in
theorem Head.first (d : Head T) : ∀ t C, T = t::C → t.src = [] := by cases d; assumption
omit L in
theorem Head.sub (d : Head T) : ∀ t ∈ T, Head t.src := by cases d; assumption

def Lead (o : Nat) (T : Tab) : Prop := ∃ t C, T = t::C ∧ t.f (pl o t.k) = pl o t.k

theorem dn_nil (e : Dn o [] z i) : False := by
  cases e with
  | here m _ => cases m
  | deep m _ => cases m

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

theorem put_dn (e : Dn o (put h T) z i) : Dn o T z i ∨ Nam o T z i := by
  cases e with
  | here m q =>
    rcases List.mem_append.mp m with m|m
    · exact .inl (.here m q)
    · cases List.mem_singleton.mp m; exact .inr q
  | deep m q =>
    rcases List.mem_append.mp m with m|m
    · exact .inl (.deep m q)
    · cases List.mem_singleton.mp m; exact .inl q

theorem glue_dn {u : Nat → Nat} (ht : t ∈ T) (e : Dn o (glue t.src T u) z i) : Dn o T z i := by
  cases e with
  | here m q =>
    rcases List.mem_append.mp m with m|m
    · exact .deep ht (.here m q)
    · obtain ⟨a,m',rfl⟩ := List.mem_map.mp m; exact .here (t:=a) m' q
  | deep m q =>
    rcases List.mem_append.mp m with m|m
    · exact .deep ht (.deep m q)
    · obtain ⟨a,m',rfl⟩ := List.mem_map.mp m; exact .deep (t:=a) m' q

omit L in
theorem Head.put (d : Head T) (h : Nat) : Head (put h T) := by
  refine .mk ?_ ?_
  · intro t C e
    cases T with
    | nil =>
      have e' : [Row.mk h [] id] = t::C := e
      injection e' with a _; rw [← a]; rfl
    | cons s T =>
      have e' : s::(T ++ [Row.mk h (s::T) id]) = t::C := e
      injection e' with a _; rw [← a]; exact d.first s T rfl
  · intro t m
    rcases List.mem_append.mp m with m|m
    · exact d.sub t m
    · cases List.mem_singleton.mp m; exact d

omit L in
theorem Head.glue {u : Nat → Nat} (d : Head T) (ht : t ∈ T) : Head (glue t.src T u) := by
  refine .mk ?_ ?_
  · intro s C e
    have e' : t.src ++ T.map (Row.shift u) = s::C := e
    cases hs : t.src with
    | cons a S =>
      rw [hs] at e'
      injection e' with p _; rw [← p]
      exact (d.sub t ht).first a S hs
    | nil =>
      rw [hs] at e'
      cases T with
      | nil => cases ht
      | cons a T =>
        have e'' : Row.shift u a :: T.map (Row.shift u) = s::C := e'
        injection e'' with p _; rw [← p]
        exact d.first a T rfl
  · intro s m
    rcases List.mem_append.mp m with m|m
    · exact (d.sub t ht).sub s m
    · obtain ⟨a,m',rfl⟩ := List.mem_map.mp m; exact d.sub a m'

theorem sweep_big (ho : 2 ≤ o) (hn : 2 ≤ n) (ne : A ≠ []) (s : SweepG o h T n A n m) : n^n ≤ m := by
  have nn : n ≤ n^n := Driver.pow_ge hn (by omega)
  cases A with
  | nil => exact (ne rfl).elim
  | cons t A =>
    cases s with
    | reject _ a => exact advance ho a hn (by omega)
    | invoke _ _ c _ a => exact Nat.le_trans c (advance ho a hn (by omega))

end Tables

section Global
variable [L : Ladder] {o K h n N : Nat} {T U : Tab}

theorem Nam.lift {x j : Nat} (e : Nam o U x j) : ∀ {J : JTab}, lt J = U → ∃ y, JNam o J x y j := by
  induction e with
  | tag m =>
    rintro J rfl
    obtain ⟨t,m',rfl⟩ := lt_inv m
    exact ⟨_,.tag (t:=t) m'⟩
  | image m _ ih =>
    rintro J rfl
    obtain ⟨t,m',rfl⟩ := lt_inv m
    obtain ⟨y,e⟩ := ih (J:=t.src) rfl
    exact ⟨_,.image (t:=t) m' e⟩

/-- `Inv.ret` with the origin of every physical name. -/
theorem Inv.back {J : JTab} {t : JRow} (ho : 2 ≤ o) (hK : K ≤ o) (g : Good o K) (v : Inv o K J) (ht : t ∈ J)
    (hn : 0 < n) (pn : ∃ a, n = o^a) (op : tg o t = pl o t.k) (loc : Local o K n (lt J) (lr t)) :
    ∃ q : Nat → Nat, Inv o K (jret (pop o n t) q J t) ∧ Laws o n (lr t) ∧
      ∀ {x y j}, JNam o (jret (pop o n t) q J t) x y j → Nam o (lt t.src) x j ∨
        (x = pl o j ∧ Nam o (lt J) x j) ∨ ∃ a, x = n*a ∧ Nam o (lt J) a j := by
  obtain ⟨B,b⟩ := v.bound
  obtain ⟨M,f,l⟩ := budget ho B
  have b' := b.relax l
  have gop' : gg o t = gl o t.k := (v.deep.flat.own (.tag ht)).mp op
  obtain ⟨_,vd,bd⟩ := ghost_edge (h:=0) ho f b' v.valid ht gop' (pop o n t)
  refine ⟨_,⟨.mk (flat_ret ho hK g v.deep v.valid b' ht loc f hn pn) ?_,vd,_,bd⟩,
    laws_ok ho hK g v.deep v.valid ht,?_⟩
  · intro s m
    rcases List.mem_append.mp m with m|m
    · exact (v.deep.sub ht).sub m
    · obtain ⟨a,m',rfl⟩ := List.mem_map.mp m
      exact v.deep.sub (t:=a) m'
  · intro x y j e0
    have k := kinds_ret ho hK g v.deep v.valid b' ht loc e0
    clear e0
    cases k with
    | old e => exact .inl e.phys
    | keep e _ => exact .inr (.inl ⟨rfl,e.phys⟩)
    | new e _ _ => exact .inr (.inr ⟨_,rfl,e.phys⟩)

theorem reach_later {H : Nat} (r : Reach o H U N h T n) (p : Later o 0 N) : Later o 0 n := by
  induction r with
  | root => exact p
  | next _ s ih => exact sweep_later s ih ih
  | invoke _ _ s _ _ ih => exact sweep_later s ih ih

omit L in
theorem later_ge (ho : 2 ≤ o) (p : Later o 0 n) : Time o n ∧ o ≤ n := by
  obtain ⟨s,_,rfl⟩ := p
  refine ⟨⟨s,rfl⟩,?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.zero_le s) with r|r
  · rw [← r,tm_zero]; exact Nat.le_refl _
  · have := tm_lt ho r; rw [tm_zero] at this; omega

end Global
end BBZ.DOne.Port384
