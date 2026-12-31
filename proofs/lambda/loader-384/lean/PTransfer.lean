-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import PGhost
set_option autoImplicit false
namespace BBZ.DOne.Port384
open Phys

section
variable [L : Ladder]
variable {o K n m x y h j : Nat} {T J : JTab} {t : JRow}

/-- The sweeps that a call really starts. Only FINISHED earlier runs are mentioned, so this can be stated
    before the call is known to end. The last two indices are the table and entry counter of the sweep. -/
inductive Visit (o : Nat) : Nat → Tab → Nat → Tab → Nat → Prop where
  | here {h : Nat} {T : Tab} {n : Nat} : Visit o (h+1) T n T n
  | grow {h : Nat} {T : Tab} {n m : Nat} {U : Tab} {N : Nat} : SweepG o h T n T n m →
      Visit o h (put h T) m U N → Visit o (h+1) T n U N
  | ret {h : Nat} {T A C : Tab} {t : Row} {n m : Nat} {U : Tab} {N : Nat} : T = A ++ t::C →
      SweepG o h T n A n m → t.f (pl o t.k) = pl o t.k →
      Visit o t.k (ret o n T t) m U N → Visit o (h+1) T n U N

theorem sweep_append {k : Nat} {T A C : Tab} (s : SweepG o k T n A m x) (r : SweepG o k T n C x y) :
    SweepG o k T n (A++C) m y := by
  induction A generalizing m with
  | nil => cases s; exact r
  | cons t A ih =>
    cases s with
    | reject a b => exact .reject a (ih b)
    | invoke a b c d e => exact .invoke a b c d (ih e)

theorem large (ho : 2 ≤ o) {T : Tab} (ne : T ≠ []) (hn : 2 ≤ n) (r : RunG o (h+1) T n y) : n^n ≤ y := by
  cases r with
  | next s r =>
    have nn : n ≤ n^n := Driver.pow_ge hn (by omega)
    rename_i m
    have b : n^n ≤ m := by
      cases T with
      | nil => exact (ne rfl).elim
      | cons t T =>
        cases s with
        | reject _ a => exact advance ho a hn (by omega)
        | invoke _ _ c _ a => exact Nat.le_trans c (advance ho a hn (by omega))
    exact Nat.le_trans b (progress ho r (by omega))

structure Inv (o K : Nat) (T : JTab) : Prop where
  deep : Deep o K T
  valid : Tow.Valid o (rt T)
  bound : ∃ B, Tow.Bound o B (rt T)

theorem Inv.empty (ho : 2 ≤ o) : Inv o K [] := by
  have none {x y j} (e : JNam o ([] : JTab) x y j) : False := by
    cases e with
    | tag m => cases m
    | image m _ => cases m
  have e : rt [] = [] := by rw [rt]
  refine ⟨.mk ⟨?_,?_,?_,?_,?_,?_⟩ (fun _ m => nomatch m),e ▸ Tow.Valid.empty o,_,e ▸ Tow.Bound.empty ho⟩
  all_goals intros; exact (none (by assumption)).elim

theorem put_name (e : JNam o (jput h T) x y j) : JNam o T x y j ∨ (x = pl o h ∧ y = gl o h ∧ j = h) := by
  cases e with
  | tag m =>
    rcases List.mem_append.mp m with m|m
    · exact .inl (.tag m)
    · cases List.mem_singleton.mp m; exact .inr ⟨rfl,rfl,rfl⟩
  | image m q =>
    rcases List.mem_append.mp m with m|m
    · exact .inl (.image m q)
    · cases List.mem_singleton.mp m; exact .inl q

theorem Inv.grow (ho : 2 ≤ o) (hK : K ≤ o) (g : Good o K) (v : Inv o K T) (pos : 0 < h) (l : h < K) :
    Inv o K (jput h T) := by
  obtain ⟨B,b⟩ := v.bound
  have D := v.deep.flat
  have pure {x y j} (e : JNam o T x y j) : x = pl o h ↔ y = gl o h := by
    have jk := D.lt e
    constructor
    · intro q; have r := D.other e l q; subst r; exact (D.own e).mp q
    · intro q
      have ty := (b (e.use ho)).1
      rw [q] at ty
      have r := glev_inj (by omega) (by omega) (ty.unique ho (.born (Phys.lev_lt ho h)))
      subst r; exact (D.own e).mpr q
  refine ⟨.mk ⟨?_,?_,?_,?_,?_,?_⟩ ?_,?_,B,?_⟩
  · intro x y j z w i e e'
    rcases put_name e with a|⟨rfl,rfl,rfl⟩ <;> rcases put_name e' with c|⟨rfl,rfl,rfl⟩
    · exact D.inj a c
    · exact pure a
    · rw [eq_comm,pure c,eq_comm]
    · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · intro x y j e
    rcases put_name e with a|⟨rfl,rfl,rfl⟩
    · exact D.own a
    · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · intro x y j e
    rcases put_name e with a|⟨rfl,rfl,rfl⟩
    · exact D.low a
    · exact Nat.le_refl _
  · intro x y j e
    rcases put_name e with a|⟨rfl,rfl,rfl⟩
    · exact D.pow a
    · exact g.pow _ l
  · intro x y j i e hi q
    rcases put_name e with a|⟨rfl,rfl,rfl⟩
    · exact D.other a hi q
    · rcases Nat.lt_trichotomy i j with c|c|c
      · have := g.mono c l; omega
      · exact c
      · have := g.mono c hi; omega
  · intro x y j e
    rcases put_name e with a|⟨rfl,rfl,rfl⟩
    · exact D.lt a
    · exact l
  · intro s m
    rcases List.mem_append.mp m with m|m
    · exact v.deep.sub m
    · cases List.mem_singleton.mp m; exact v.deep
  · rw [rt_put]; exact v.valid.grow pos (by omega)
  · rw [rt_put]; exact b.grow h

/-- Everything needed for one return: an edge, the invariant again, and the two laws. -/
theorem Inv.ret (ho : 2 ≤ o) (hK : K ≤ o) (g : Good o K) (v : Inv o K T) (ht : t ∈ T)
    (hn : 0 < n) (pn : ∃ a, n = o^a) (op : tg o t = pl o t.k) (loc : Local o K n (lt T) (lr t)) :
    ∃ q : Nat → Nat, GChild o ⟨t.k,rt (jret (pop o n t) q T t)⟩ ⟨h+1,rt T⟩ ∧
      Inv o K (jret (pop o n t) q T t) ∧ Laws o n (lr t) := by
  obtain ⟨B,b⟩ := v.bound
  obtain ⟨N,f,l⟩ := budget ho B
  have b' := b.relax l
  have gop' : gg o t = gl o t.k := (v.deep.flat.own (.tag ht)).mp op
  obtain ⟨e,vd,bd⟩ := ghost_edge (h:=h) ho f b' v.valid ht gop' (pop o n t)
  refine ⟨_,e,⟨.mk (flat_ret ho hK g v.deep v.valid b' ht loc f hn pn) ?_,vd,_,bd⟩,
    laws_ok ho hK g v.deep v.valid ht⟩
  intro s m
  rcases List.mem_append.mp m with m|m
  · exact (v.deep.sub ht).sub m
  · obtain ⟨a,m',rfl⟩ := List.mem_map.mp m
    exact v.deep.sub (t:=a) m'

theorem closed (ho : 2 ≤ o) (g : Good o K) (d : Flat o K T) (ht : t ∈ T) (ne : tg o t ≠ pl o t.k) :
    2 * pl o t.k ≤ tg o t := by
  have low := d.low (.tag ht)
  obtain ⟨a,p⟩ := d.pow (.tag ht)
  obtain ⟨c,q⟩ := g.pow _ (d.lt (.tag ht))
  rw [p,q] at low ne ⊢
  have l : c < a := by
    refine Nat.lt_of_not_ge fun h => ne ?_
    exact Nat.le_antisymm (Nat.pow_le_pow_right (by omega) h) low
  have s := Nat.pow_le_pow_right (show 0 < o by omega) (show c+1 ≤ a from l)
  rw [Nat.pow_succ] at s
  have := Nat.mul_le_mul_left (o^c) ho
  omega

/-- TRANSFER. An accessible ghost node gives a finished physical run, if `Local` holds at every accepted
    row of every sweep that the physical call really starts. -/
theorem transfer (ho : 2 ≤ o) (hK : K ≤ o) (g : Good o K) {z : Node} (acc : Acc (GChild o) z) :
    ∀ (J : JTab) (n : Nat), z.tab = rt J → z.ht ≤ K → (0 < z.ht → Inv o K J) → 2 ≤ n → (∃ a, n = o^a) →
    (∀ U N, Visit o z.ht (lt J) n U N → ∀ t ∈ U, t.f (pl o t.k) = pl o t.k → Local o K N U t) →
    ∃ y, RunG o z.ht (lt J) n y ∧ ∃ a, y = o^a := by
  induction acc with
  | intro z _ ih =>
    intro J n ez hz inv hn pn vis
    obtain ⟨h,T⟩ := z
    change T = rt J at ez
    subst ez
    cases h with
    | zero =>
      obtain ⟨a,p⟩ := pn
      exact ⟨_,.zero,a*o,by rw [Nat.pow_mul,← p]⟩
    | succ h =>
      have I := inv (Nat.succ_pos _)
      have sw : ∀ (C A : JTab) (m : Nat), J = A ++ C → SweepG o h (lt J) n (lt A) n m → 2 ≤ m →
          (∃ a, m = o^a) → ∃ y, SweepG o h (lt J) n (lt C) m y ∧ 2 ≤ y ∧ ∃ a, y = o^a := by
        intro C
        induction C with
        | nil => intro A m _ _ hm pm; exact ⟨m,by rw [lt]; exact .done,hm,pm⟩
        | cons t C next =>
          intro A m eq pre hm pm
          have ht : t ∈ J := by rw [eq]; exact List.mem_append_right _ (.head _)
          have eq' : J = (A++[t]) ++ C := by rw [eq]; simp
          have cut : lt J = lt A ++ lr t :: lt C := by
            rw [eq,lt_map,List.map_append,List.map_cons,← lt_map,← lt_map]
          have cons : lt (t::C) = lr t :: lt C := by rw [lt_map,lt_map]; rfl
          have snoc : lt (A++[t]) = lt A ++ [lr t] := by rw [lt_map,lt_map,List.map_append]; rfl
          by_cases op : tg o t = pl o t.k
          · have loc := vis (lt J) n .here (lr t) (lt_mem ht) op
            obtain ⟨q,e,I',w⟩ := I.ret (h:=h) ho hK g ht (by omega) pn op loc
            have e1 : lt (jret (pop o n t) q J t) = ret o n (lt J) (lr t) := lt_ret
            have kt : t.k < K := I.deep.flat.lt (.tag ht)
            obtain ⟨y,r,py⟩ := ih _ e _ m rfl (Nat.le_of_lt kt) (fun _ => I') hm pm (by
              intro U N v
              rw [e1] at v
              exact vis U N (.ret cut pre op v))
            rw [e1] at r
            change RunG o t.k _ m y at r
            have pos : 0 < t.k := I.valid.pos (rt_mem ht)
            have bg : m^m ≤ y := by
              obtain ⟨k,hk⟩ : ∃ k, t.k = k+1 := ⟨t.k-1,by omega⟩
              rw [hk] at r
              refine large ho ?_ hm r
              unfold Phys.ret glue
              exact List.append_ne_nil_of_right_ne_nil _ (by
                rw [cut]; simp)
            have hy : 2 ≤ y := Nat.le_trans hm (progress ho r hm)
            have step : SweepG o h (lt J) n [lr t] m y := .invoke op w bg r .done
            obtain ⟨x,s,hx,px⟩ := next (A++[t]) y eq' (by rw [snoc]; exact sweep_append pre step) hy py
            exact ⟨x,by rw [cons]; exact .invoke op w bg r s,hx,px⟩
          · have c := closed ho g I.deep.flat ht op
            have hy : 2 ≤ m^n := Nat.le_trans hm (Driver.pow_ge hm (by omega))
            have py : ∃ a, m^n = o^a := by
              obtain ⟨a,p⟩ := pm; exact ⟨a*n,by rw [Nat.pow_mul,← p]⟩
            have step : SweepG o h (lt J) n [lr t] m (m^n) := .reject c .done
            obtain ⟨x,s,hx,px⟩ := next (A++[t]) _ eq' (by rw [snoc]; exact sweep_append pre step) hy py
            exact ⟨x,by rw [cons]; exact .reject c s,hx,px⟩
      obtain ⟨m,s,hm,pm⟩ := sw J [] n rfl (by rw [lt]; exact .done) hn pn
      have e1 : lt (jput h J) = put h (lt J) := lt_put h
      have edge : GChild o ⟨h,rt (jput h J)⟩ ⟨h+1,rt J⟩ := by
        rw [rt_put]; exact @Phys.Virt.Child.grow Tow.tower o _ h
      have hk : h < K := hz
      obtain ⟨y,r,py⟩ := ih _ edge (jput h J) m rfl (Nat.le_of_lt hk) (fun p => I.grow ho hK g p hk) hm pm (by
        intro U N v
        rw [e1] at v
        exact vis U N (.grow s v))
      rw [e1] at r
      exact ⟨y,.next s r,py⟩

theorem run_pow {U : Tab} (r : RunG o h U n y) (p : ∃ a, n = o^a) : ∃ a, y = o^a := by
  have up {m n : Nat} (p : ∃ a, m = o^a) : ∃ a, m^n = o^a := by
    obtain ⟨a,p⟩ := p; exact ⟨a*n,by rw [Nat.pow_mul,← p]⟩
  induction r using RunG.rec
    (motive_2 := fun _ _ _ _ m y _ => (∃ a, m = o^a) → ∃ a, y = o^a) with
  | zero => exact up p
  | next _ _ ih ig => exact ig (ih p)
  | done => rename_i p; exact p
  | reject _ _ ih => rename_i p; exact ih (up p)
  | invoke _ _ _ _ _ ih ig => rename_i p; exact ig (ih p)
end
end BBZ.DOne.Port384
