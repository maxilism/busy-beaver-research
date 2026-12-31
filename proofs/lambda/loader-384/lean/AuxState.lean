-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
-- Adapted from PTiny, PWeak and Band for the auxiliary ladder.
import AuxLabel
set_option autoImplicit false
namespace BBZ.DOne.Port384.Auxiliary
open Phys
open Udigit (tm_zero tm_two tm tm_lt cs as rk as_cs)
variable [L : Ladder] {o K n m y x j z T0 h i d : Nat} {T U A B C : Tab} {t : Row}

section
open Tiny
theorem paid_sweep (ho : 2 ≤ o) (gr : Paid o K) {k : Nat} (s : SweepG o k T n A m y) (hn : 2 ≤ n) (hm : o ≤ m)
    (ne : T ≠ []) (e : t ∈ A) (l : Live o t) (rng : 0 < t.k ∧ t.k < K) : pl o t.k ≤ y := by
  induction A generalizing m with
  | nil => cases e
  | cons u A ih =>
    cases s with
    | reject b s =>
      have p := Driver.pow_ge (show 2 ≤ m by omega) (show 1 ≤ n by omega)
      rcases List.mem_cons.mp e with rfl|e
      · exact (disjoint ho l b).elim
      · exact ih s (by omega) e
    | invoke _ _ _ r s =>
      have p := progress ho r (by omega)
      rcases List.mem_cons.mp e with rfl|e
      · exact Nat.le_trans (gr _ _ _ _ rng.1 rng.2 hm (by
          intro eq
          have eq1 := congrArg List.length eq
          rw [ret,glue_length,List.length_nil] at eq1
          have : 0 < T.length := by cases T with
            | nil => exact (ne rfl).elim
            | cons => simp
          omega) r) (advance ho s hn (by omega))
      · exact ih s (by omega) e

theorem grow_state (ho : 2 ≤ o) (g : Good o K) (gr : Paid o K) (st : State o K (h+1) n T)
    (s : SweepG o h T n T n m) (pos : 0 < h) (l : h < K) : State o K h m (put h T) := by
  have d := st.hist.tame
  have hn := Nat.le_trans ho st.ge
  have nm := advance ho s hn hn
  have base {x j} (e : Nam o T x j) (ne : x ≠ pl o j) : pl o h ≤ x := st.floor l (Nat.le_succ h) e ne
  have name {x j} (e : Nam o (put h T) x j) (ne : x ≠ pl o j) : Nam o T x j := by
    rcases put_nam e with e|⟨rfl,rfl⟩
    · exact e
    · exact (ne rfl).elim
  refine ⟨.mk ⟨?_,?_,?_,?_,?_,?_,?_⟩ ?_ ?_,?_,Nat.le_trans st.ge nm,sweep_pow s st.pow⟩
  · intro x j e
    rcases put_nam e with e|⟨rfl,rfl⟩
    · exact d.pow e
    · exact g.pow _ l
  · intro x j e
    rcases put_nam e with e|⟨rfl,rfl⟩
    · exact d.low e
    · exact Nat.le_refl _
  · intro x j e
    rcases put_nam e with e|⟨rfl,rfl⟩
    · exact d.rng e
    · exact ⟨pos,l⟩
  · intro x i j e e'
    rcases put_nam e with e|⟨p,q⟩ <;> rcases put_nam e' with e'|⟨p',q'⟩
    · exact d.uniq e e'
    · rw [q']; exact (d.other e l p').symm
    · rw [q]; exact d.other e' l p
    · rw [q,q']
  · intro x j i e hi q
    rcases put_nam e with e|⟨rfl,rfl⟩
    · exact d.other e hi q
    · rcases Nat.lt_trichotomy i j with c|c|c
      · have := g.mono c l; omega
      · exact c
      · have := g.mono c hi; omega
  · intro r x j m live e ne
    rcases List.mem_append.mp m with m|m
    · exact d.small m live (name e ne) ne
    · cases List.mem_singleton.mp m; exact base (name e ne) ne
  · intro r x j m e ne
    rcases List.mem_append.mp m with m|m
    · exact d.floor m e ne
    · cases List.mem_singleton.mp m; exact base e ne
  · intro r m
    rcases List.mem_append.mp m with m|m
    · exact (st.hist.sub m).up nm
    · cases List.mem_singleton.mp m; exact st.hist.up nm
  · intro r m u mu lu
    rcases List.mem_append.mp m with m|m
    · exact Nat.le_trans (st.hist.paid m mu lu) nm
    · cases List.mem_singleton.mp m
      exact paid_sweep ho gr s hn st.ge (by rintro rfl;cases mu) mu lu (d.rng (.tag mu))
  · intro i x j a b e ne
    exact st.floor a (by omega) (name e ne) ne

end

section
open Weak
open Ghost384.Saved (Tight Wide quad)
variable (ho : 4 ≤ o) (mk : Built L o K) (hn : 4 ≤ n) (pn : Time o n) (pm : Time o m)
include ho mk hn pn pm

theorem grow_record (v : Record o K T n) (s : SweepG o h T n T n m) (hp : 0 < h) (hk : h < K)
    : Record o K (put h T) m := by
  have nm : n ≤ m := advance (by omega) s (by omega) (by omega)
  have old {x j} (e : Nam o T x j) : Tight m (pl o j) x := by
    obtain ⟨p,l⟩ := v.rng e
    have ne : T ≠ [] := by rintro rfl; exact nam_nil e
    have b := sweep_big (by omega) (by omega) ne s
    have := quad (c:=n) hn (by omega)
    exact (v.cur e).freeze ho pn (mk.time j p l) pm (by omega)
  have rng {x j} (e : Nam o (put h T) x j) : 0 < j ∧ j < K := by
    rcases put_nam e with e|⟨_,rfl⟩
    · exact v.rng e
    · exact ⟨hp,hk⟩
  have fine : ∀ {x j}, Nam o (put h T) x j → Tight m (pl o j) x := by
    intro x j e
    rcases put_nam e with a|⟨rfl,rfl⟩
    · exact old a
    · exact .pure (by omega) (Ladder.pos (by omega))
  refine ⟨v.head.put h,rng,fun e => (fine e).wide (by omega),fun _ => fine,?_⟩
  intro z i e
  rcases put_dn e with a|a
  · obtain ⟨p,l,f⟩ := v.saved a
    exact ⟨p,l,f.mono ho (mk.time i p l) pm nm⟩
  · obtain ⟨p,l⟩ := v.rng a
    exact ⟨p,l,old a⟩

theorem back_record (v : Record o K T n) (eq : T = A ++ t::C) (s : SweepG o h T n A n m)
    (op : t.f (pl o t.k) = pl o t.k)
    (cls : ∀ {x j}, Nam o (Phys.ret o n T t) x j → Nam o t.src x j ∨ (x = pl o j ∧ Nam o T x j) ∨
      ∃ a, x = n*a ∧ Nam o T a j)
    :
    Record o K (Phys.ret o n T t) m := by
  have ht : t ∈ T := by rw [eq]; exact List.mem_append_right _ (.head _)
  have nm : n ≤ m := advance (by omega) s (by omega) (by omega)
  have rng {x j} (e : Nam o (Phys.ret o n T t) x j) : 0 < j ∧ j < K := by
    rcases cls e with a|⟨_,a⟩|⟨_,_,a⟩
    · have := v.saved (.here ht a); exact ⟨this.1,this.2.1⟩
    · exact v.rng a
    · exact v.rng a
  have sv {z i} (e : Dn o (Phys.ret o n T t) z i) : 0 < i ∧ i < K ∧ Tight m (pl o i) z := by
    obtain ⟨p,l,f⟩ := v.saved (glue_dn ht e)
    exact ⟨p,l,f.mono ho (mk.time i p l) pm nm⟩
  have hd : Head (Phys.ret o n T t) := v.head.glue ht
  by_cases ne : A = []
  · subst ne
    cases s
    have ld : Lead o T := ⟨t,C,eq,op⟩
    have src : t.src = [] := v.head.first t C eq
    refine ⟨hd,rng,?_,?_,sv⟩
    · intro x j e
      obtain ⟨p,l⟩ := rng e
      rcases cls e with a|⟨a,_⟩|⟨y,rfl,a⟩
      · rw [src] at a; exact (nam_nil a).elim
      · rw [a]; exact (Tight.pure (by omega) (Ladder.pos (by omega))).wide (by omega)
      · exact (v.tight ld a).push (by omega)
    · rintro ⟨r,D,e,q⟩
      exfalso
      have e' : t.src ++ T.map (Row.shift (prename o n (sh o t) (lab o (lev o t.k)))) = r::D := e
      rw [src,eq] at e'
      have e'' : Row.shift (prename o n (sh o t) (lab o (lev o t.k))) t ::
          C.map (Row.shift (prename o n (sh o t) (lab o (lev o t.k)))) = r::D := e'
      injection e'' with w _
      subst w
      have q' : prename o n (sh o t) (pl o t.k) (t.f (pl o t.k)) = pl o t.k := q
      rw [op,prename,sh_src,src,shade_nil,List.foldl_nil,ite_eq_right (Nat.lt_irrefl _)] at q'
      have pos : 0 < pl o t.k := Ladder.pos (by omega)
      have := Nat.mul_le_mul_right (pl o t.k) (show 2 ≤ n by omega)
      omega
  · have b := sweep_big (by omega) (by omega) ne s
    have cu := quad (c:=n) hn (by omega)
    have fine : ∀ {x j}, Nam o (Phys.ret o n T t) x j → Tight m (pl o j) x := by
      intro x j e
      obtain ⟨p,l⟩ := rng e
      have pa := mk.time j p l
      rcases cls e with a|⟨a,_⟩|⟨y,rfl,a⟩
      · exact (v.saved (.here ht a)).2.2.mono ho pa pm nm
      · rw [a]; exact .pure (by omega) (Ladder.pos (by omega))
      · exact (v.cur a).push ho pn pa pm (by omega)
    exact ⟨hd,rng,fun e => (fine e).wide (by omega),fun _ => fine,sv⟩

end

section
open Spine Band
theorem grow_band (ho : 2 ≤ o) (ord : Order o K) (gr : Paid o K)
    (hn : o ≤ n) (st : Stage o K i (h+1) T n) (s : SweepG o h T n T n m) :
    Stage o K i h (put h T) m := by
  have nm := advance ho s (by omega) (by omega)
  rcases st with ⟨d,b,⟨l,e,rfl,rfl,q⟩,a⟩|⟨d,b,⟨l,e,rfl,rfl,q⟩,a⟩|⟨hi,a,v⟩|⟨l,a⟩
  · have z := shut_sweep ho q.shut s
    rw [CT_length] at z
    have eq : h = K-d-1 := by omega
    subst h
    exact .inr (.inl ⟨d,b,⟨l,rfl,rfl,z,q⟩,a⟩)
  · obtain ⟨_,r⟩ := middle ho q s
    have w : o ≤ tm o (cs o (d+1)) := Nat.le_trans hn
      (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (as_cs d).le))
    have ge := gr (K-d-1) _ _ _ (by omega) (by omega) w (by
      intro eq
      have e1 := congrArg List.length eq
      rw [CT_length,Udigit.rk_succ,List.length_nil] at e1
      omega) r
    have ge' : pl o i ≤ m := by
      rcases Nat.eq_or_lt_of_le b with eq|lt
      · rw [eq]; exact ge
      · exact Nat.le_trans (Nat.le_of_lt (ord i _ lt (by omega))) ge
    have a1 : All o (put (K-d-1) (CT o K d)) (Large o i) :=
      a.put (Q:=Large o i) (fun _ _ z eq => by have := z.1; omega) (fun eq => .inl (by rw [eq]))
    exact .inr (.inr (.inr ⟨ge',a1.put (Q:=Large o i) (fun _ _ z => z) (fun eq => .inl (by rw [eq]))⟩))
  · refine .inr (.inr (.inl ⟨by omega,a.put (Q:=Pattern o i (stamp o K i)) (fun _ _ z => z) (Pattern.bare (by omega)),.inl ?_⟩))
    rcases v with lt|⟨d,e,_,_,rfl,rfl,q⟩
    · omega
    · have z := shut_sweep ho q.shut s
      rw [CT_length] at z
      rw [z]; exact stamp_lt ho e
  · exact .inr (.inr (.inr ⟨by omega,a.put (Q:=Large o i) (fun _ _ z => z) (fun eq => .inl (by rw [eq]))⟩))

end
end BBZ.DOne.Port384.Auxiliary
