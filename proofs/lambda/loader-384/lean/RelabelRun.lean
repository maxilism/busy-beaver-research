-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
-- Lift the local comparison to the entire computation. Visit induction follows PRise.certify.
import RelabelStep
set_option autoImplicit false
namespace BBZ.DOne.Port384.Auxiliary
open Phys
open Udigit (tm)
variable {L M : Ladder} {o h x y n : Nat} {t u s r : Row} {T U A B : Tab}

theorem laws (p : Match L M o) (a : Aligned L M o t u) (v : Sync L M o t.src u.src)
    (d : Floor L o t) (w : @Laws L o n t) : @Laws M o n u := by
  have eq := a.eq
  have ut := (valid_pair p a v).2
  have ho : 2 ≤ o := by have := p.ho;omega
  refine ⟨ut.small,?_,?_⟩
  · intro j l b
    have k : lev o j < u.k := by unfold lev at l ⊢;omega
    have e : @lab M o j = hl M o (lev o j) := by unfold hl;rw [lev_lev b]
    change step M o n u (@lab M o j) = @lab M o j
    rw [e]
    by_cases hi : 2 ≤ lev o j
    · have e' : @lab L o j = hl L o (lev o j) := by unfold hl;rw [lev_lev b]
      have z : step L o n t (@lab L o j) = @lab L o j :=
        @Laws.higher L o n t w j (by rw [eq];exact l) b
      have sm : lev o j < o := by have := ut.small;omega
      rw [e'] at z
      rw [←p.eq _ hi sm,←step_eq p a v d n (p.left.high _ hi sm)]
      exact z
    · have lt : hl M o (lev o j) < hl M o u.k := @Good.mono M o o p.right.ord _ _ k ut.small
      have le : hl M o (lev o j) ≤ hl M o 1 := by
        rcases Nat.lt_or_eq_of_le (show lev o j ≤ 1 by omega) with l'|q
        · exact Nat.le_of_lt (@Good.mono M o o p.right.ord _ _ l' (by omega))
        · rw [q];exact Nat.le_refl _
      rw [keep_small ho p.right ut n le,ite_eq_left lt]
  · intro r m l
    obtain ⟨s,ms,b⟩ := v.exists_left m
    have k : u.k < r.k := by unfold lev at l;omega
    have q := b.eq
    have ls : lev o s.k < lev o t.k := by rw [eq,q];exact l
    have hu := a.pos
    obtain ⟨z,e⟩ := b.high p (by omega)
    obtain ⟨x',f⟩ := a.map.high _ z
    have z' : step L o n t (t.f (tag L o s)) = tag L o s := @Laws.undo L o n t w s ms ls
    change step M o n u (u.f (tag M o r)) = tag M o r
    rw [←e,←f,←step_eq p a v d n x']
    exact z'

section
variable [F : Ladder] {K : Nat}
/-- A synchronized run has exactly the same counter at every sweep boundary. -/
theorem transport (p : Match F M o) (ko : K ≤ o) (g : Good o K) (r : RunG o h T n y) :
    ∀ (J : JTab) (U : Tab), T = lt J → h ≤ K → (0 < h → Inv o K J) →
      (0 < h → Sync F M o T U) → 2 ≤ n → (∃ a, n = o^a) →
      (∀ V N, Visit o h T n V N → ∀ t ∈ V, t.f (pl o t.k) = pl o t.k → Local o K N V t) →
      @RunG M o h U n y := by
  have ho : 2 ≤ o := by have := p.ho; omega
  induction r using RunG.rec
    (motive_2 := fun k T n A m y _ => ∀ (J : JTab) (U B A0 : Tab), T = lt J → T = A0 ++ A →
      SweepG o k T n A0 n m → k < K → Inv o K J → Sync F M o T U → Sync F M o A B →
      2 ≤ n → (∃ a, n = o^a) → 2 ≤ m → (∃ a, m = o^a) →
      (∀ V N, Visit o (k+1) T n V N → ∀ t ∈ V, t.f (pl o t.k) = pl o t.k → Local o K N V t) →
      @SweepG M o k U n B m y) with
  | zero => intros;exact @RunG.zero M _ _ _
  | next s r ih ig =>
    intro J U e hh inv link hn pn vis
    have I := inv (Nat.succ_pos _)
    have S := link (Nat.succ_pos _)
    have hm := Nat.le_trans hn (advance ho s hn hn)
    refine @RunG.next M _ _ _ _ _ _ (ih J U U [] e rfl .done hh I S S hn pn hn pn vis) ?_
    refine ig (jput _ J) _ (by rw [lt_put,e]) (Nat.le_of_lt hh) (fun z => I.grow ho ko g z hh)
      (fun z => S.put z (by omega)) hm (sweep_pow s pn) ?_
    intro V N v
    exact vis V N (.grow s v)
  | done =>
    rename_i J U B A0 e cut pre hk I S link hn pn hm pm vis
    cases link;exact @SweepG.done M _ _ _ _ _
  | reject b s ih =>
    rename_i J U B A0 e cut pre hk I S link hn pn hm pm vis
    cases link with
    | cons a _ tail =>
      refine @SweepG.reject M _ _ _ _ _ _ _ _ ((a.gate p).2 b) (ih J U _ (A0++[_]) e (by rw [cut];simp)
        (sweep_append pre (.reject b .done)) hk I S tail hn pn ?_ (raise_pow pm) vis)
      exact Nat.le_trans hm (Driver.pow_ge hm (by omega))
  | @invoke k T' n' m t0 js z y' op w big r s ih ig =>
    rename_i J U B A0 e cut pre hk I S link hn pn hm pm vis
    cases link with
    | @cons _ u _ B a v tail =>
      have mem : t0 ∈ T' := by rw [cut];exact List.mem_append_right _ (.head _)
      subst e
      obtain ⟨t,ht,rfl⟩ := lt_inv mem
      have loc := vis _ _ .here (lr t) mem op
      obtain ⟨q,_,I',_⟩ := I.ret (h:=0) ho ko g ht (by omega) pn op loc
      have kt : t.k < K := I.deep.flat.lt (.tag ht)
      have hz := progress ho r hm
      have d := floor_inv I ht
      refine @SweepG.invoke M _ _ _ _ _ _ _ _ _ ((a.gate p).1 op) (laws p a v d w) big ?_ ?_
      · rw [←a.eq]
        refine ih _ _ lt_ret.symm (Nat.le_of_lt kt) (fun _ => I') (fun _ => S.ret p a v d hn pn) hm pm ?_
        intro V N z
        exact vis V N (.ret cut pre op z)
      · exact ig J U _ (A0++[_]) rfl (by rw [cut];simp) (sweep_append pre (.invoke op w big r .done)) hk I S tail hn pn
          (Nat.le_trans hm hz) (run_pow r pm) vis

theorem empty_run (p : Match F M o) (b : Built F o o) (ho : h ≤ o) (r : RunG o h [] o y) :
    @RunG M o h [] o y := by
  have a := b.below ho
  obtain ⟨ord,c⟩ := ready p.ho ho a
  have two : 2 ≤ o := by have := p.ho;omega
  exact transport p ho (a.good ord) r [] [] (by rw [lt]) (Nat.le_refl _)
    (fun _ => Inv.empty two) (fun _ => .nil) two ⟨1,(Nat.pow_one o).symm⟩ c
end
#print axioms laws
#print axioms transport
#print axioms empty_run
end BBZ.DOne.Port384.Auxiliary
