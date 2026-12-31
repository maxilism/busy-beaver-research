-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
-- Carry the marker invariant through the Visit induction.
import AuxState
set_option autoImplicit false
namespace BBZ.DOne.Port384.Auxiliary
open Phys TraceRow
open Weak (Record)
open Ghost384.Saved (Tight Wide fresh)
open Udigit (tm_zero Later tm tm_lt tm_two cs)
open Spine (exitTime CT)
open Udigit (as cs_two as_one cs_as cs_from)

def Bands [Ladder] (o K h : Nat) (T : Tab) (n : Nat) : Prop :=
  ∀ i, 0 < i → i < K → Band.Stage o K i h T n

section
variable [L : Ladder] {o K h n N i j x d : Nat} {T U : Tab} {t : Row}

omit L in
theorem skip_two (ho : 4 ≤ o) (d : Nat) : tm o (cs o d) ≠ tm o 2 ∧ tm o (as o d) ≠ tm o 2 := by
  have a : cs o d ≠ 2 ∧ as o d ≠ 2 := by
    rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with rfl|rfl|d2
    · simp [cs,Udigit.as_zero]
    · simp [cs,as_one,Udigit.rk]
    · have g := (cs_from (o:=o) d2).le
      rw [cs_two] at g
      change as o 1 + o^(as o 1) ≤ cs o d at g
      rw [as_one,Nat.pow_one] at g
      have := (cs_as (o:=o) d).le
      omega
  exact ⟨fun e => a.1 (Udigit.tm_inj (by omega) e),fun e => a.2 (Udigit.tm_inj (by omega) e)⟩

theorem late (ho : 4 ≤ o) (ko : K ≤ o) (mk : Built L o K)
    (p : 0 < j) (l : j < K) (r : Reach o K [] o h T (pl o j)) :
    tm o (exitTime o K) ≤ pl o j := by
  have two : 2 ≤ o := by omega
  rcases Spine.entries two (by omega) ko r with ⟨d,q,_,_,z,_⟩|⟨d,q,_,_,z,_⟩|w
  · by_cases e : j = 1
    · subst j
      exact ((skip_two ho d).1 (z.symm.trans mk.one)).elim
    have run : RunG o j [] o (pl o j) := mk.run _ (by omega) l
    rw [z] at run
    exact (Cold384.early_miss (by omega) (by omega) run (Spine.early two (by omega : d < o)).1).elim
  · by_cases e : j = 1
    · subst j
      exact ((skip_two ho d).2 (z.symm.trans mk.one)).elim
    have run : RunG o j [] o (pl o j) := mk.run _ (by omega) l
    rw [z] at run
    exact (Cold384.early_miss (by omega) (by omega) run (Spine.early two (by omega : d < o)).2).elim
  · exact w

theorem legal2 (ho : 4 ≤ o) (ko : K ≤ o) (mk : Built L o K) (a : Order o K)
    (r : Reach o K [] o (h+1) T n) (z : Record o K T n)
    (st : Tiny.State o K (h+1) n T) (sy : Story (Tail o (h+1) T n) o K n T)
    (ba : Bands o K (h+1) T n) (t : Row) (ht : t ∈ T) (op : t.f (pl o t.k) = pl o t.k) : Local o K n T t := by
  have ho2 : 2 ≤ o := by omega
  obtain ⟨pn,hno⟩ := later_ge ho2 (reach_later r ⟨0,Udigit.From.refl _,tm_zero.symm⟩)
  have hn : 2 ≤ n := by omega
  refine ⟨fun q l => Decidable.byContradiction fun c =>
    (Nat.not_le_of_lt l) (st.hist.tame.small ht op q c),?_⟩
  intro x j e l miss
  obtain ⟨p,u⟩ := z.rng e
  have pa := mk.time j p u
  have ha : 2 ≤ pl o j := by obtain ⟨i,q⟩ := pa; rw [q]; exact Udigit.tm_two ho2 i
  have low := (z.cur e).low
  constructor
  · intro y i b eq
    obtain ⟨p',u',f⟩ := z.saved (.here ht b)
    have pb := mk.time i p' u'
    refine fresh ho pn pa pb (z.cur e) f ?_ eq.symm
    intro hit _
    have lt : x < n := by
      have m := f.ge (Nat.le_of_eq hit.symm)
      rw [hit,←eq] at m
      exact Nat.lt_of_mul_lt_mul_left m
    have below {k : Nat} (h : k < K) (g : pl o k ≤ x) : k < i := by
      rcases Nat.lt_trichotomy k i with v|v|v
      · exact v
      · subst k; omega
      · have := a i k v h; omega
    have ji := below u low
    have saved := sy.old (.here ht (show Nam o t.src (n*x) i from eq.symm ▸ b))
    rw [←hit] at saved
    have present := sy.cur e
    rw [←hit] at present
    have high : 2 ≤ pl o i := by
      obtain ⟨s,q⟩ := pb
      rw [q]; exact tm_two ho2 _
    obtain ⟨_,_,_,_,r',_⟩ := forced ho pa high present saved
    exact Band.exclude ho2 u' (ba _ p' u') hit ji e (by omega) lt (.here ht (eq.symm ▸ b)) pa
      (late ho ko mk p u r')
  · intro i u'
    by_cases pos : 0 < i
    · have pb := mk.time i pos u'
      have g : Tight n (pl o i) (pl o i) := .pure hn (Ladder.pos ho2)
      intro eq
      refine fresh ho pn pa pb (z.cur e) g ?_ eq.symm
      intro hit
      have := Nat.mul_le_mul_left n (show 2 ≤ x by omega)
      omega
    · have := Nat.mul_le_mul_left n (show 2 ≤ x by omega)
      rw [show i = 0 by omega,show pl o 0 = 1 from mk.zero]
      omega

theorem joined2 (ord : Order o K) (ho : 4 ≤ o) (ko : K ≤ o) (mk : Built L o K) (g : Good o K)
    (gr : Paid o K) (v : Visit o h T n U N) : ∀ J, lt J = T → Inv o K J → Record o K T n →
      Reach o K [] o h T n → h ≤ K → Tiny.State o K h n T → Story (Tail o h T n) o K n T → Bands o K h T n →
      ∀ t ∈ U, t.f (pl o t.k) = pl o t.k → Local o K N U t := by
  have ho2 : 2 ≤ o := by omega
  have base : Later o 0 o := ⟨0,Udigit.From.refl _,tm_zero.symm⟩
  induction v with
  | here => intro _ _ _ z r _ st sy ba; exact legal2 ho ko mk ord r z st sy ba
  | @grow h T n m U N s v ih =>
    intro J e I z r hk st sy ba
    by_cases h0 : h = 0
    · subst h0; cases v
    have hp : 0 < h := by omega
    obtain ⟨pn,n3⟩ := later_ge ho2 (reach_later r base)
    have r' := Reach.next r s
    obtain ⟨pm,_⟩ := later_ge ho2 (reach_later r' base)
    exact ih (jput h J) (by rw [lt_put,e]) (I.grow ho2 ko g hp (by omega))
      (grow_record ho mk (by omega) pn pm z s hp (by omega)) r' (by omega)
      (grow_state ho2 g gr st s hp (by omega)) (story_put (sy.map (fun _ _ _ p => Reach.next p s)) (advance ho2 s (by omega) (by omega)))
      (fun _ p l => grow_band ho2 ord gr st.ge (ba _ p l) s)
  | @ret h T A C t n m U N eq s op v ih =>
    intro J e I z r hk st sy ba
    have ht : t ∈ T := by rw [eq]; exact List.mem_append_right _ (.head _)
    obtain ⟨pn,n3⟩ := later_ge ho2 (reach_later r base)
    have loc := legal2 ho ko mk ord r z st sy ba t ht op
    have f : Tiny.FreshAt o K n T t := by
      intro x j a l miss
      have d := loc.fresh a l miss
      exact ⟨fun z i e => d.1 e,d.2⟩
    have nm := advance ho2 s (by omega) (by omega)
    have st' := st.ret ho2 g ht op f nm (Tiny.sweep_pow s st.pow)
    subst e
    obtain ⟨t,ht',rfl⟩ := lt_inv ht
    have pw : ∃ a, n = o^a := by obtain ⟨i,q⟩ := pn; exact ⟨_,q⟩
    obtain ⟨q,I',w,k⟩ := I.back ho2 ko g ht' (by omega) pw op loc
    have e1 : lt (jret (pop o n t) q J t) = ret o n (lt J) (lr t) := lt_ret
    have r' := Reach.invoke r eq s op w
    have step : TraceRow.Link (Tail o (lr t).k (ret o n (lt J) (lr t)) m) o h n (lt J) (lr t) :=
      ⟨A,C,m,eq,s,w,.root⟩
    have sy' := story_ret ho2 g st.hist.tame ht op f r step nm
      (sy.map (fun _ _ _ p => Reach.invoke p eq s op w)) z
    have pos := z.rng (.tag ht)
    obtain ⟨pm,_⟩ := later_ge ho2 (reach_later r' base)
    refine ih _ e1 I' (back_record ho mk (by omega) pn pm z eq s op ?_) r' (Nat.le_of_lt pos.2) st' sy'
      (fun _ p l => Band.back ho2 ko g st.hist.tame pn (ba _ p l) eq s op w f)
    intro x j a
    obtain ⟨y,a⟩ := a.lift e1
    exact k a
end

section
variable [L : Ladder] {o K : Nat}

theorem ready (ho : 4 ≤ o) (ko : K ≤ o) (b : Built L o K) : Order o K ∧ Clears o K := by
  induction K using Nat.strongRecOn with
  | ind K ih =>
    have prior : ∀ k, 2 ≤ k → k < K → Clears o k :=
      fun k _ l => (ih k l (by omega) (b.below (by omega))).2
    have a := b.order (by omega) ko prior
    have gr := b.paid (by omega) ko a prior
    refine ⟨a,?_⟩
    intro U N v
    exact joined2 a ho ko b (b.good a) gr v [] (by rw [lt]) (Inv.empty (by omega)) .empty .root
      (Nat.le_refl _) (Tiny.State.root o K) story_nil (fun _ p l => Band.initial p l)

theorem finish (ho : 4 ≤ o) (ko : K ≤ o) (b : Built L o K) : ∃ y, 0 < y ∧ RunG o K [] o y := by
  obtain ⟨ord,vis⟩ := ready ho ko b
  have e : lt [] = [] := by rw [lt]
  have e' : rt [] = [] := by rw [rt]
  have ho2 : 2 ≤ o := by omega
  obtain ⟨y,r,_⟩ := transfer ho2 ko (b.good ord) (z:=⟨K,[]⟩) (@Phys.Virt.root_good Tow.tower o K) [] o e'.symm
    (Nat.le_refl K) (fun _ => Inv.empty ho2) ho2 ⟨1,(Nat.pow_one o).symm⟩ (by rw [e];exact vis)
  rw [e] at r
  exact ⟨y,by have := progress ho2 r ho2; omega,r⟩

omit L in
theorem make (ho : 4 ≤ o) (lo : 2 ≤ K) (ko : K ≤ o) : ∃ M, Built M o K := by
  induction K with
  | zero => omega
  | succ k ih =>
    by_cases e : k = 1
    · subst k
      let L0 : Ladder := ⟨fun _ _ => 1,fun _ => by decide⟩
      have pos : 0 < tm o 2 := by have := tm_two (o:=o) (by omega) 2; omega
      exact ⟨set L0 o 1 _ pos,(set_low (L:=L0) (K:=1) pos (by omega) 0 (by decide)).symm,
        set_at pos,fun j p l => (by omega : False).elim⟩
    obtain ⟨F,b⟩ := ih (by omega) (by omega)
    obtain ⟨y,py,r⟩ := finish ho (by omega) b
    have a := set_low (L:=F) (o:=o) (K:=k) py (by omega)
    refine ⟨set F o k y py,(a 0 (by omega)).symm.trans b.zero,(a 1 (by omega)).symm.trans b.one,?_⟩
    intro j p l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with z|rfl
    · rw [← a j z]
      exact local_run a (b.run j p z) (Nat.le_of_lt z) (Low.empty _)
    · rw [set_at];exact local_run a r (Nat.le_refl _) (Low.empty _)
end
#print axioms ready
#print axioms finish
#print axioms make
end BBZ.DOne.Port384.Auxiliary
