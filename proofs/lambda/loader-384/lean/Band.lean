-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import Route
set_option autoImplicit false
namespace BBZ.DOne.Port384.Band
open Phys Spine
open Udigit (tm tm_zero tm_lt tm_two cs as as_mono rk rk_succ cs_as as_cs)
variable [L : Ladder] {o K h d n m x y z i j v u c : Nat} {T A B : Tab} {t : Row} {P Q : Nat → Nat → Prop}

structure All (o : Nat) (T : Tab) (P : Nat → Nat → Prop) : Prop where
  cur : ∀ {x j}, Nam o T x j → P x j
  old : ∀ {x j}, Dn o T x j → P x j

theorem All.nil : All o [] P := ⟨fun e => (nam_nil e).elim,fun e => (dn_nil e).elim⟩

theorem All.put (a : All o T P) (f : ∀ x j, P x j → Q x j) (b : Q (pl o h) h) : All o (put h T) Q := by
  constructor
  · intro x j e
    rcases put_nam e with e|⟨rfl,rfl⟩
    · exact f _ _ (a.cur e)
    · exact b
  · intro x j e
    rcases put_dn e with e|e
    · exact f _ _ (a.old e)
    · exact f _ _ (a.cur e)

theorem All.back (ho : 2 ≤ o) (g : Good o K) (dt : Tiny.Tame o K T) (ht : t ∈ T)
    (op : Tiny.Live o t) (f : Tiny.FreshAt o K n T t) (a : All o T P)
    (old : ∀ x j, Dn o T x j → Q x j)
    (keep : ∀ x j, P x j → x = pl o j → x < pl o t.k → Q x j)
    (mul : ∀ x j, P x j → pl o j ≤ x → n*x ≠ pl o j → Q (n*x) j) : All o (ret o n T t) Q := by
  constructor
  · intro x j e
    rcases BoundedRow.ret_kind ho g dt ht op f e with e|⟨b,p,l⟩|⟨y,b,_,p,_,_,ne⟩
    · exact old _ _ (.here ht e)
    · exact keep _ _ (a.cur b) p l
    · rw [p] at ne ⊢
      exact mul _ _ (a.cur b) (dt.low b) (ne j (dt.rng b).2)
  · intro x j e
    exact old _ _ (glue_dn ht e)

def High (o i x j : Nat) : Prop := i < j ∧ x ≠ pl o j
def Seed (o i x j : Nat) : Prop := High o i x j ∨ (i = j ∧ x = pl o j)

theorem start_back (ho : 2 ≤ o) (g : Good o K) (dt : Tiny.Tame o K (put h T))
    (f : Tiny.FreshAt o K n (put h T) (Row.mk h T id)) (a : All o T (High o h))
    (good : ∀ x j, High o h x j → Q x j) (seed : Q (n * pl o h) h) :
    All o (ret o n (put h T) (Row.mk h T id)) Q := by
  have u : All o (put h T) (Seed o h) := a.put (Q:=Seed o h) (fun _ _ e => .inl e) (.inr ⟨rfl,rfl⟩)
  refine All.back (t:=Row.mk h T id) ho g dt (List.mem_append_right _ (.head _)) rfl f u ?_ ?_ ?_
  · intro x j e
    rcases put_dn e with e|e
    · exact good _ _ (a.old e)
    · exact good _ _ (a.cur e)
  · intro x j p eq l
    rcases p with p|⟨rfl,_⟩
    · exact good _ _ p
    · exact (Nat.ne_of_lt l eq).elim
  · intro x j p _ ne
    rcases p with p|⟨rfl,rfl⟩
    · exact good _ _ ⟨p.1,ne⟩
    · exact seed

/-- Once the first invocation at height i starts, the marker c is present
    on i-names. Lower names have no such marker. -/
structure Pattern (o i c x j : Nat) : Prop where
  high : i ≤ j → x ≠ pl o j
  mark : j = i → ∃ v, x = (c^o)^v * c * pl o j
  low : j < i → ∃ v, x = (c^o)^v * pl o j

theorem Pattern.bare (l : j < i) : Pattern o i c (pl o j) j :=
  ⟨fun a => (Nat.not_le_of_lt l a).elim,fun a => (Nat.ne_of_lt l a).elim,fun _ => ⟨0,by simp⟩⟩

theorem Pattern.mul (ho : 2 ≤ o) (pc : Time o c) (pn : Time o n) (cn : c < n)
    (p : Pattern o i c x j) (ne : n*x ≠ pl o j) : Pattern o i c (n*x) j := by
  obtain ⟨u,rfl⟩ := BoundedRow.jump ho pc pn cn
  refine ⟨fun _ => ne,?_,?_⟩
  · intro e
    obtain ⟨v,rfl⟩ := p.mark e
    exact ⟨u+v,by rw [Nat.pow_add];simp only [Nat.mul_assoc]⟩
  · intro e
    obtain ⟨v,rfl⟩ := p.low e
    exact ⟨u+v,by rw [Nat.pow_add];simp only [Nat.mul_assoc]⟩

def stamp (o K i : Nat) := tm o (as o (K-i-1))
def Large (o i x j : Nat) : Prop := j = i → x = pl o i ∨ pl o i * pl o i ≤ x

/-- Before the first descent reaches i, or after starting its call, or after
    completing a call of height at least i without descending into it. -/
def Stage (o K i h : Nat) (T : Tab) (n : Nat) : Prop :=
  (∃ d, i ≤ K-d-1 ∧ First o K h T n d ∧ All o (CT o K d) (High o (K-d-1))) ∨
  (∃ d, i ≤ K-d-1 ∧ Second o K h T n d ∧ All o (CT o K d) (High o (K-d-1))) ∨
  (h ≤ i ∧ All o T (Pattern o i (stamp o K i)) ∧
    (stamp o K i < n ∨ (∃ d, K-i = d+1 ∧ First o K h T n (d+1)))) ∨
  (pl o i ≤ n ∧ All o T (Large o i))

theorem initial (p : 0 < i) (ik : i < K) : Stage o K i K [] o :=
  .inl ⟨0,by omega,⟨by omega,rfl,rfl,tm_zero.symm,.zero⟩,.nil⟩

omit L in
theorem stamp_lt (ho : 2 ≤ o) {d : Nat} (e : K-i = d+1) : stamp o K i < tm o (as o (d+1)) := by
  unfold stamp
  rw [e,Nat.add_sub_cancel]
  apply tm_lt ho
  have b := (as_cs (o:=o) d).le
  have r : 0 < rk (d+1) := by rw [rk_succ];omega
  have c := Nat.mul_pos r (Nat.pow_pos (show 0 < o by omega) (n:=cs o (d+1)))
  change as o d < cs o (d+1) + rk (d+1) * o ^ cs o (d+1)
  omega

theorem back (ho : 2 ≤ o) (ko : K ≤ o) (g : Good o K) (dt : Tiny.Tame o K T) (pn : Time o n)
    (st : Stage o K i (h+1) T n) (eq : T = A ++ t::B) (s : SweepG o h T n A n m) (op : Tiny.Live o t)
    (w : Laws o n t) (f : Tiny.FreshAt o K n T t) : Stage o K i t.k (ret o n T t) m := by
  have ht : t ∈ T := by rw [eq];exact List.mem_append_right _ (.head _)
  have hn : 2 ≤ n := by obtain ⟨a,rfl⟩ := pn;exact tm_two ho _
  have nm := advance ho s hn hn
  rcases st with ⟨d,b,⟨l,e,rfl,rfl,q⟩,a⟩|⟨d,b,⟨l,e,rfl,rfl,q⟩,a⟩|⟨hi,a,v⟩|⟨l,a⟩
  · exact (Phys.disjoint ho op (q.shut _ ht)).elim
  · rcases last_or eq with u|⟨rfl,rfl⟩
    · exact (Phys.disjoint ho op (q.shut _ u)).elim
    have z := shut_sweep ho q.shut s
    rw [CT_length] at z
    have fst : First o K (K-d-1) (CT o K (d+1)) m (d+1) :=
      ⟨by omega,by omega,rfl,z,q.succ ho ko l w⟩
    have hl : 0 < pl o (K-d-1) := Ladder.pos ho
    have ne : tm o (as o d) * pl o (K-d-1) ≠ pl o (K-d-1) := by
      have := Nat.mul_le_mul_right (pl o (K-d-1)) hn
      omega
    rcases Nat.eq_or_lt_of_le b with rfl|lt
    · refine .inr (.inr (.inl ⟨Nat.le_refl _,?_,.inr ⟨d,by omega,fst⟩⟩))
      refine start_back ho g dt f a ?_ ?_
      · intro x j h
        exact ⟨fun _ => h.2,fun e => (Nat.ne_of_gt h.1 e).elim,fun e => (Nat.not_lt_of_gt h.1 e).elim⟩
      · have sc : stamp o K (K-d-1) = tm o (as o d) := by
          unfold stamp;rw [show K-(K-d-1)-1=d by omega]
        exact ⟨fun _ => ne,fun _ => ⟨0,by rw [sc];simp⟩,fun e => (Nat.lt_irrefl _ e).elim⟩
    · refine .inl ⟨d+1,by omega,fst,?_⟩
      rw [CT]
      refine start_back ho g dt f a ?_ ⟨by omega,ne⟩
      intro x j h
      have := h.1
      exact ⟨by omega,h.2⟩
  · have small : t.k < i := Nat.lt_of_not_le fun z => (a.cur (.tag ht)).high z op
    have cn : stamp o K i < n := by
      rcases v with u|⟨d,_,_,_,rfl,_,q⟩
      · exact u
      · exact (Phys.disjoint ho op (q.shut _ ht)).elim
    refine .inr (.inr (.inl ⟨Nat.le_of_lt small,?_,.inl (Nat.lt_of_lt_of_le cn nm)⟩))
    exact a.back ho g dt ht op f (fun _ _ e => a.old e) (fun _ _ u _ _ => u)
      (fun _ _ u _ ne => u.mul ho ⟨_,rfl⟩ pn cn ne)
  · refine .inr (.inr (.inr ⟨Nat.le_trans l nm,?_⟩))
    refine a.back ho g dt ht op f (fun _ _ e => a.old e) (fun _ _ u _ _ => u) ?_
    intro x j _ low _ eq
    subst j
    exact .inr (Nat.mul_le_mul l low)

omit L in
theorem power_ne (ho : 2 ≤ o) (hc : 2 ≤ c) (u v : Nat) : (c^o)^u ≠ (c^o)^v * c := by
  have two := Nat.pow_le_pow_right (show 0 < c by omega) ho
  rw [Nat.pow_two] at two
  have := Nat.mul_le_mul_right c hc
  have a : 0 < c^o := by omega
  intro eq
  rcases Nat.lt_trichotomy u v with l|rfl|l
  · have := BoundedRow.digit_lt (r:=1) (s:=c) a (by omega) (by omega) l;omega
  · have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos a (n:=u))
      ((Nat.mul_one _).trans eq)
    omega
  · have := BoundedRow.digit_lt (r:=c) (s:=1) a (by omega) (by omega) l;omega

/-- The early marker on the saved i-name cannot be balanced by a late lower label. -/
theorem exclude (ho : 2 ≤ o) (ik : i < K) (st : Stage o K i h T n) (hit : pl o i = n)
    (ji : j < i) (e : Nam o T x j) (lo : 2 ≤ x) (lt : x < n) (b : Dn o T (n*x) i)
    (time : Time o (pl o j)) (late : tm o (exitTime o K) ≤ pl o j) : False := by
  have big : stamp o K i < pl o j := by
    have a := as_mono (o:=o) (show K-i-1 ≤ K-1 by omega)
    exact Nat.lt_of_lt_of_le (tm_lt ho (by unfold exitTime;omega)) late
  rcases st with ⟨d,b',⟨_,_,rfl,_⟩,a⟩|⟨d,b',⟨_,_,rfl,_⟩,a⟩|⟨_,a,_⟩|⟨_,a⟩
  · have := (a.cur e).1;omega
  · rcases put_nam e with e|⟨_,p⟩
    · have := (a.cur e).1;omega
    · omega
  · obtain ⟨v,q⟩ := (a.old b).mark rfl
    obtain ⟨u,p⟩ := (a.cur e).low ji
    obtain ⟨w,r⟩ := BoundedRow.jump ho (show Time o (stamp o K i) from ⟨_,rfl⟩) time big
    rw [hit,Nat.mul_comm n x] at q
    have ec := Nat.eq_of_mul_eq_mul_right (show 0 < n by omega) q
    rw [p,r,←Nat.pow_add] at ec
    exact power_ne ho (tm_two ho _) (u+w) v ec
  · rcases a.old b rfl with u|u
    · rw [hit] at u
      have := Nat.mul_le_mul_left n lo
      omega
    · rw [hit] at u
      have := Nat.mul_lt_mul_of_pos_left lt (show 0 < n by omega)
      omega

#print axioms exclude
end BBZ.DOne.Port384.Band
