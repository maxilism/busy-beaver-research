-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import PBuild
import AxTower
/- The physical table and the ghost table are one joint table. The ghost counter is NOT in step with the
   physical one: at every return it is a new power above everything in the ghost table. -/
set_option autoImplicit false
namespace BBZ.DOne.Port384

section Joint
inductive JRow where
  | mk (k : Nat) (src : List JRow) (f g : Nat → Nat)
abbrev JTab := List JRow
def JRow.k : JRow → Nat | .mk k _ _ _ => k
def JRow.src : JRow → JTab | .mk _ S _ _ => S
def JRow.f : JRow → Nat → Nat | .mk _ _ f _ => f
def JRow.g : JRow → Nat → Nat | .mk _ _ _ g => g
def JRow.shift (u v : Nat → Nat) (t : JRow) : JRow := .mk t.k t.src (u ∘ t.f) (v ∘ t.g)

def lt : JTab → Tab
  | [] => []
  | JRow.mk k S f _ :: U => Row.mk k (lt S) f :: lt U
termination_by T => sizeOf T
def rt : JTab → Tab
  | [] => []
  | JRow.mk k S _ g :: U => Row.mk k (rt S) g :: rt U
termination_by T => sizeOf T
def lr (t : JRow) : Row := .mk t.k (lt t.src) t.f
def rr (t : JRow) : Row := .mk t.k (rt t.src) t.g

theorem lt_map (T : JTab) : lt T = T.map lr := by
  induction T with
  | nil => rw [lt]; rfl
  | cons t T ih => cases t; rw [lt,ih]; rfl
theorem rt_map (T : JTab) : rt T = T.map rr := by
  induction T with
  | nil => rw [rt]; rfl
  | cons t T ih => cases t; rw [rt,ih]; rfl

variable {T : JTab} {t : JRow} {u v : Nat → Nat}
theorem lt_mem (e : t ∈ T) : lr t ∈ lt T := by rw [lt_map]; exact List.mem_map_of_mem e
theorem rt_mem (e : t ∈ T) : rr t ∈ rt T := by rw [rt_map]; exact List.mem_map_of_mem e
theorem lt_inv {s : Row} (e : s ∈ lt T) : ∃ t ∈ T, lr t = s := by rw [lt_map] at e; exact List.mem_map.mp e
theorem rt_inv {s : Row} (e : s ∈ rt T) : ∃ t ∈ T, rr t = s := by rw [rt_map] at e; exact List.mem_map.mp e

def jput (k : Nat) (T : JTab) : JTab := T ++ [.mk k T id id]
def jret (u v : Nat → Nat) (T : JTab) (t : JRow) : JTab := t.src ++ T.map (JRow.shift u v)
theorem lt_put (k : Nat) : lt (jput k T) = put k (lt T) := by
  unfold jput put; rw [lt_map,List.map_append,← lt_map]; rfl
theorem rt_put (k : Nat) : rt (jput k T) = put k (rt T) := by
  unfold jput put; rw [rt_map,List.map_append,← rt_map]; rfl
theorem lt_ret : lt (jret u v T t) = glue (lr t).src (lt T) u := by
  simp only [jret,glue,lt_map,List.map_append,List.map_map,lr,Row.mk_src]; rfl
theorem rt_ret : rt (jret u v T t) = glue (rr t).src (rt T) v := by
  simp only [jret,glue,rt_map,List.map_append,List.map_map,rr,Row.mk_src]; rfl
end Joint

section Tower
/-! Everything here is about the tower ladder. -/
def gl (o k : Nat) : Nat := @lab Tow.tower o (Phys.lev o k)
def gg (o : Nat) (s : JRow) : Nat := s.g (gl o s.k)
def gop (o N : Nat) (t : JRow) : Nat → Nat := @Phys.prename Tow.tower o N (@Phys.sh o (rr t)) (gl o t.k)
abbrev GChild (o : Nat) := @Phys.Virt.Child Tow.tower o

variable {o N j y h B : Nat} {T : JTab} {t : JRow}

theorem glev {a b : Nat} (ha : a < o) (hb : b < o) : Phys.lev o a < Phys.lev o b ↔ b < a := by
  unfold Phys.lev; omega
theorem glev_inj {a b : Nat} (ha : a < o) (hb : b < o) (e : Phys.lev o a = Phys.lev o b) : a = b := by
  unfold Phys.lev at e; omega
theorem gl_lt (ho : 2 ≤ o) {a b : Nat} (ha : a < o) (hb : b < o) : gl o a < gl o b ↔ a < b := by
  unfold gl
  rw [Tow.lab_ord ho (Phys.lev_lt ho a) (Phys.lev_lt ho b),glev hb ha]

theorem ghost_probe (ho : 2 ≤ o) (b : Tow.Bound o N (rt T)) (ht : t ∈ T) (p : Tow.Tint o (Phys.lev o j) y) :
    ((∀ s ∈ t.src, t.g (gg o s) = y → ¬Phys.lev o s.k < Phys.lev o t.k) ∧
      gop o N t y = if y < gl o t.k then y else N*y) ∨
    (∃ s ∈ t.src, (t.g (gg o s) = y ∧ Phys.lev o s.k < Phys.lev o t.k) ∧ gop o N t y = gg o s) := by
  rcases Tow.Shift397.probe (n:=N) ho b (rt_mem ht) p with ⟨a,q⟩|⟨s,m,a,q⟩
  · exact .inl ⟨fun s m => a (rr s) (rt_mem m),q⟩
  · obtain ⟨s,m',rfl⟩ := rt_inv m
    exact .inr ⟨s,m',a,q⟩

/-- A ghost counter can always be found, whatever the physical counter is. -/
theorem budget (ho : 2 ≤ o) (B : Nat) : ∃ N, Tow.Fuel o N ∧ B ≤ N := by
  refine ⟨(Tow.E o o)^(B+1),(Tow.Fuel.first ho).raise ho (by omega),?_⟩
  have l : 1 < Tow.E o o := by have := Tow.top_four ho; omega
  exact Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self B) (Nat.lt_pow_self l))

/-- The edge of the accessible tree, with no reference to a cold phase. -/
theorem ghost_edge (ho : 2 ≤ o) (f : Tow.Fuel o N) (b : Tow.Bound o N (rt T)) (v : Tow.Valid o (rt T))
    (ht : t ∈ T) (op : gg o t = gl o t.k) (u : Nat → Nat) :
    GChild o ⟨t.k,rt (jret u (gop o N t) T t)⟩ ⟨h+1,rt T⟩ ∧
    Tow.Valid o (rt (jret u (gop o N t) T t)) ∧ Tow.Bound o (N*N) (rt (jret u (gop o N t) T t)) := by
  obtain ⟨_,s,bd,_,vd⟩ := Tow.back397 ho f (Nat.le_refl N) b (fun _ e => b.sub e) v (rt_mem ht)
  rw [rt_ret]
  exact ⟨@Phys.Virt.Child.ret Tow.tower o (rt T) (rr t) (Phys.lev o t.k) h _ (rt_mem ht)
    (Phys.lev_lt ho _) op s,vd,bd⟩
end Tower

open Phys
section Names
variable [L : Ladder]

/-- Physical label of true height k. -/
def pl (o k : Nat) : Nat := lab o (lev o k)
def tg (o : Nat) (s : JRow) : Nat := s.f (pl o s.k)

/-- The names that are really read at the top of a table: tags, and images of names of a saved table.
    Unlike `Virt.Use` it has no unused pure labels and no names of a different coordinate space. -/
inductive Nam (o : Nat) : Tab → Nat → Nat → Prop where
  | tag {T : Tab} {t : Row} : t ∈ T → Nam o T (t.f (pl o t.k)) t.k
  | image {T : Tab} {t : Row} {x j : Nat} : t ∈ T → Nam o t.src x j → Nam o T (t.f x) j

inductive JNam (o : Nat) : JTab → Nat → Nat → Nat → Prop where
  | tag {T : JTab} {t : JRow} : t ∈ T → JNam o T (tg o t) (gg o t) t.k
  | image {T : JTab} {t : JRow} {x y j : Nat} : t ∈ T → JNam o t.src x y j → JNam o T (t.f x) (t.g y) j

variable {o K N n x y z w i j : Nat} {T : JTab} {t s : JRow}

theorem JNam.phys (e : JNam o T x y j) : Nam o (lt T) x j := by
  induction e with
  | tag m => exact Nam.tag (t:=lr _) (lt_mem m)
  | image m _ ih => exact Nam.image (t:=lr _) (lt_mem m) ih

theorem JNam.use (ho : 2 ≤ o) (e : JNam o T x y j) : @Phys.Virt.Use Tow.tower o (rt T) y (Phys.lev o j) := by
  induction e with
  | tag m =>
    exact @Phys.Virt.Use.image Tow.tower o (rr _) (rt _) _ _ (rt_mem m)
      (@Phys.Virt.Use.pure Tow.tower o _ _ (Phys.lev_lt ho _))
  | image m _ ih => exact @Phys.Virt.Use.image Tow.tower o (rr _) (rt _) _ _ (rt_mem m) ih

/-- One coordinate space: physical equality and ghost equality agree on it. -/
structure Flat (o K : Nat) (T : JTab) : Prop where
  inj : ∀ {x y j z w i}, JNam o T x y j → JNam o T z w i → (x = z ↔ y = w)
  own : ∀ {x y j}, JNam o T x y j → (x = pl o j ↔ y = gl o j)
  low : ∀ {x y j}, JNam o T x y j → pl o j ≤ x
  pow : ∀ {x y j}, JNam o T x y j → ∃ a, x = o^a
  other : ∀ {x y j i}, JNam o T x y j → i < K → x = pl o i → i = j
  lt : ∀ {x y j}, JNam o T x y j → j < K

inductive Deep (o K : Nat) : JTab → Prop where
  | mk {T : JTab} : Flat o K T → (∀ t ∈ T, Deep o K t.src) → Deep o K T
theorem Deep.flat (d : Deep o K T) : Flat o K T := by cases d; assumption
theorem Deep.sub (d : Deep o K T) (e : t ∈ T) : Deep o K t.src := by cases d with | mk _ s => exact s t e

/-- LOCAL ASSUMPTION at one accepted row, about physical numbers only.
    `small`: a name below the actor's label is a bare label.
    `fresh`: the product written on a miss is neither a name of the restored table nor a label. -/
structure Local (o K n : Nat) (T : Tab) (t : Row) : Prop where
  small : ∀ {x j}, Nam o T x j → x < pl o t.k → x = pl o j
  fresh : ∀ {x j}, Nam o T x j → pl o t.k ≤ x →
    (∀ s ∈ t.src, t.k < s.k → t.f (s.f (pl o s.k)) ≠ x) →
    (∀ {z i}, Nam o t.src z i → n*x ≠ z) ∧ ∀ i, i < K → n*x ≠ pl o i

/-- Labels below K are powers of the radix and increase with the height. -/
structure Good (o K : Nat) : Prop where
  pow : ∀ k, k < K → ∃ a, pl o k = o^a
  mono : ∀ {i j}, i < j → j < K → pl o i < pl o j

theorem Good.iff (g : Good o K) (a : i < K) (b : j < K) : pl o i < pl o j ↔ i < j := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy i j with l|rfl|l
    · exact l
    · omega
    · have := g.mono l a; omega
  · exact fun h => g.mono h b

def pop (o n : Nat) (t : JRow) : Nat → Nat := prename o n (sh o (lr t)) (pl o t.k)

theorem phys_hit (ho : 2 ≤ o) (g : Good o K) (d : Flat o K T) (ht : t ∈ T) (hs : s ∈ t.src)
    (kt : t.k < K) (ks : s.k < K) (px : ∃ a, x = o^a) :
    pmatch o (sh o (lr t)) (pl o t.k) x (sh o (lr s)) ↔ t.f (tg o s) = x ∧ t.k < s.k := by
  have m := JNam.image ht (JNam.tag (o:=o) hs)
  have q := Tow.phit (i:=pl o t.k) ho px (d.pow m) (d.low m)
  simp only [gt_iff_lt] at q
  rw [g.iff kt ks] at q
  exact q

/-- Outcome of the physical fold. -/
theorem phys_probe (ho : 2 ≤ o) (g : Good o K) (d : Flat o K T) (ht : t ∈ T)
    (kt : t.k < K) (ks : ∀ s ∈ t.src, s.k < K) (px : ∃ a, x = o^a) :
    ((∀ s ∈ t.src, t.k < s.k → t.f (tg o s) ≠ x) ∧ pop o n t x = if x < pl o t.k then x else n*x) ∨
    (∃ s ∈ t.src, (t.f (tg o s) = x ∧ t.k < s.k) ∧ pop o n t x = tg o s) := by
  rcases prename_spec o n (sh o (lr t)) (pl o t.k) x with ⟨a,q⟩|⟨r,m,a,q⟩
  · refine .inl ⟨?_,q⟩
    intro s m l e
    exact a _ (submem o (lt_mem m)) ((phys_hit ho g d ht m kt (ks s m) px).mpr ⟨e,l⟩)
  · rw [sh_src,shade_map] at m
    obtain ⟨r',m',rfl⟩ := List.mem_map.mp m
    obtain ⟨s,ms,rfl⟩ := lt_inv m'
    exact .inr ⟨s,ms,(phys_hit ho g d ht ms kt (ks s ms) px).mp a,q⟩

/-- What one return does to a joint name. -/
inductive Kind (o n N : Nat) (T : JTab) (t : JRow) : Nat → Nat → Nat → Prop where
  | old {x y j : Nat} : JNam o t.src x y j → Kind o n N T t x y j
  | keep {j : Nat} : JNam o T (pl o j) (gl o j) j → j < t.k → Kind o n N T t (pl o j) (gl o j) j
  | new {x y j : Nat} : JNam o T x y j → pl o t.k ≤ x → (∀ s ∈ t.src, t.k < s.k → t.f (tg o s) ≠ x) →
      Kind o n N T t (n*x) (N*y) j

variable (ho : 2 ≤ o) (hK : K ≤ o) (g : Good o K) (d : Deep o K T) (v : Tow.Valid o (rt T))
  (b : Tow.Bound o N (rt T)) (ht : t ∈ T) (loc : Local o K n (lt T) (lr t))
include ho hK g d v b ht loc

theorem kinds (e : JNam o T x y j) : Kind o n N T t (pop o n t x) (gop o N t y) j := by
  have D := d.flat
  have S := (d.sub ht).flat
  have kt : t.k < K := D.lt (.tag ht)
  have ks : ∀ s ∈ t.src, s.k < K := fun s m => S.lt (.tag m)
  have jk := D.lt e
  have ty := (b (e.use ho)).1
  rcases phys_probe (n:=n) ho g D ht kt ks (D.pow e) with ⟨miss,p⟩|⟨s,m,⟨eq,l⟩,p⟩
  · rcases ghost_probe ho b ht ty with ⟨_,q⟩|⟨s,m,⟨eq,l⟩,_⟩
    · rw [p,q]
      by_cases c : x < pl o t.k
      · have xe : x = pl o j := loc.small e.phys c
        have ye := (D.own e).mp xe
        have low : j < t.k := by rw [xe] at c; exact (g.iff jk kt).mp c
        have c' : y < gl o t.k := by rw [ye]; exact (gl_lt ho (by omega) (by omega)).mpr low
        rw [ite_eq_left c,ite_eq_left c']
        subst xe; subst ye
        exact .keep e low
      · have c' : ¬y < gl o t.k := by
          intro c'
          have top : y = gl o j := (ty.big ho).resolve_right (Nat.not_le_of_lt
            (Nat.lt_trans c' (Tow.lab_lt ho (Tow.Fuel.first ho) _)))
          have xe := (D.own e).mpr top
          rw [top] at c'
          exact c (by rw [xe]; exact (g.iff jk kt).mpr ((gl_lt ho (by omega) (by omega)).mp c'))
        rw [ite_eq_right c,ite_eq_right c']
        exact .new e (Nat.le_of_not_lt c) miss
    · have sk := ks s m
      exact (miss s m ((glev (by omega) (by omega)).mp l) ((D.inj (.image ht (.tag m)) e).mpr eq)).elim
  · have eq' := (D.inj (.image ht (.tag m)) e).mp eq
    have sk := ks s m
    rcases ghost_probe ho b ht ty with ⟨none,_⟩|⟨r,mr,⟨er,_⟩,q⟩
    · exact (none s m eq' ((glev (by omega) (by omega)).mpr l)).elim
    · have us := (JNam.tag (o:=o) m).use ho
      have ur := (JNam.tag (o:=o) mr).use ho
      have same : gg o s = gg o r := v.inj (rt_mem ht) us ur (eq'.trans er.symm)
      have ph : tg o s = tg o r := (S.inj (.tag m) (.tag mr)).mpr same
      have tr := (b ((JNam.image ht (JNam.tag (o:=o) mr)).use ho)).1
      change Tow.Tint o _ (t.g (gg o r)) at tr
      rw [er] at tr
      have rk := ks r mr
      have jr : j = r.k := glev_inj (by omega) (by omega) (ty.unique ho tr)
      rw [p,q,ph,jr]
      exact .old (.tag mr)

omit ho hK g d v b ht loc in
theorem split_name {u v : Nat → Nat} (e : JNam o (jret u v T t) x y j) :
    JNam o t.src x y j ∨ ∃ a c, JNam o T a c j ∧ x = u a ∧ y = v c := by
  cases e with
  | tag m =>
    rcases List.mem_append.mp m with m|m
    · exact .inl (.tag m)
    · obtain ⟨a,m',rfl⟩ := List.mem_map.mp m
      exact .inr ⟨_,_,.tag (t:=a) m',rfl,rfl⟩
  | image m q =>
    rcases List.mem_append.mp m with m|m
    · exact .inl (.image m q)
    · obtain ⟨a,m',rfl⟩ := List.mem_map.mp m
      exact .inr ⟨_,_,.image (t:=a) m' q,rfl,rfl⟩

theorem kinds_ret (e : JNam o (jret (pop o n t) (gop o N t) T t) x y j) : Kind o n N T t x y j := by
  rcases split_name e with e|⟨a,c,e',rfl,rfl⟩
  · exact .old e
  · exact kinds ho hK g d v b ht loc e'

/-- The relation survives a return. -/
theorem flat_ret (f : Tow.Fuel o N) (hn : 0 < n) (pn : ∃ a, n = o^a) :
    Flat o K (jret (pop o n t) (gop o N t) T t) := by
  have D := d.flat
  have S := (d.sub ht).flat
  have kt : t.k < K := D.lt (.tag ht)
  have K' {x y j} (e : JNam o (jret (pop o n t) (gop o N t) T t) x y j) := kinds_ret ho hK g d v b ht loc e
  have N0 : 0 < N := by have := f.two ho; omega
  have two {x y j} (e : JNam o T x y j) : N < N*y := by
    have h := ((b (e.use ho)).1.ge ho)
    have h2 := Tow.lab_two ho (Phys.lev o j)
    have := Nat.mul_le_mul_left N (Nat.le_trans h2 h)
    omega
  have glN (j : Nat) : gl o j < N := Tow.lab_lt ho f _
  have oldN {x y j} (e : JNam o t.src x y j) : y ≤ N := (b.sub (rt_mem ht) (e.use ho)).2
  have pure {x y j i} (e : JNam o t.src x y j) (l : i < K) : x = pl o i ↔ y = gl o i := by
    have jk := S.lt e
    constructor
    · intro q; have r := S.other e l q; subst r; exact (S.own e).mp q
    · intro q
      have ty := (b.sub (rt_mem ht) (e.use ho)).1
      rw [q] at ty
      have r := glev_inj (by omega) (by omega) (ty.unique ho (.born (Phys.lev_lt ho i)))
      subst r; exact (S.own e).mpr q
  have fr {x y j} (e : JNam o T x y j) (l : pl o t.k ≤ x)
      (m : ∀ s ∈ t.src, t.k < s.k → t.f (tg o s) ≠ x) := loc.fresh e.phys l (by
        intro s q h
        obtain ⟨s,q',rfl⟩ := lt_inv q
        exact m s q' h)
  constructor
  · intro x y j z w i e e'
    have q := K' e; clear e; rcases q with e|⟨e,l⟩|⟨e,l,m⟩ <;> have q := K' e' <;> clear e' <;> rcases q with e'|⟨e',l'⟩|⟨e',l',m'⟩
    · exact S.inj e e'
    · exact pure e (by omega)
    · constructor
      · intro q; exact ((fr e' l' m').1 e.phys q.symm).elim
      · intro q; have := oldN e; have := two e'; omega
    · rw [eq_comm,pure e' (by omega),eq_comm]
    · exact D.inj e e'
    · constructor
      · intro q; exact ((fr e' l' m').2 _ (by omega) q.symm).elim
      · intro q; have := glN j; have := two e'; omega
    · constructor
      · intro q; exact ((fr e l m).1 e'.phys q).elim
      · intro q; have := oldN e'; have := two e; omega
    · constructor
      · intro q; exact ((fr e l m).2 _ (by omega) q).elim
      · intro q; have := glN i; have := two e; omega
    · constructor
      · intro q; rw [(D.inj e e').mp (Nat.eq_of_mul_eq_mul_left hn q)]
      · intro q; rw [(D.inj e e').mpr (Nat.eq_of_mul_eq_mul_left N0 q)]
  · intro x y j e
    have q := K' e; clear e; rcases q with e|⟨e,l⟩|⟨e,l,m⟩
    · exact S.own e
    · exact D.own e
    · constructor
      · intro q; exact ((fr e l m).2 _ (D.lt e) q).elim
      · intro q; have := glN j; have := two e; omega
  · intro x y j e
    have q := K' e; clear e; rcases q with e|⟨e,l⟩|⟨e,l,m⟩
    · exact S.low e
    · exact D.low e
    · exact Nat.le_trans (D.low e) (Nat.le_mul_of_pos_left _ hn)
  · intro x y j e
    have q := K' e; clear e; rcases q with e|⟨e,l⟩|⟨e,l,m⟩
    · exact S.pow e
    · exact D.pow e
    · obtain ⟨a,p⟩ := pn
      obtain ⟨c,q⟩ := D.pow e
      exact ⟨a+c,by rw [p,q,Nat.pow_add]⟩
  · intro x y j i e l
    have q := K' e; clear e; rcases q with e|⟨e,l'⟩|⟨e,l',m⟩
    · exact S.other e l
    · exact D.other e l
    · intro q; exact ((fr e l' m).2 _ l q).elim
  · intro x y j e
    have q := K' e; clear e; rcases q with e|⟨e,l⟩|⟨e,l,m⟩
    · exact S.lt e
    · exact D.lt e
    · exact D.lt e

omit b loc in
/-- The two facts that the comparison asks for at every invocation. -/
theorem laws_ok : Laws o n (lr t) := by
  have D := d.flat
  have S := (d.sub ht).flat
  have kt : t.k < K := D.lt (.tag ht)
  have ks : ∀ s ∈ t.src, s.k < K := fun s m => S.lt (.tag m)
  refine ⟨Nat.lt_of_lt_of_le kt hK,?_,?_⟩
  · intro j l lj
    have le : lev o j < t.k := by change lev o t.k < j at l; unfold lev at l ⊢; omega
    have e : lab o j = pl o (lev o j) := by unfold pl; rw [lev_lev lj]
    rw [e]
    have c := g.mono le kt
    rcases phys_probe (n:=n) ho g D ht kt ks (g.pow _ (Nat.lt_trans le kt)) with ⟨_,p⟩|⟨s,m,⟨eq,l'⟩,_⟩
    · exact p.trans (ite_eq_left c)
    · have a := D.low (.image ht (.tag m))
      rw [eq] at a
      have := g.mono (Nat.lt_trans le l') (ks s m)
      omega
  · intro s m l
    obtain ⟨s,m',rfl⟩ := lt_inv m
    replace m := m'
    have sk := ks s m
    have l' : t.k < s.k := by change lev o s.k < lev o t.k at l; unfold lev at l; omega
    have e := JNam.image ht (JNam.tag (o:=o) m)
    rcases phys_probe (n:=n) ho g D ht kt ks (D.pow e) with ⟨miss,_⟩|⟨r,mr,⟨er,_⟩,p⟩
    · exact (miss s m l' rfl).elim
    · have q := (D.inj (.image ht (.tag mr)) e).mp er
      have q' := v.inj (rt_mem ht) ((JNam.tag (o:=o) mr).use ho) ((JNam.tag (o:=o) m).use ho) q
      exact p.trans ((S.inj (.tag mr) (.tag m)).mpr q')
end Names

#print axioms ghost_edge
#print axioms flat_ret
#print axioms laws_ok
end BBZ.DOne.Port384
