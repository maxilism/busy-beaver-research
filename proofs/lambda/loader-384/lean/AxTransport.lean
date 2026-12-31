-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import End397
import CRows
set_option autoImplicit false
namespace BBZ.DOne

/-- Any positive labels, indexed by radix and level. -/
class Ladder where
  lab : Nat → Nat → Nat
  pos : ∀ {o j : Nat}, 2 ≤ o → 0 < lab o j
export Ladder (lab)

namespace Phys
section
variable [Ladder]
def ptag (o : Nat) (r : Row) := r.f (lab o r.k)
def pmatch (o : Nat) (t : Row) (I x : Nat) (s : Row) : Prop :=
  t.f (ptag o s) ≤ x ∧ lab o s.k > I + x - t.f (ptag o s)
instance (o : Nat) (t : Row) (I x : Nat) (s : Row) : Decidable (pmatch o t I x s) := by
  unfold pmatch; infer_instance
def prename (o n : Nat) (t : Row) (I x : Nat) : Nat :=
  t.src.foldl (fun y s => if pmatch o t I x s then ptag o s else y)
    (if x < I then x else n*x)
def prestore (o n : Nat) (T : Tab) (t s : Row) := glue t.src T (prename o n t (lab o s.k))
def pren (O N : Nat) (u : Row) (k : Nat) := prename O N u (lab O k)
end

section -- DriverMove
variable [Ladder]

/-- Folding the actual override test selects a hit when there is one.
    With no hit it returns the initial branch. -/
theorem prename_spec (o n : Nat) (t : Row) (I x : Nat) :
    ((∀ s ∈ t.src, ¬ pmatch o t I x s) ∧
      prename o n t I x = if x < I then x else n*x) ∨
    (∃ s ∈ t.src, pmatch o t I x s ∧ prename o n t I x = ptag o s) := by
  let g := fun y s => if pmatch o t I x s then ptag o s else y
  suffices h : ∀ (z : Tab) (y : Nat),
      ((∀ s ∈ z, ¬ pmatch o t I x s) ∧ z.foldl g y = y) ∨
      (∃ s ∈ z, pmatch o t I x s ∧ z.foldl g y = ptag o s) from h t.src _
  intro z
  induction z with
  | nil => exact fun _ => .inl ⟨by simp,rfl⟩
  | cons s z ih =>
    intro y
    rcases ih (g y s) with ⟨none,e⟩|⟨a,m,h,w⟩
    · by_cases b : pmatch o t I x s
      · exact .inr ⟨s,.head _,b,e.trans (ite_eq_left b)⟩
      · exact .inl ⟨by simpa using And.intro b none,e.trans (ite_eq_right b)⟩
    · exact .inr ⟨a,.tail _ m,h,w⟩
end

section -- Reverse397
open Driver

def lev (o k : Nat) := o-1-k

def shade (o : Nat) : Tab → Tab
  | [] => []
  | Row.mk k T f :: U => Row.mk (lev o k) (shade o T) f :: shade o U
termination_by T => sizeOf T

def sh (o : Nat) (t : Row) : Row := .mk (lev o t.k) (shade o t.src) t.f

section
variable {o k n N h m y : Nat} {T U : Tab} {t : Row} {u : Nat → Nat}
@[simp] theorem shade_nil : shade o [] = [] := by rw [shade]
@[simp] theorem shade_cons : shade o (t::T) = sh o t :: shade o T := by cases t; rw [shade]; rfl
@[simp] theorem sh_src : (sh o t).src = shade o t.src := rfl
@[simp] theorem sh_f : (sh o t).f = t.f := rfl
@[simp] theorem sh_k : (sh o t).k = lev o t.k := rfl

theorem shade_map (o : Nat) (T : Tab) : shade o T = T.map (sh o) := by induction T <;> simp [*]
theorem submem (o : Nat) (b : t ∈ T) : sh o t ∈ shade o T := by rw [shade_map]; exact List.mem_map_of_mem b
@[simp] theorem shade_append : shade o (T++U) = shade o T ++ shade o U := by simp only [shade_map,List.map_append]
@[simp] theorem shade_put : shade o (put k T) = put (lev o k) (shade o T) := by simp [put]; rfl
@[simp] theorem shade_shift : shade o (T.map (Row.shift u)) = (shade o T).map (Row.shift u) := by
  induction T with
  | nil => simp
  | cons t T ih => simp [ih]; rfl
@[simp] theorem shade_glue : shade o (glue T U u) = glue (shade o T) (shade o U) u := by simp [glue]

variable [Ladder]
def ret (o n : Nat) (T : Tab) (t : Row) := glue t.src T (prename o n (sh o t) (lab o (lev o t.k)))
@[simp] theorem shade_ret : shade o (ret o n T t) = prestore o n (shade o T) (sh o t) (sh o t) := by
  unfold ret; rw [shade_glue]; rfl

end

variable [Ladder]
/-- Record the two local facts used in the comparison at each invocation. -/
structure Laws (o n : Nat) (t : Row) : Prop where
  lt : t.k < o
  higher : ∀ {j}, lev o t.k < j → j < o →
    prename o n (sh o t) (lab o (lev o t.k)) (lab o j) = lab o j
  undo : ∀ {s}, s ∈ t.src → lev o s.k < lev o t.k →
    prename o n (sh o t) (lab o (lev o t.k)) (t.f (ptag o (sh o s))) = ptag o (sh o s)

mutual
  inductive RunG (o : Nat) : Nat → Tab → Nat → Nat → Prop where
    | zero {T n} : RunG o 0 T n (n^o)
    | next {k T n m y} : SweepG o k T n T n m →
        RunG o k (put k T) m y → RunG o (k+1) T n y
  inductive SweepG (o : Nat) : Nat → Tab → Nat → Tab → Nat → Nat → Prop where
    | done {k T n m} : SweepG o k T n [] m m
    | reject {k T n m t js y} : 2 * lab o (lev o t.k) ≤ t.f (lab o (lev o t.k)) →
        SweepG o k T n js (m^n) y → SweepG o k T n (t::js) m y
    | invoke {k T n m t js z y} : t.f (lab o (lev o t.k)) = lab o (lev o t.k) →
        Laws o n t → m^m ≤ z → RunG o t.k (ret o n T t) m z →
        SweepG o k T n js z y → SweepG o k T n (t::js) m y
end

omit [BBZ.DOne.Ladder] in
theorem lev_lt {o : Nat} (h : 2 ≤ o) (k : Nat) : lev o k < o := by unfold lev; omega
end

section -- Progress397
variable [Ladder]
open Driver
variable {o h n m k x y : Nat} {T A : Tab} {t : Row}

theorem progress (ho : 2 ≤ o) (r : RunG o h T n y) (f : 2 ≤ n) : n ≤ y := by
  induction r using RunG.rec
    (motive_2 := fun _ _ n _ m y _ => 2 ≤ n → 2 ≤ m → m ≤ y) with
  | zero => exact pow_ge f (by omega)
  | next _ _ ih ig =>
    have h := ih f f
    exact Nat.le_trans h (ig (Nat.le_trans f h))
  | done => exact Nat.le_refl _
  | reject _ _ ih =>
    rename_i b a
    have h := pow_ge a (Nat.le_trans (by decide : 1 ≤ 2) b)
    exact Nat.le_trans h (ih b (Nat.le_trans a h))
  | invoke _ _ _ _ _ ih ig =>
    rename_i b a
    exact Nat.le_trans (ih a) (ig b (Nat.le_trans a (ih a)))

theorem advance (ho : 2 ≤ o) (s : SweepG o k T n A m y) (f : 2 ≤ n) (g : 2 ≤ m) : m ≤ y := by
  induction A generalizing m with
  | nil => cases s; exact Nat.le_refl _
  | cons t A ih =>
    cases s with
    | reject _ a =>
      have p := pow_ge g (show 1 ≤ n by omega)
      exact Nat.le_trans p (ih a (Nat.le_trans g p))
    | invoke _ _ _ c a =>
      have p := progress ho c g
      exact Nat.le_trans p (ih a (Nat.le_trans g p))

theorem disjoint (ho : 2 ≤ o) (eq : t.f (lab o (lev o t.k)) = lab o (lev o t.k))
    (r : 2*lab o (lev o t.k) ≤ t.f (lab o (lev o t.k))) : False := by
  have b : 0 < lab o (lev o t.k) := Ladder.pos ho
  omega

theorem deterministic (ho : 2 ≤ o) (p : RunG o k T x y) : ∀ {z}, RunG o k T x z → y = z := by
  induction p using RunG.rec
    (motive_2 := fun k T n js m x _ => ∀ {y}, SweepG o k T n js m y → x = y) with
  | zero => intro z q; cases q; rfl
  | next _ _ ih ig =>
    intro z q; cases q with
    | next l g => cases ih l; exact ig g
  | done => rename_i z q; cases q; rfl
  | reject h _ ih =>
    rename_i z q; cases q with
    | reject _ e => exact ih e
    | invoke v _ _ _ _ => exact (disjoint ho v h).elim
  | invoke h _ _ _ _ ih ig =>
    rename_i z q; cases q with
    | reject v _ => exact (disjoint ho h v).elim
    | invoke _ _ _ a b => cases ih a; exact ig b
end

section -- Charge397
variable [Ladder]
open Driver
variable {O n N m M H Y : Nat} {u : Row} {U V : Tab}

omit [BBZ.DOne.Ladder] in
/-- The doubling margin survives a power, even if only the base has a margin. -/
theorem powers (hm : 2 ≤ m) (hn : 2 ≤ n) (b : 2*m+2 ≤ M) (e : n ≤ N) :
    2*m^n+2 ≤ M^N := by
  have p : m ≤ m^n := pow_ge hm (by omega)
  have q : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have z := Nat.mul_le_mul_right (m^n) q
  calc
    2*m^n+2 ≤ 2^n*m^n := by omega
    _ = (2*m)^n := (Nat.mul_pow ..).symm
    _ ≤ M^n := Nat.pow_le_pow_left (by omega) n
    _ ≤ M^N := Nat.pow_le_pow_right (by omega) e

/-- Any unmatched job, or the match of an old rejection, pays a power.
    No lower bound on the physical height of that job is needed. -/
theorem charge (s : SweepG O H U N (u::V) M Y) (hn : 2 ≤ n) (l : n ≤ N) (m : n ≤ M) :
    ∃ X, M^n ≤ X ∧ SweepG O H U N V X Y := by
  cases s with
  | reject _ r => exact ⟨_,Nat.pow_le_pow_right (by omega) l,r⟩
  | invoke _ _ p _ r => exact ⟨_,Nat.le_trans (Nat.pow_le_pow_right (by omega) m) p,r⟩
end

section -- Spine397
variable [Ladder]
open Driver
variable {a O H k N M Y : Nat} {U A : Tab} {t : Row}

/-- Growth from height H down to k adds an identity row at every height
    in [k,H). Its source contains the entire original table as a prefix. -/
theorem descent (ho : 2 ≤ O) (f : 2 ≤ N) (r : RunG O H U N Y) (l : k ≤ H) :
    ∃ V M, N ≤ M ∧ RunG O k (U++V) M Y ∧
      ∀ j, k ≤ j → j < H → ∃ u ∈ V, u.k=j ∧ u.f=id ∧ ∃ W, u.src=U++W := by
  induction l generalizing U N with
  | refl => exact ⟨[],N,Nat.le_refl _,by simpa using r,by intros; omega⟩
  | @step h _ ih =>
    cases r with
    | next s g =>
      have p := advance ho s f f
      obtain ⟨V,M,e,w,c⟩ := ih (Nat.le_trans f p) g
      let u := Row.mk h U id
      have z : put h U ++ V = U ++ u :: V := by rw [put,List.append_assoc]; rfl
      rw [z] at w
      refine ⟨u::V,M,Nat.le_trans p e,w,?_⟩
      intro j i jh
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ jh) with rfl|jb
      · exact ⟨u,.head _,rfl,rfl,[],(List.append_nil _).symm⟩
      obtain ⟨v,d,y,q,W,x⟩ := c j i jb
      exact ⟨v,.tail _ d,y,q,u::W,x.trans (by rw [put,List.append_assoc]; rfl)⟩

/-- The caller has already paid for its sweep at cursor a. Include the
    newly appended row in the sibling interval, then stop at cursor 2a. -/
theorem extendBand (ha : 2 ≤ a) (ho : 2*a+2 ≤ O) (f : 2 ≤ N)
    (r : RunG O (O-1-a) (put (O-1-a) U) N Y) :
    ∃ V M, N ≤ M ∧ RunG O (O-2*a) (U++V) M Y ∧
      ∀ i, i < a → ∃ u ∈ V, lev O u.k=a+i ∧ u.f=id ∧ ∃ W, u.src=U++W := by
  obtain ⟨V,M,p,w,c⟩ := descent (k:=O-2*a) (by omega) f r (by omega)
  let u := Row.mk (O-1-a) U id
  have z : put (O-1-a) U ++ V = U ++ u :: V := by rw [put,List.append_assoc]; rfl
  rw [z] at w
  refine ⟨u::V,M,p,w,?_⟩
  intro i hi
  cases i with
  | zero =>
    exact ⟨u,.head _,show O-1-(O-1-a) = a+0 by omega,rfl,[],(List.append_nil _).symm⟩
  | succ i =>
    obtain ⟨v,d,y,q,W,x⟩ := c (O-1-(a+(i+1))) (by omega) (by omega)
    exact ⟨v,.tail _ d,by unfold lev; omega,q,u::W,x.trans (by rw [put,List.append_assoc]; rfl)⟩

/-- Any identity occurrence in the jobs must invoke. The preceding jobs
    and the tail can both be discarded for a lower bound. -/
theorem identityChild (ho : 2 ≤ O) (f : 2 ≤ N) (g : 2 ≤ M)
    (s : SweepG O H U N A M Y) (e : t ∈ A) (b : t.f = id) :
    ∃ x z, M ≤ x ∧ Laws O N t ∧ RunG O t.k (ret O N U t) x z ∧ z ≤ Y := by
  induction A generalizing M with
  | nil => cases e
  | cons u A ih =>
    rcases List.mem_cons.mp e with rfl|e
    · cases s with
      | reject h _ => exact (disjoint (t:=t) ho (by rw [b]; rfl) h).elim
      | invoke _ l _ c a =>
        exact ⟨_,_,Nat.le_refl _,l,c,advance ho a f (Nat.le_trans g (progress ho c g))⟩
    · cases s with
      | reject _ a =>
        have p := pow_ge g (show 1 ≤ N by omega)
        obtain ⟨x,z,q,r⟩ := ih (Nat.le_trans g p) a e
        exact ⟨x,z,Nat.le_trans p q,r⟩
      | invoke _ _ _ c a =>
        have p := progress ho c g
        obtain ⟨x,z,q,r⟩ := ih (Nat.le_trans g p) a e
        exact ⟨x,z,Nat.le_trans p q,r⟩
end

section -- Rows397
variable [Ladder]
open Driver Sched Labels
abbrev Rel := Nat → Nat → Prop
variable {a O n N m k h i j x y z : Nat} {U V W T A : Tab} {u v t : Row}
  {R S E : Rel} {f g : Nat → Nat}

def anchors (O : Nat) : Nat → Tab
  | 0 => []
  | h+1 => put (lev O h) (anchors O h)

def Prefix (O h : Nat) (U : Tab) : Prop := ∃ V, U = anchors O h ++ V

omit [BBZ.DOne.Ladder] in
theorem Prefix.right (p : Prefix O h U) (V : Tab) : Prefix O h (U++V) := by
  obtain ⟨W,rfl⟩ := p
  exact ⟨W++V,List.append_assoc _ _ _⟩

/-- A partial function on the old labels. Project each pure up by a levels. -/
structure Book (a O n : Nat) (R : Rel) : Prop where
  pure : ∀ i, i < a → R (birth a i) (lab O (a+i))
  data : ∀ ⦃x y⦄, R x y → x < n ∧ ∃ i, i < a ∧ Tag a (exp a i) x
  fn : ∀ ⦃x y z⦄, R x y → R x z → y=z

theorem Book.up (p : Book a O n R) (l : n ≤ m) : Book a O m R :=
  ⟨p.pure,fun _ _ q => ⟨Nat.lt_of_lt_of_le (p.data q).1 l,(p.data q).2⟩,p.fn⟩

/-- Each old actor gets a physical chunk, with a sibling at every paired level.
    Every sibling retains the projection of its saved table with unspent anchors. -/
inductive Rows (a O n : Nat) : Rel → Tab → Tab → Prop where
| nil {R : Rel} {U : Tab} : Rows a O n R [] U
| skip {R : Rel} {U T : Tab} {u : Row} : Rows a O n R T U → Rows a O n R T (u::U)
| chunk {R : Rel} {U T V : Tab} {t : Row} (u : ∀ i, i<a → Row) (S : Nat → Rel) :
    t.k < a → (∀ i (l : i<a), u i l ∈ V ∧ lev O (u i l).k = a+i ∧ Prefix O (t.k+1) (u i l).src ∧
      Book a O n (S i) ∧ ∀ x y, S i x y → R (t.f x) ((u i l).f y)) →
    (∀ i (l : i<a), Rows a O n (S i) t.src (u i l).src) → Rows a O n R T U →
    Rows a O n R (t::T) (V++U)

def Rep (a O n h : Nat) (R : Rel) (T U : Tab) : Prop :=
  Book a O n R ∧ Prefix O h U ∧ Rows a O n R T U

structure Pair (a O n : Nat) (R S : Rel) (cut : Nat) (t u : Row) : Prop where
  i : t.k < a
  eq : lev O u.k = a+cut
  pre : Prefix O (t.k+1) u.src
  d : Book a O n S
  r : Rows a O n S t.src u.src
  map : ∀ x y, S x y → R (t.f x) (u.f y)

inductive Picks (a O n : Nat) (R : Rel) (i : Nat) : Tab → Tab → Prop where
| nil {U : Tab} : Picks a O n R i [] U
| skip {U T : Tab} {u : Row} : Picks a O n R i T U → Picks a O n R i T (u::U)
| pair {U T : Tab} {u t : Row} {S : Rel} : Pair a O n R S i t u → Picks a O n R i T U →
    Picks a O n R i (t::T) (u::U)

theorem Picks.left (p : Picks a O n R i T U) (V : Tab) : Picks a O n R i T (V++U) := by
  induction V with
  | nil => exact p
  | cons _ _ ih => exact .skip ih

theorem Picks.insert (p : Picks a O n R i T U) (b : u ∈ V) (q : Pair a O n R S i t u) :
    Picks a O n R i (t::T) (V++U) := by
  induction V with
  | nil => cases b
  | cons v V ih =>
    rcases List.mem_cons.mp b with rfl|h
    · exact .pair q (p.left V)
    · exact .skip (ih h)

theorem Rows.pick (p : Rows a O n R T U) (l : i<a) : Picks a O n R i T U := by
  induction p with
  | nil => exact .nil
  | skip _ ih => exact .skip ih
  | chunk u s b h r _ _ ih =>
    obtain ⟨m,e,g,d,f⟩ := h i l
    exact ih.insert m ⟨b,e,g,d,r i l,f⟩

theorem Rows.up (p : Rows a O n R T U) (l : n ≤ m) : Rows a O m R T U := by
  induction p with
  | nil => exact .nil
  | skip _ ih => exact .skip ih
  | chunk u s b h _ _ j ih =>
    refine .chunk u s b ?_ j ih
    intro i le; obtain ⟨x,e,w,d,f⟩ := h i le
    exact ⟨x,e,w,d.up l,f⟩

theorem Rows.append (p : Rows a O n R T U) (q : Rows a O n R A V) : Rows a O n R (T++A) (U++V) := by
  induction p with
  | @nil _ U =>
    induction U with
    | nil => exact q
    | cons _ _ ih => exact .skip ih
  | skip _ ih => exact .skip (ih q)
  | chunk u s b h r _ _ ih => rw [List.append_assoc]; exact .chunk u s b h r (ih q)

theorem Rows.right (p : Rows a O n R T U) (V : Tab) : Rows a O n R T (U++V) := by
  simpa only [List.append_nil] using p.append (A:=[]) (V:=V) .nil

theorem Rows.shift (p : Rows a O n R T U) (e : ∀ x y, R x y → E (f x) (g y)) :
    Rows a O n E (T.map (Row.shift f)) (U.map (Row.shift g)) := by
  induction p with
  | nil => exact .nil
  | skip _ ih => exact .skip (ih e)
  | chunk u s b h r _ _ ih =>
    rw [List.map_append,List.map_cons]
    refine .chunk (fun i l => (u i l).shift g) s b ?_ r (ih e)
    intro i le; obtain ⟨x,z,w,d,q⟩ := h i le
    exact ⟨List.mem_map_of_mem x,z,w,d,fun k j l => e _ _ (q k j l)⟩

theorem Rows.weak (p : Rows a O n R T U) (e : ∀ x y, R x y → S x y) : Rows a O n S T U := by
  induction p with
  | nil => exact .nil
  | skip _ ih => exact .skip (ih e)
  | chunk u s b h r _ _ ih =>
    refine .chunk u s b ?_ r (ih e)
    intro i le; obtain ⟨x,z,w,d,q⟩ := h i le
    exact ⟨x,z,w,d,fun k j l => e _ _ (q k j l)⟩

theorem Rows.tag (p : Rows a O n R T U) (b : t ∈ T) :
    ∃ u ∈ U, lev O u.k=a+t.k ∧ R (Driver.tag a t) (ptag O (sh O u)) := by
  induction p with
  | nil => cases b
  | skip _ ih => obtain ⟨u,h,e⟩ := ih b; exact ⟨_,.tail _ h,e⟩
  | @chunk R U T V t' u s l h _ _ _ ih =>
    rcases List.mem_cons.mp b with rfl|m
    · obtain ⟨x,e,_,d,g⟩ := h _ l
      refine ⟨_,List.mem_append_left _ x,e,?_⟩
      unfold Driver.tag ptag; rw [sh_k,e]; exact g _ _ (d.pure _ l)
    · obtain ⟨v,y,j⟩ := ih m; exact ⟨_,List.mem_append_right _ y,j⟩

theorem Rep.up (p : Rep a O n h R T U) (l : n ≤ m) : Rep a O m h R T U :=
  ⟨p.1.up l,p.2.1,p.2.2.up l⟩

theorem Rep.right (p : Rep a O n h R T U) (V : Tab) : Rep a O n h R T (U++V) :=
  ⟨p.1,p.2.1.right V,p.2.2.right V⟩

theorem Rep.grow (p : Rep a O n (k+1) R T U) (b : k < a)
    (q : ∀ i, i<a → ∃ u ∈ V, lev O u.k=a+i ∧ u.f=id ∧ ∃ W, u.src=U++W) :
    Rep a O n (k+1) R (put k T) (U++V) := by
  refine ⟨p.1,p.2.1.right V,?_⟩
  unfold put; apply p.2.2.append
  let u := fun i l => (q i l).choose
  have h := fun i l => (q i l).choose_spec
  rw [←List.append_nil V]
  refine .chunk u (fun _ => R) b ?_ ?_ .nil
  · intro i l; obtain ⟨x,e,g,W,s⟩ := h i l
    change (u i l).src=U++W at s
    refine ⟨x,e,?_,p.1,?_⟩
    · rw [s]; exact p.2.1.right W
    · change (u i l).f=id at g; rw [g]; exact fun _ _ a => a
  · intro i l; obtain ⟨_,_,_,W,e⟩ := h i l
    change (u i l).src=U++W at e; rw [e]; exact p.2.2.right W

/-- An invoked low anchor restores its own anchor prefix. Copy the entire chosen
    simulation into the shifted suffix. Saved books and prefixes are unchanged. -/
theorem Rep.spend (p : Rep a O n (k+1) R T U) (g : k<a) (ho : 2*a+2 ≤ O)
    (l : Laws O N u) (e : lev O u.k=k) (s : u.src=anchors O k) :
    ∃ E, Rep a O n k E T (ret O N U u) := by
  let v := prename O N (sh O u) (lab O (lev O u.k))
  have d : Book a O n (Contest.post R v) := by
    refine ⟨fun i b => ⟨_,p.1.pure i b,(l.higher (by omega) (by omega)).symm⟩,?_,?_⟩
    · rintro _ _ ⟨_,b,_⟩; exact p.1.data b
    · rintro _ _ _ ⟨_,b,rfl⟩ ⟨_,q,rfl⟩; exact congrArg v (p.1.fn b q)
  have cp := p.2.2.shift (f:=id) (g:=v) (E:=Contest.post R v) (fun _ _ b => ⟨_,b,rfl⟩)
  have eq : Row.shift id = id := funext shift_id
  rw [eq,List.map_id] at cp
  refine ⟨_,d,?_,?_⟩
  · unfold ret glue; rw [s]; exact ⟨_,rfl⟩
  · exact Rows.append (U:=u.src) .nil cp
end

section -- Back397
variable [Ladder]
open Driver Sched Labels
open Contest (paste ren hg extend)
open Ghost.Bump (mul_bound)
variable {a O n N m k h i j x y z : Nat} {U V W T A : Tab} {u v t : Row}
  {R S E : Rel} {f g : Nat → Nat}

theorem Book.start (ha : 2 ≤ a) (O : Nat) : ∃ R, Book a O (a^a) R := by
  refine ⟨fun x y => ∃ i, i<a ∧ x=birth a i ∧ y=lab O (a+i),
    fun i l => ⟨i,l,rfl,rfl⟩,?_,?_⟩
  · rintro _ _ ⟨i,l,rfl,rfl⟩
    exact ⟨birth_lt ha (Fuel.first ha) i,i,l,Tag.born (by unfold exp;omega)⟩
  · rintro x y z ⟨i,l,rfl,rfl⟩ ⟨j,h,e,rfl⟩
    have u := birth_ord ha l h; have v := birth_ord ha h l
    have : i=j := by omega
    rw [this]

/-- Extend the saved book S with the actual postimages of current R-labels on
    old fresh outputs. These new keys are beyond S and uniquely decodable. -/
theorem Book.extend (p : Book a O n R) (s : Book a O n S) (f : Nat → Nat) (ha : 2 ≤ a) (fuel : Fuel a n) :
    Book a O (n^n) (Contest.extend n R S f) := by
  have hn := fuel.two ha
  have ge {x y} (b : R x y) : n ≤ n*x := by
    obtain ⟨_,_,_,t⟩ := p.data b; exact Nat.le_mul_of_pos_right n (Ghost.Bump.pos ha t)
  refine ⟨fun k l => .inl (s.pure k l),?_,?_⟩
  · rintro x y (b|⟨i,j,h,rfl,rfl⟩)
    · exact (s.up (hg hn)).data b
    obtain ⟨l,k,g,t⟩ := p.data h; exact ⟨mul_bound hn l,k,g,fresh t fuel.res⟩
  · rintro x y z (b|⟨i,j,h,e,rfl⟩) (q|⟨k,l,w,u,rfl⟩)
    · exact s.fn b q
    · have := (s.data b).1; have := ge w; omega
    · have := (s.data q).1; have := ge h; omega
    · have eq := Nat.eq_of_mul_eq_mul_left (by omega : 0<n) (e.symm.trans u)
      cases eq; exact congrArg f (p.fn h w)

theorem Pair.gate (p : Pair a O n R S i t u) (r : Book a O n R) (l : i<a)
    (e : t.f (birth a i)=birth a i) : u.f (lab O (lev O u.k))=lab O (lev O u.k) := by
  rw [p.eq]
  have g := p.map _ _ (p.d.pure i l); rw [e] at g; exact r.fn g (r.pure i l)

/-- Only the old move needs a validity invariant. Its lower probe witness
    selects a saved sibling, so the physical invocation's undo law applies. -/
theorem Pair.shifts (p : Pair a O n R S i t u) (r : Book a O n R)
    (w : Laws O N u) (ha : 2 ≤ a) (ho : 2*a+2 ≤ O) (l : i < a)
    (mv' : Move a n T t i) (e : R x y) :
    extend n R S (pren O N (sh O u) (lev O u.k)) (ren a n t i x)
      (pren O N (sh O u) (lev O u.k) y) := by
  obtain ⟨_,k,lk,tk⟩ := r.data e
  unfold ren pren
  rcases rename_spec a n t (birth a i) x with ⟨_,eq⟩|⟨s,hs,h,eq⟩
  · rw [eq]; split
    · rename_i lt
      obtain ⟨gt,hk⟩ := (Ghost.Bump.before ha tk lk l).mp lt
      have up : lev O u.k < a+k := by rw [p.eq]; omega
      subst x; rw [r.fn e (r.pure k lk),w.higher up (by omega)]
      exact .inl (p.d.pure _ lk)
    · exact .inr ⟨_,_,e,rfl,rfl⟩
  · obtain ⟨v,j,le,z⟩ := p.r.tag hs
    have test := (mv'.iff_hit tk hs).mp h
    have w' := p.map _ _ z; rw [test.1] at w'
    have lower : lev O v.k < lev O u.k := by rw [p.eq,le]; exact Nat.add_lt_add_left test.2 _
    rw [eq,r.fn e w',w.undo j lower]
    exact .inl z

theorem Pair.back (p : Pair a O n R S i t u) (r : Book a O n R) (w : Laws O N u)
    (ha : 2≤a) (ho : 2*a+2≤O) (l : i<a) (f : Fuel a n) (mv' : Move a n T t i)
    (rows : Rows a O n R T U) :
    ∃ E, Rep a O (n^n) (t.k+1) E (paste a n T t i) (ret O N U u) := by
  refine ⟨_,r.extend p.d (pren O N (sh O u) (lev O u.k)) ha f,p.pre.right _,?_⟩
  have cp := rows.shift (fun _ _ h => p.shifts r w ha ho l mv' h)
  exact ((p.r.weak (fun _ _ h => .inl h)).append cp).up (hg (f.two ha))
end

section -- Align397
variable [Ladder]
open Driver
variable {a O H n k N Y : Nat} {T U : Tab} {R : Rel}

/-- The first a growth steps produce precisely the a low anchors. -/
theorem start {F : Nat} (ha : 2 ≤ a) (ho : 2*a+2 ≤ O) (hF : O ≤ F) (r : RunG O O [] F Y) :
    ∃ N, O ≤ N ∧ RunG O (O-1-a+1) (anchors O a) N Y := by
  have pos : 2 ≤ O := by omega
  suffices ∀ i, i < O → ∃ N, O ≤ N ∧ RunG O (O-1-i+1) (anchors O i) N Y from
    this a (by omega)
  intro i hi
  induction i with
  | zero =>
    rw [show O-1-0+1 = O by omega,anchors]
    exact ⟨_,hF,r⟩
  | succ i ih =>
    obtain ⟨N,e,q⟩ := ih (by omega)
    cases q with
    | next s g =>
      have f := Nat.le_trans pos e
      rw [show O-1-(i+1)+1 = O-1-i by omega,anchors]
      exact ⟨_,Nat.le_trans e (advance pos s f f),g⟩

/-- An anchor at level k is guaranteed to invoke. Inside that invocation,
    follow the growth continuation to cursor a. Only k low anchors remain
    required. The shifted copies witness the same old table. -/
theorem spend (ha : 2 ≤ a) (ho : 2*a+2 ≤ O) (hN : 2 ≤ N) (b : k<a) (hH : 0<H)
    (p : Rep a O n (k+1) R T U) (r : RunG O H U N Y) :
    ∃ M V E Z, N ≤ M ∧ Rep a O n k E T V ∧ RunG O (O-1-a+1) V M Z ∧ Z ≤ Y := by
  have pos : 2 ≤ O := by omega
  let u := Row.mk (lev O k) (anchors O k) id
  have e : u ∈ U := by
    obtain ⟨V,v⟩ := p.2.1
    rw [v,anchors,put]
    exact List.mem_append_left _ (List.mem_append_right _ (.head _))
  cases r with
  | zero => omega
  | next s g =>
    obtain ⟨x,z,l,laws,c,q⟩ := identityChild pos hN hN s e rfl
    have j : lev O u.k = k := by change O-1-(O-1-k) = k; omega
    obtain ⟨E,rp⟩ := p.spend b ho laws j rfl
    have h : O-1-a+1 ≤ u.k := by change O-1-a+1 ≤ O-1-k; omega
    obtain ⟨V,M,d,w,_⟩ := descent pos (Nat.le_trans hN l) c h
    have j' := progress pos g (Nat.le_trans hN (advance pos s hN hN))
    exact ⟨_,_,_,_,Nat.le_trans l d,rp.right V,w,Nat.le_trans q j'⟩

/-- From the already charged first growth, build siblings up to level
    2a−1 before spending an anchor. Their saved projections all retain it. -/
theorem regrow (ha : 2 ≤ a) (ho : 2*a+2 ≤ O) (hN : 2 ≤ N) (b : k<a)
    (p : Rep a O n (k+1) R T U) (r : RunG O (O-1-a) (put (O-1-a) U) N Y) :
    ∃ M V E Z, N ≤ M ∧ Rep a O n k E (put k T) V ∧ RunG O (O-1-a+1) V M Z ∧ Z ≤ Y := by
  obtain ⟨V,P,e,g,c⟩ := extendBand ha ho hN r
  obtain ⟨M,W,E,Z,d,q⟩ := spend ha ho (Nat.le_trans hN e) b (by omega : 0 < O-2*a) (p.grow b c) g
  exact ⟨M,W,E,Z,Nat.le_trans e d,q⟩
end

section -- Bill397
variable [Ladder]
open Driver
variable {a O n N m M h H k i x y Y z Z : Nat} {t u : Row} {A B T U V : Tab} {R S : Rel}

omit [BBZ.DOne.Ladder] in
private theorem anchor_head (O k : Nat) :
    ∃ W, anchors O (k+1) = Row.mk (lev O 0) [] id :: W := by
  induction k with
  | zero => exact ⟨[],rfl⟩
  | succ k ih =>
    obtain ⟨W,w⟩ := ih
    rw [anchors,put,w]
    exact ⟨_,rfl⟩

theorem Picks.strip (p : Picks a O n R i T (Row.mk (lev O 0) [] id :: V)) (ha : 2 ≤ a) :
    Picks a O n R i T V := by
  cases p with
  | nil => exact .nil
  | skip q => exact q
  | pair link _ =>
    have e : lev O (lev O 0) = a+i := link.eq
    unfold lev at e; omega

theorem Rep.pick (p : Rep a O n (k+1) R T U) (ha : 2 ≤ a) (l : k<a) :
    ∃ u V, U = u::V ∧ Picks a O n R k T V := by
  obtain ⟨W,w⟩ := anchor_head O k
  obtain ⟨B,b⟩ := p.2.1
  rw [w,List.cons_append] at b
  have q := p.2.2.pick l
  rw [b] at q
  exact ⟨_,_,b,q.strip ha⟩

/-- Pay the old initial self-power with the first, unselected job. At
    startup the old budget x is a, but the dictionary bound n is a^a. -/
theorem opening (p : Rep a O n (k+1) R T U) (ha : 2 ≤ a) (l : k<a)
    (hx : 2 ≤ x) (e : 2*x+2 ≤ N) (s : SweepG O H U N U N Y) :
    ∃ V M, Picks a O n R k T V ∧ 2*x^x+2 ≤ M ∧ SweepG O H U N V M Y := by
  obtain ⟨u,V,eq,pick⟩ := p.pick ha l
  subst U
  have le : x ≤ N := by omega
  obtain ⟨M,q,r⟩ := charge s hx le le
  exact ⟨_,_,pick,Nat.le_trans (powers hx hx e (Nat.le_refl _)) q,r⟩

/-- Walk past unused physical jobs, stopping at the selected sibling. -/
theorem selected (p : Picks a O n R k (t::A) V) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (s : SweepG O H U N V M Y) :
    ∃ u S B x, Pair a O n R S k t u ∧ Picks a O n R k A B ∧
      M ≤ x ∧ SweepG O H U N (u::B) x Y := by
  induction V generalizing M with
  | nil => cases p
  | cons u V ih =>
    cases p with
    | pair q e => exact ⟨_,_,_,M,q,e,Nat.le_refl _,s⟩
    | skip p =>
      obtain ⟨m,l,r⟩ := charge s (Nat.le_refl _) hN hM
      have g : M ≤ m := Nat.le_trans (pow_ge hM (by decide)) l
      obtain ⟨v,S,B,x,d,e,f,z⟩ := ih p (Nat.le_trans hM g) r
      exact ⟨v,S,B,x,d,e,Nat.le_trans g f,z⟩

/-- A realigned call pays for an entire old run. -/
def Covers (a O h : Nat) (T : Tab) (n y : Nat) :=
  ∀ ⦃N U R Y⦄, Rep a O n h R T U → 2*n+2 ≤ N →
    RunG O (O-1-a+1) U N Y → 2*y+2 ≤ Y

/-- The entry N and parent U stay fixed as each selected job increases M. -/
def Bill (a O k : Nat) (T : Tab) (n : Nat) (A : Tab) (m y : Nat) :=
  ∀ ⦃N H U V R M Y⦄, Rep a O n (k+1) R T U → Picks a O n R k A V →
    n ≤ N → 2*m+2 ≤ M → SweepG O H U N V M Y → 2*y+2 ≤ Y
end

section -- Covers397
variable [Ladder]
open Driver
variable {a O n h k y Y : Nat} {T : Tab}

/-- Mutual induction on the old derivation. The physical run is arbitrary:
    its invoke constructors supply the local laws and the power payment. -/
theorem covers (ha : 2 ≤ a) (ho : 2*a+2 ≤ O) (r : Schedule.RunG a h T n y)
    (f : Fuel a n) (b : Ghost.Bound a n T) (l : h < a) : Covers a O h T n y := by
  have pos : 2 ≤ O := by omega
  induction r using Schedule.RunG.rec (motive_2 := fun k T n A m y _ =>
    Fuel a n → Ghost.Bound a n T → k+1<a → (∀ t ∈ A, t ∈ T) →
    Fuel a m → n^n ≤ m → Bill a O k T n A m y) with
  | zero =>
    intro N U R Y _ e r
    exact Nat.le_trans e (progress pos r (by omega))
  | @next k T n m y sweep _ ih ig =>
    intro N U R Y p e r
    have low : k<a := by omega
    have hn := f.two ha
    have f' : Fuel a (n^n) := f.raise ha (by omega)
    obtain ⟨g,gm⟩ := Sched.advance ha sweep f f'
    have nm : n ≤ m := Nat.le_trans (pow_ge hn (by omega)) g
    cases r with
    | @next _ _ _ M _ s z =>
      obtain ⟨V,X,pick,ex,sx⟩ := opening p ha low hn e s
      have gt := ih f b l (fun _ i => i) f' (Nat.le_refl _) p pick (by omega) ex sx
      obtain ⟨P,W,E,Z,mp,q,w,zy⟩ := regrow ha ho (by omega) low (p.up nm) z
      exact Nat.le_trans (ig gm ((b.relax nm).grow k) low q (by omega) w) zy
  | done =>
    rename_i f _ _ _ _ _
    have hn := f.two ha
    intro N H U V R M Y _ _ le e s
    exact Nat.le_trans e (advance pos s (by omega) (by omega))
  | @reject k T n m t A y _ _ ih =>
    rename_i f b low sub g p
    intro N H U V R M Y rep picks le e s
    have hn := f.two ha
    have hm := g.two ha
    have nm : n ≤ m := Nat.le_trans (pow_ge hn (by omega)) p
    obtain ⟨u,S,B,x,_,tail,px,r⟩ := selected picks (by omega) (by omega) s
    obtain ⟨X,c,w⟩ := charge r hn le (by omega)
    have cost := Nat.le_trans (powers hm hn (Nat.le_trans e px) (Nat.le_refl _)) c
    exact ih f b low (fun _ j => sub _ (.tail _ j)) (g.raise ha (by omega))
      (Nat.le_trans p (pow_ge hm (by omega))) rep tail le cost w
  | @invoke k T n m t A z y eq child _ ir ih =>
    rename_i f b low sub g p
    intro N H U V R M Y rep picks le e s
    have hn := f.two ha
    have lk : k<a := by omega
    have mem := sub _ (.head _)
    obtain ⟨u,S,B,x,link,tail,px,r⟩ := selected picks (by omega) (by omega) s
    have ok := link.gate rep.1 lk eq
    cases r with
    | reject h => exact (disjoint (t:=u) pos ok h).elim
    | invoke _ law _ call last =>
      have hu : 0 < u.k := by have w := link.eq; unfold lev at w; omega
      obtain ⟨D,entry⟩ := link.back rep.1 law ha ho lk f ⟨ha,f,b,mem,lk⟩ rep.2.2
      obtain ⟨P,W,E,Z,xp,q,w,zy⟩ := spend ha ho (by omega) link.i hu (entry.up p) call
      have paid := ir g ((b.restore ha f mem (.mk k [] id)).relax p) link.i q (by omega) w
      obtain ⟨u,gz⟩ := Schedule.progress ha child g
      exact ih f b low (fun _ j => sub _ (.tail _ j)) gz (Nat.le_trans p u) rep tail le
        (Nat.le_trans paid zy) last

omit [BBZ.DOne.Ladder] in
private theorem firstOld (ak : k+1=a) (r : Schedule.RunG a a [] a y) :
    Schedule.RunG a k (put k []) (a^a) y := by
  rw [←ak] at r ⊢
  cases r with | next s u => cases s; exact u

/-- The root sweep is empty in Schedule. The first unselected job at
    cursor a pays for a^a, so the old bounds are needed only from then on. -/
theorem cross {F : Nat} (ha : 2 ≤ a) (ho : 2*a+2 ≤ O) (hF : O ≤ F) (r : RunG O O [] F Y) :
    2*Schedule.V a+2 ≤ Y := by
  let k := a-1
  have ak : k+1 = a := by unfold k; omega
  have low : k < a := by omega
  have old := firstOld ak (Schedule.spec ha).2.2
  have f := Fuel.first ha
  have after := covers ha ho old f ((Ghost.emptyBound ha f).grow _) low
  obtain ⟨N,hN,w⟩ := start ha ho hF r
  obtain ⟨R,d⟩ := Book.start ha O
  have p : Rep a O (a^a) (k+1) R [] (anchors O a) := by
    rw [ak]; exact ⟨d,⟨[],(List.append_nil _).symm⟩,.nil⟩
  cases w with
  | @next _ _ _ M _ s z =>
    obtain ⟨V,X,_,ex,sx⟩ := opening p ha low ha (Nat.le_trans ho hN) s
    have mx := advance (by omega) sx (by omega) (by omega)
    obtain ⟨P,W,E,Z,mp,q,v,zy⟩ := regrow ha ho (by omega) low p z
    exact Nat.le_trans (after q (by omega) v) zy
end

section -- Heads397
variable [Ladder]
open Driver
variable {o n k : Nat} {T A : Tab} {t : Row}

/-- Nonempty and the first row satisfies `P`. -/
inductive Begins (P : Row → Prop) : Tab → Prop where
  | cons {u U} : P u → Begins P (u::U)

omit [BBZ.DOne.Ladder] in
theorem Begins.append {P : Row → Prop} (b : Begins P T) (A : Tab) : Begins P (T++A) := by
  cases b with | cons h => exact .cons h

omit [BBZ.DOne.Ladder] in
theorem Begins.first {P : Row → Prop} (b : Begins P (t::A)) : P t := by
  cases b; assumption

/-- We need only the empty saved prefix. -/
inductive Heads : Tab → Prop where
  | mk {U} : Begins (fun u => u.src = []) U → (∀ u ∈ U, u.src ≠ [] → Heads u.src) → Heads U

omit [BBZ.DOne.Ladder] in
theorem Heads.front (p : Heads T) : Begins (fun u => u.src = []) T := by cases p; assumption

omit [BBZ.DOne.Ladder] in
theorem Heads.src (p : Heads T) (e : t ∈ T) (l : t.src ≠ []) : Heads t.src := by
  cases p with | mk _ a => exact a _ e l

omit [BBZ.DOne.Ladder] in
theorem Heads.start (k : Nat) : Heads (put k []) := by
  refine .mk (.cons rfl) ?_
  intro u b l
  cases List.mem_singleton.mp b; exact (l rfl).elim

omit [BBZ.DOne.Ladder] in
theorem Heads.grow (p : Heads T) (k : Nat) : Heads (put k T) := by
  refine .mk (p.front.append _) ?_
  intro u b l
  rcases List.mem_append.mp b with e|e
  · exact p.src e l
  cases List.mem_singleton.mp e; exact p

theorem Heads.ret (p : Heads T) (e : t ∈ T) (o n : Nat) : Heads (ret o n T t) := by
  unfold Phys.ret glue
  constructor
  · by_cases l : t.src=[]
    · rw [l,List.nil_append]; cases p.front with | cons b => exact .cons b
    · exact (p.src e l).front.append _
  intro v b l
  rcases List.mem_append.mp b with m|m
  · exact (p.src e (List.ne_nil_of_mem m)).src m l
  obtain ⟨u,z,rfl⟩ := List.mem_map.mp m
  exact p.src (t:=u) z l

def Blocked (o : Nat) (t : Row) := 2 * lab o (lev o t.k) ≤ t.f (lab o (lev o t.k))

/-- Even at first startup (before fuel), a copied accepting head with
    no saved prefix must reject. Nothing is required of later gates. -/
theorem head_blocks (hn : 2 ≤ n) (a : t.f (lab o (lev o t.k)) = lab o (lev o t.k))
    (q : t.src = []) : Blocked o (t.shift (prename o n (sh o t) (lab o (lev o t.k)))) := by
  change 2 * lab o (lev o t.k) ≤ prename o n (sh o t) (lab o (lev o t.k))
    (t.f (lab o (lev o t.k)))
  rw [a, prename, sh_src, q, shade_nil, List.foldl_nil, ite_eq_right (Nat.lt_irrefl _)]
  exact Nat.mul_le_mul_right _ hn

theorem coldHead (hn : 2 ≤ n) (a : t.f (lab o (lev o t.k)) = lab o (lev o t.k))
    (q : t.src = []) : Begins (Blocked o) (ret o n (t::A) t) := by
  unfold ret glue
  rw [q,List.nil_append]; exact .cons (head_blocks hn a q)
end

namespace Virt
noncomputable section
variable [Ladder]
open Classical

/-- Label x at formal level k, without requiring a native at that level. -/
inductive Use (o : Nat) : Tab → Nat → Nat → Prop where
  | pure {k T} (l : k < o) : Use o T (lab o k) k
  | sub {t T x k} (b : t ∈ T) (u : Use o t.src x k) : Use o T x k
  | image {t T x k} (b : t ∈ T) (u : Use o t.src x k) : Use o T (t.f x) k

variable {o r k h n x : Nat} {T P D : Tab} {α β : Val} {t : Row} {u : Nat → Nat}

def Split (o : Nat) (T : Tab) (t : Row) (r : Nat) (u : Nat → Nat) :=
  ∃ d : Nat → Nat, ∀ ⦃x k⦄, Use o T x k →
    (r < k ∧ k < o ∧ x = lab o k ∧ u x = x) ∨
    (k < r ∧ Use o t.src (u x) k ∧ t.f (u x) = x) ∨
    (¬Use o t.src (u x) k ∧ d (u x) = x)

inductive Child (o : Nat) : Node → Node → Prop where
  | ret {T : Tab} {t : Row} {r h : Nat} {u : Nat → Nat} (b : t ∈ T) (l : r < o)
      (fix : t.f (lab o r) = lab o r) (s : Split o T t r u) :
      Child o ⟨t.k,glue t.src T u⟩ ⟨h+1,T⟩
  | grow {T : Tab} {h : Nat} : Child o ⟨h,put h T⟩ ⟨h+1,T⟩

abbrev Good (o : Nat) (s : Node) := Acc (Child o) s

def piece (o r : Nat) (T : Tab) (α : Val) : Lower r :=
  fun k _ x => if Use o T x k then α x k else emptyBox k

def Tr (o : Nat) (S : Node) (α : Val) :=
  ∀ r, r < o → holds (α (lab o r) r) S (piece o r S.tab α)

def Checks (o : Nat) (t : Row) (α : Val) :=
  Good o ⟨t.k,t.src⟩ ∧ Tr o ⟨t.k,t.src⟩ (α ∘ t.f)

theorem Checks.change (c : Checks o t α)
    (eq : ∀ ⦃x k⦄, Use o t.src x k → α (t.f x) k = β (t.f x) k) : Checks o t β := by
  refine ⟨c.1,?_⟩
  intro r hr
  have p : piece o r t.src (α ∘ t.f) = piece o r t.src (β ∘ t.f) := by
    funext k l x
    unfold piece
    split
    · exact eq (by assumption)
    · rfl
  have e := c.2 r hr
  simp only [Function.comp_apply] at e ⊢
  rw [←eq (.pure hr),←p]; exact e

def Kept (o r : Nat) (α β : Val) :=
  ∀ ⦃k⦄, r < k → k < o → α (lab o k) k = β (lab o k) k

def Permitted (o : Nat) (T : Tab) (r : Nat) (t : Row) :=
  ∀ ⦃x k⦄, Use o t.src x k → Use o T (t.f x) k →
    (r < k ∧ k < o ∧ t.f x = lab o k) ∨ k < r

def pin (o r : Nat) (α : Val) : Obj r := makeObj fun S z =>
  ∀ (A : Tab), (∀ a ∈ A, Permitted o S.tab r a) → ∀ β, Kept o r α β →
    piece o r S.tab β = z → (∀ a ∈ A, Checks o a β) → Good o ⟨S.ht,S.tab ++ A⟩

theorem pin_eq (e : Kept o r α β) : pin o r α = pin o r β := by
  have q (γ : Val) : Kept o r α γ = Kept o r β γ := by
    apply propext
    exact ⟨fun f _ l b => (e l b).symm.trans (f l b), fun f _ l b => (e l b).trans (f l b)⟩
  simp only [pin,q]

structure Correct (o : Nat) (T : Tab) (α : Val) : Prop where
  pass : ∀ t ∈ T, Checks o t α
  virt : ∀ r, r < o → α (lab o r) r = pin o r α

theorem empty (o : Nat) : ∃ α, Correct o [] α := by
  have build (d : Nat) (ld : d ≤ o) : ∃ α : Val,
      ∀ r, o-d ≤ r → r < o → α (lab o r) r = pin o r α := by
    induction d with
    | zero => exact ⟨fun _ => emptyBox, fun r l h => by omega⟩
    | succ d ih =>
      obtain ⟨α,a⟩ := ih (by omega)
      let β : Val := fun x k => if k = o-(d+1) then pin o k α else α x k
      refine ⟨β,?_⟩
      intro r l h
      have kept : Kept o r α β := by
        intro k kk _
        exact (ite_eq_right (show k ≠ o-(d+1) by omega)).symm
      rw [←pin_eq kept]
      unfold β
      split
      · rfl
      · exact a r (by omega) h
  obtain ⟨α,a⟩ := build o (Nat.le_refl o)
  exact ⟨α,⟨fun _ m => (nomatch m), fun r => a r (by omega)⟩⟩

theorem Correct.trace (c : Correct o T α)
    (done : ∀ {D γ}, Correct o D γ → Good o ⟨h,D⟩) : Tr o ⟨h,T⟩ α := by
  intro r l
  rw [c.virt r l,pin,holds_make]
  intro A perm β pre eq checks
  let γ : Val := fun y k => if Use o T y k then α y k else β y k
  have old (x k) (b : Use o T x k) : γ x k = α x k := ite_eq_left b
  change piece o r T β = piece o r T α at eq
  apply done (γ:=γ)
  constructor
  · intro a ma
    rcases List.mem_append.mp ma with m|m
    · exact (c.pass a m).change fun _ _ e => (old _ _ (.image m e)).symm
    apply (checks _ m).change
    intro x k e
    by_cases b : Use o T (a.f x) k
    · rw [old _ _ b]
      rcases perm a m e b with ⟨sm,lt,u⟩|lt
      · rw [u]; exact (pre sm lt).symm
      · simpa only [piece,b,ite_true] using congrFun (congrFun (congrFun eq k) lt) (a.f x)
    · exact (ite_eq_right b).symm
  · intro j lj
    have kept : Kept o j α γ := fun _ _ l => (old _ _ (.pure l)).symm
    rw [old _ _ (.pure lj),c.virt _ lj,pin_eq kept]

theorem Correct.back (c : Correct o T α) (b : t ∈ T) (l : r < o)
    (fix : t.f (lab o r) = lab o r) (s : Split o T t r u) :
    Good o ⟨t.k,glue t.src T u⟩ := by
  obtain ⟨d,sp⟩ := s
  have val := (c.pass t b).2 r l
  simp only [Function.comp_apply,fix,c.virt r l,pin,holds_make] at val
  let β : Val := fun x k => if Use o t.src x k then
    (if k < r then α (t.f x) k else α x k) else α (d x) k
  have shift (y k) (e : Use o T y k) : β (u y) k = α y k := by
    rcases sp e with ⟨a,b,f,g⟩|⟨a,b,f⟩|⟨a,g⟩
    · rw [g,f]; simp only [β,Use.pure b,ite_true,ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt a))]
    · simp only [β,a,b,f,ite_true]
    · simp only [β,ite_eq_right a,g]
  apply val (T.map (Row.shift u)) _ β
  · intro k gt lt
    simp only [β,Use.pure lt,ite_true,ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt gt))]
  · funext k lt y
    change (if Use o t.src y k then β y k else _) = (if Use o t.src y k then _ else _)
    split
    · rename_i h; simp only [β,h,lt,ite_true,Function.comp_apply]
    · rfl
  · intro a ma
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ma
    constructor
    · exact (c.pass _ ha).1
    · have e : Checks o a (β ∘ u) := (c.pass a ha).change fun x k z => (shift _ _ (.image ha z)).symm
      exact e.2
  · intro a ma
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ma
    intro x k e m
    change Use o a.src x k at e
    change Use o t.src (u (a.f x)) k at m
    rw [shift_f,Function.comp_apply]
    rcases sp (.image ha e) with ⟨l,h,q,z⟩|⟨l,_⟩|⟨notm,_⟩
    · exact .inl ⟨l,h,z.trans q⟩
    · exact .inr l
    · exact (notm m).elim

theorem upper (o h : Nat) : ∀ {T α}, Correct o T α → Good o ⟨h,T⟩ ∧ Tr o ⟨h,T⟩ α := by
  induction h with
  | zero =>
    have done {T α} (_ : Correct o T α) : Good o ⟨0,T⟩ := by
      constructor; intro _ e; cases e
    intro _ _ c; exact ⟨done c,c.trace @done⟩
  | succ h ih =>
    have done {T α} (c : Correct o T α) : Good o ⟨h+1,T⟩ := by
      constructor; intro _ e; cases e with
      | ret b l f s => exact c.back b l f s
      | grow =>
        have p : Correct o (put h T) α := by
          refine ⟨?_,c.virt⟩
          intro t ht
          rcases List.mem_append.mp ht with m|m
          · exact c.pass t m
          rw [List.mem_singleton.mp m]; exact ih c
        exact (ih p).1
    intro _ _ c; exact ⟨done c,c.trace @done⟩

theorem root_good (o h : Nat) : Good o ⟨h,[]⟩ := by
  obtain ⟨_,c⟩ := empty o
  exact (upper o h c).1

end

theorem Use.lt [Ladder] {o x k : Nat} {T : Tab} (e : Use o T x k) : k < o := by
  induction e with
  | pure l => exact l
  | sub _ _ ih | image _ _ ih => exact ih
end Virt

#print axioms cross
#print axioms Virt.root_good
end Phys
end BBZ.DOne
