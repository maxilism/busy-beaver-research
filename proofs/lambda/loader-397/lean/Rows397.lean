-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Reverse397
import CRows
/- Ordered sibling blocks and their saved anchor prefixes. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
open Driver Sched Labels
abbrev Rel := Nat → Nat → Prop
variable {a O n N m k h i j x y z : Nat} {U V W T A : Tab} {u v t : Row}
  {R S E : Rel} {f g : Nat → Nat}

def anchors (O : Nat) : Nat → Tab
  | 0 => []
  | h+1 => put (lev O h) (anchors O h)

def Prefix (O h : Nat) (U : Tab) : Prop := ∃ V, U = anchors O h ++ V

theorem Prefix.right (p : Prefix O h U) (V : Tab) : Prefix O h (U++V) := by
  obtain ⟨W,rfl⟩ := p
  exact ⟨W++V,List.append_assoc _ _ _⟩

/-- A partial function on the old labels. Project each pure up by a levels. -/
structure Book (a O n : Nat) (R : Rel) : Prop where
  pure : ∀ i, i < a → R (birth a i) (birth O (a+i))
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
    ∃ u ∈ U, lev O u.k=a+t.k ∧ R (Driver.tag a t) (Driver.tag O (sh O u)) := by
  induction p with
  | nil => cases b
  | skip _ ih => obtain ⟨u,h,e⟩ := ih b; exact ⟨_,.tail _ h,e⟩
  | @chunk R U T V t' u s l h _ _ _ ih =>
    rcases List.mem_cons.mp b with rfl|m
    · obtain ⟨x,e,_,d,g⟩ := h _ l
      refine ⟨_,List.mem_append_left _ x,e,?_⟩
      unfold Driver.tag; rw [sh_k,e]; exact g _ _ (d.pure _ l)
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
  let v := rename O N (sh O u) (birth O (lev O u.k))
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

#print axioms Rep.spend
#print axioms Rep.grow
#print axioms Rows.pick
end BBZ.DOne.Rev
