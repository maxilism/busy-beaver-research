-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import CBase
set_option autoImplicit false
namespace BBZ.DOne.Contest
open Driver Sched Labels
open Ghost.Bump (before pos mul_bound)
abbrev Rel := Nat → Nat → Prop
variable {a O n N m k h i j x y z c d b q : Nat} {U V W T A : Tab} {u v t : Row} {R S E : Rel} {f g : Nat → Nat}

inductive Stock (a O z : Nat) : Tab → Nat → Prop where
| zero {V : Tab} : Stock a O z V 0
| skip {V : Tab} {c : Nat} {v : Row} : Stock a O z V c → Stock a O z (v::V) c
| add {V : Tab} {c : Nat} {v : Row} : a+2 ≤ v.k → v.k ≤ O → v.f (birth O 1) = z →
    Stock a O z V c → Stock a O z (v::V) (c+1)

theorem Stock.append (p : Stock a O z U c) (r : Stock a O z V d) : Stock a O z (U++V) (c+d) := by
  induction p with
  | @zero U =>
    rw [Nat.zero_add]; induction U with
    | nil => exact r
    | cons _ _ ih => exact .skip ih
  | skip _ ih => exact .skip ih
  | @add _ c _ l b e _ ih => rw [Nat.succ_add]; exact .add l b e ih

theorem Stock.copy (p : Stock a O z U c) (f : Nat → Nat) : Stock a O (f z) (U.map (Row.shift f)) c := by
  induction p with
  | zero => exact .zero
  | skip _ ih => exact .skip ih
  | add l b e _ ih => exact .add l b (congrArg f e) ih

structure Supply (a O h : Nat) (T U : Tab) : Prop where
  dummy : Pos O U (birth O 1) 1
  stock : Stock a O (birth O 1) U T.length
  anchor : ∃ b V, a+2+h ≤ b ∧ b ≤ O ∧ Row.mk b V id ∈ U

structure Book (a O n : Nat) (R : Rel) : Prop where
  pure : ∀ i, i < a → R (birth a i) (birth O (i+2))
  data : ∀ ⦃x y⦄, R x y → x < n ∧ ∃ i, i < a ∧ Tag a (exp a i) x
  fn : ∀ ⦃x y z⦄, R x y → R x z → y=z

theorem Book.up (p : Book a O n R) (l : n ≤ m) : Book a O m R :=
  ⟨p.pure,fun _ _ q => ⟨Nat.lt_of_lt_of_le (p.data q).1 l,(p.data q).2⟩,p.fn⟩

def post (R : Rel) (f : Nat → Nat) : Rel := fun x y => ∃ z, R x z ∧ y = f z

theorem Book.post (p : Book a O n R) (l : ∀ i, i < a → f (birth O (i+2)) = birth O (i+2)) :
    Book a O n (Contest.post R f) := by
  refine ⟨fun i b => ⟨_,p.pure i b,(l i b).symm⟩,?_,?_⟩
  · rintro _ _ ⟨_,b,_⟩; exact p.data b
  · rintro _ _ _ ⟨_,b,rfl⟩ ⟨_,g,rfl⟩; exact congrArg f (p.fn b g)

def extend (n : Nat) (R S : Rel) (f : Nat → Nat) : Rel := fun x y => S x y ∨ ∃ i j, R i j ∧ x = n*i ∧ y = f j

theorem Book.extend (p : Book a O n R) (s : Book a O n S) (f : Nat → Nat) (ha : 2 ≤ a) (fuel : Fuel a n) :
    Book a O (H n) (Contest.extend n R S f) := by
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

inductive Rows (a O n : Nat) : Rel → Nat → Tab → Tab → Prop where
| nil {R : Rel} {z : Nat} {U : Tab} : Rows a O n R z [] U
| skip {R : Rel} {z : Nat} {U T : Tab} {u : Row} : Rows a O n R z T U → Rows a O n R z T (u::U)
| pair {R S : Rel} {z : Nat} {U T : Tab} {t u : Row} : t.k < a → u.k=t.k+2 → u.f (birth O 1)=z → Book a O n S →
    Supply a O t.k t.src u.src → Rows a O n S (birth O 1) t.src u.src →
    (∀ x y, S x y → R (t.f x) (u.f y)) → Rows a O n R z T U → Rows a O n R z (t::T) (u::U)

theorem Rows.up (p : Rows a O n R z T U) (l : n ≤ m) : Rows a O m R z T U := by
  induction p with
  | nil => exact .nil
  | skip _ ih => exact .skip ih
  | pair i e q d s _ r _ j h => exact .pair i e q (d.up l) s j r h

theorem Rows.append (p : Rows a O n R z T U) (q : Rows a O n R z A V) : Rows a O n R z (T++A) (U++V) := by
  induction p with
  | @nil _ _ U =>
    induction U with
    | nil => exact q
    | cons _ _ ih => exact .skip ih
  | skip _ ih => exact .skip (ih q)
  | pair i e y d s j r _ _ h => exact .pair i e y d s j r (h q)

theorem Rows.right (p : Rows a O n R z T U) (V : Tab) : Rows a O n R z T (U++V) := by
  simpa only [List.append_nil] using p.append (A:=[]) (V:=V) .nil

theorem Rows.left (p : Rows a O n R z T U) (V : Tab) : Rows a O n R z T (V++U) :=
  Rows.append (U:=V) .nil p

theorem Rows.shift (p : Rows a O n R z T U) (e : ∀ x y, R x y → E (f x) (g y)) :
    Rows a O n E (g z) (T.map (Row.shift f)) (U.map (Row.shift g)) := by
  induction p with
  | nil => exact .nil
  | skip _ ih => exact .skip (ih e)
  | pair i eq y d s j r _ _ h => exact .pair i eq (congrArg g y) d s j (fun x y l => e _ _ (r x y l)) (h e)

theorem Rows.copy (p : Rows a O n R z T U) (g : Nat → Nat) : Rows a O n (post R g) (g z) T (U.map (Row.shift g)) := by
  have q := p.shift (f:=id) (g:=g) (E:=post R g) (fun x y b => ⟨_,b,rfl⟩)
  have eq : Row.shift id = id := funext shift_id
  rwa [eq,List.map_id] at q

theorem Rows.tag (p : Rows a O n R z T U) (b : t ∈ T) :
    ∃ u ∈ U, u.k=t.k+2 ∧ R (Driver.tag a t) (Driver.tag O u) := by
  induction p with
  | nil => cases b
  | skip _ ih => obtain ⟨u,h,e⟩ := ih b; exact ⟨_,.tail _ h,e⟩
  | @pair R S z U T t' u i e _ d _ _ r _ _ h =>
    rcases List.mem_cons.mp b with rfl|l
    · refine ⟨u,.head _,e,?_⟩; unfold Driver.tag; rw [e]; exact r _ _ (d.pure _ i)
    · obtain ⟨v,w,j⟩ := h l; exact ⟨_,.tail _ w,j⟩

theorem Rows.weak (p : Rows a O n R z T U) (l : ∀ x y, R x y → S x y) : Rows a O n S z T U := by
  induction p with
  | nil => exact .nil
  | skip _ ih => exact .skip (ih l)
  | pair i e q d s j r _ _ h => exact .pair i e q d s j (fun _ _ b => l _ _ (r _ _ b)) (h l)

theorem Rows.low (p : Rows a O n R z T U) (b : t ∈ T) : t.k < a := by
  induction p with
  | nil => cases b
  | skip _ ih => exact ih b
  | pair i _ _ _ _ _ _ _ _ h =>
    rcases List.mem_cons.mp b with rfl|l
    · exact i
    · exact h l

structure Proj (a O n h : Nat) (T U : Tab) (R : Rel) : Prop where
  d : Book a O n R
  s : Supply a O h T U
  r : Rows a O n R (birth O 1) T U

def Pay (a O n h : Nat) (T : Tab) (c : Nat) := ∀ ⦃U R⦄, Proj a O n h T U R → Earn O (h+2) U c

theorem Pay.small (p : Pay a O m h T c) (l : n ≤ m) : Pay a O n h T c :=
  fun _ _ b => p (U:=_) (R:=_) ⟨b.d.up l,b.s,b.r.up l⟩
end BBZ.DOne.Contest
