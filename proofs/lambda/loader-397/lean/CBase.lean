-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import SReal
import Bump
/- Estimates for the numerical cost of growing and revisiting a block. -/
set_option autoImplicit false
namespace BBZ.DOne.Contest
open Driver Sched Schedule
open Ghost (Bound)
variable {a O n N m k h i j x y z c d b q : Nat} {U V W T A : Tab} {u v t : Row}

def H (x : Nat) := x^x
def iter : Nat → Nat → Nat
| 0,x => x
| c+1,x => H (iter c x)

theorem hm (p : x ≤ y) (l : 2 ≤ x) : H x ≤ H y :=
  Nat.le_trans (Nat.pow_le_pow_left p x) (Nat.pow_le_pow_right (by omega) p)
theorem hg (l : 2 ≤ x) : x ≤ H x := pow_ge l (by omega)
theorem ig (c : Nat) (l : 2 ≤ x) : x ≤ iter c x := by
  induction c with
  | zero => exact Nat.le_refl _
  | succ c ih => exact Nat.le_trans ih (hg (by omega))
theorem im (c : Nat) (p : x ≤ y) (l : 2 ≤ x) : iter c x ≤ iter c y := by
  induction c with
  | zero => exact p
  | succ c ih => exact hm ih (Nat.le_trans l (ig c l))
theorem ia (c d x : Nat) : iter (c+d) x = iter d (iter c x) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [←Nat.add_assoc,iter,ih]; rfl
theorem ic (p : c ≤ d) (l : 2 ≤ x) : iter c x ≤ iter d x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [ia]; exact ig _ (Nat.le_trans l (ig _ l))

def Good (O : Nat) : Tab → Prop := fun U => ∀ u ∈ U, Sched.Map O u.src U u.f
inductive Nice (O : Nat) : Tab → Prop where
| mk {U : Tab} : Good O U → (∀ u ∈ U, Nice O u.src) → Nice O U

theorem Nice.row (p : Nice O U) (b : u ∈ U) : Sched.Map O u.src U u.f ∧ Nice O u.src := by
  cases p with | mk s t => exact ⟨s _ b,t _ b⟩
theorem Nice.ofRow (p : ∀ u ∈ U, Sched.Map O u.src U u.f ∧ Nice O u.src) : Nice O U :=
  .mk (fun u b => (p u b).1) (fun u b => (p u b).2)
theorem Nice.grow (p : Nice O U) (k : Nat) : Nice O (put k U) := by
  apply Nice.ofRow; intro u b
  rcases List.mem_append.mp b with l|l
  · exact ⟨(Sched.Map.left _ _ _).comp (p.row l).1,(p.row l).2⟩
  · cases List.mem_singleton.mp l; exact ⟨Sched.Map.left ..,p⟩

structure Valid (O N : Nat) (U : Tab) : Prop where
  ho : 2 ≤ O
  f : Fuel O N
  b : Bound O N U
  s : Nice O U

theorem Valid.grow (p : Valid O N U) (l : N ≤ m) (f : Fuel O m) (k : Nat) : Valid O m (put k U) :=
  ⟨p.ho,f,(p.b.relax l).grow k,p.s.grow k⟩

def ren (O N : Nat) (u : Row) (k : Nat) := rename O N u (birth O k)
def paste (O N : Nat) (U : Tab) (u : Row) (k : Nat) := glue u.src U (ren O N u k)
theorem Valid.jump (p : Valid O N U) (b : u ∈ U) (l : k < O) (g : H N ≤ m) (f : Fuel O m) :
    Valid O m (paste O N U u k) := by
  refine ⟨p.ho,f,(p.b.restore p.ho p.f b (.mk k [] id)).relax g,?_⟩
  have r : Move O N U u k := ⟨p.ho,p.f,p.b,b,l⟩
  apply Nice.ofRow; intro v h
  rcases List.mem_append.mp h with t|t
  · have z := (p.s.row b).2.row t
    exact ⟨(Sched.Map.left ..).comp z.1,z.2⟩
  obtain ⟨w,q,rfl⟩ := List.mem_map.mp t
  exact ⟨r.copy.map.comp (p.s.row q).1,(p.s.row q).2⟩

def Earn (O h : Nat) (U : Tab) (c : Nat) := ∀ ⦃N y⦄, Valid O N U → RunG O h U N y → iter c N ≤ y

def Prize (O N k : Nat) (U : Tab) (u : Row) (c : Nat) :=
  u.f (birth O k) = birth O k ∧ Earn O u.k (paste O N U u k) c
inductive Bills (O N k : Nat) (U : Tab) : Tab → Nat → Prop where
| nil : Bills O N k U [] 0
| skip {A : Tab} {c : Nat} {u : Row} : Bills O N k U A c → Bills O N k U (u::A) c
| add {A : Tab} {c : Nat} {u : Row} {d : Nat} : Prize O N k U u c → Bills O N k U A d → Bills O N k U (u::A) (c+d)

theorem Bills.zero : Bills O N k U A 0 := by
  induction A with
  | nil => exact .nil
  | cons _ _ ih => exact .skip ih

theorem Bills.only (b : u ∈ A) (p : Prize O N k U u c) : Bills O N k U A c := by
  induction A with
  | nil => cases b
  | cons t A ih =>
    rcases List.mem_cons.mp b with rfl|l
    · exact .add p .zero
    · exact .skip (ih l)

theorem Bills.pay (p : Bills O N k U A c) (w : Valid O N U) (l : k < O) :
    ∀ {m y}, H N ≤ m → Fuel O m → (∀ t ∈ A, t ∈ U) → SweepG O k U N A m y → iter c m ≤ y := by
  have e := w.ho
  have a := w.f.two e
  induction p with
  | nil => intro m y _ _ _ s; cases s; exact Nat.le_refl _
  | @skip A c u _ ih =>
    intro m y g f sub s
    have sub' := fun t (h : t ∈ A) => sub t (List.mem_cons_of_mem _ h)
    have m2 := f.two e
    cases s with
    | reject _ z =>
      have q := pow_ge m2 (show 1 ≤ N by omega)
      exact Nat.le_trans (im _ q m2) (ih (Nat.le_trans g q) (f.raise e (by omega)) sub' z)
    | invoke _ r z =>
      obtain ⟨q,d⟩ := progress e r f
      exact Nat.le_trans (im _ q m2) (ih (Nat.le_trans g q) d sub' z)
  | @add A c u d p _ ih =>
    intro m y g f sub s
    cases s with
    | reject h => have := p.1; omega
    | invoke _ r z =>
      have q := p.2 (w.jump (sub _ (.head _)) l g f) r
      obtain ⟨b,t⟩ := progress e r f
      rw [ia]; exact Nat.le_trans (im _ q (Nat.le_trans (f.two e) (ig _ (f.two e))))
        (ih (Nat.le_trans g b) t (fun _ h => sub _ (.tail _ h)) z)

theorem Earn.next (l : k < O) (p : ∀ N, Valid O N U → Bills O N k U U c)
    (q : Earn O k (put k U) d) : Earn O (k+1) U (1+c+d) := by
  intro N y v s
  cases s with
  | next z r =>
    have a := v.f.two v.ho
    have f := v.f.raise v.ho (show 1 ≤ N by omega)
    have b := (p N v).pay v l (Nat.le_refl _) f (fun _ h => h) z
    have h := advance v.ho z v.f f
    have u := Nat.le_trans (hg a) h.1
    rw [ia,ia]; exact Nat.le_trans (im _ b (Nat.le_trans (f.two v.ho) (ig _ (f.two v.ho))))
      (q (v.grow u h.2 k) r)

theorem Earn.zero : Earn O h U 0 := fun _ _ v s => (progress v.ho s v.f).1
theorem Earn.less (p : Earn O h U c) (l : d ≤ c) : Earn O h U d := fun _ _ v s =>
  Nat.le_trans (ic l (v.f.two v.ho)) (p v s)
theorem Earn.down (l : k ≤ h) (b : h ≤ O) (p : ∀ A, Earn O k (U++A) c) : Earn O h U c := by
  induction l generalizing U with
  | refl => rw [←List.append_nil U]; exact p []
  | @step h l ih =>
    have r : Earn O h (put h U) c := by
      apply ih (by omega); intro A; unfold put; rw [List.append_assoc]; apply p
    exact Earn.less (d:=c) (Earn.next b (fun _ _ => Bills.zero) r) (by omega)
end BBZ.DOne.Contest
