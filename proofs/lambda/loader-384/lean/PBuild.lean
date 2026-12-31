-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import Sparse384
import Udigit
set_option autoImplicit false
namespace BBZ.DOne.Port384
open Phys

inductive Low (K : Nat) : Tab → Prop where
  | mk {T : Tab} (lt : ∀ ⦃t : Row⦄, t ∈ T → t.k < K) (sub : ∀ ⦃t : Row⦄, t ∈ T → Low K t.src) : Low K T

theorem Low.lt {K : Nat} {T : Tab} {t : Row} (v : Low K T) (e : t ∈ T) : t.k < K := by
  cases v with | mk l _ => exact l e
theorem Low.sub {K : Nat} {T : Tab} {t : Row} (v : Low K T) (e : t ∈ T) : Low K t.src := by
  cases v with | mk _ s => exact s e
theorem Low.empty (K : Nat) : Low K [] := by constructor <;> intro t e <;> cases e
theorem Low.grow {K k : Nat} {T : Tab} (v : Low K T) (h : k < K) : Low K (put k T) := by
  constructor <;> intro t e <;> rcases List.mem_append.mp e with m|m
  · exact v.lt m
  · cases List.mem_singleton.mp m; exact h
  · exact v.sub m
  · cases List.mem_singleton.mp m; exact v
theorem Low.glue {K : Nat} {T : Tab} {t : Row} {u : Nat → Nat} (v : Low K T) (e : t ∈ T) :
    Low K (glue t.src T u) := by
  have w := v.sub e
  constructor <;> intro s b <;> rcases List.mem_append.mp b with m|m
  · exact w.lt m
  · obtain ⟨a,h,rfl⟩ := List.mem_map.mp m; exact v.lt (t:=a) h
  · exact w.sub m
  · obtain ⟨a,h,rfl⟩ := List.mem_map.mp m; exact v.sub (t:=a) h

/-- Label of a true height. -/
abbrev hl (L : Ladder) (o k : Nat) : Nat := @lab L o (lev o k)

/-- Two ladders agree on true heights below K. -/
def Agree (o K : Nat) (L M : Ladder) : Prop := ∀ k, k < K → hl L o k = hl M o k

variable {o n h K : Nat} {L M : Ladder} {T : Tab} {t s : Row}

theorem lev_lev {j : Nat} (h : j < o) : lev o (lev o j) = j := by unfold lev; omega

theorem ptag_eq (a : hl L o s.k = hl M o s.k) : @ptag L o (sh o s) = @ptag M o (sh o s) :=
  congrArg s.f a

theorem prename_eq (I : Nat) (a : ∀ s ∈ t.src, hl L o s.k = hl M o s.k) (x : Nat) :
    @prename L o n (sh o t) I x = @prename M o n (sh o t) I x := by
  unfold prename
  rw [sh_src,shade_map,List.foldl_map,List.foldl_map]
  generalize (if x < I then x else n*x) = y
  suffices h : ∀ (A : Tab) (y : Nat), (∀ s ∈ A, hl L o s.k = hl M o s.k) →
      A.foldl (fun y s => if @pmatch L o (sh o t) I x (sh o s) then @ptag L o (sh o s) else y) y =
      A.foldl (fun y s => if @pmatch M o (sh o t) I x (sh o s) then @ptag M o (sh o s) else y) y from h _ y a
  intro A
  induction A with
  | nil => intro _ _; rfl
  | cons s A ih =>
    intro y b
    have e := b s (.head _)
    have p := ptag_eq (s:=s) e
    have q : @pmatch L o (sh o t) I x (sh o s) ↔ @pmatch M o (sh o t) I x (sh o s) := by
      unfold pmatch
      rw [p]
      change _ ∧ hl L o s.k > _ ↔ _ ∧ hl M o s.k > _
      rw [e]
    rw [List.foldl_cons,List.foldl_cons,ih _ fun u m => b u (.tail _ m)]
    congr 1
    by_cases c : @pmatch L o (sh o t) I x (sh o s)
    · rw [ite_eq_left c,ite_eq_left (q.mp c),p]
    · rw [ite_eq_right c,ite_eq_right fun d => c (q.mpr d)]

theorem ret_eq (a : Agree o K L M) (v : Low K T) (e : t ∈ T) : @ret L o n T t = @ret M o n T t := by
  unfold ret
  have p : @prename L o n (sh o t) (hl L o t.k) = @prename M o n (sh o t) (hl M o t.k) := by
    funext x
    rw [a _ (v.lt e)]
    exact prename_eq _ (fun s m => a _ ((v.sub e).lt m)) x
  exact congrArg (glue t.src T) p

theorem laws_eq (a : Agree o K L M) (v : Low K T) (e : t ∈ T) (w : @Laws L o n t) : @Laws M o n t := by
  have p (x : Nat) : @prename L o n (sh o t) (hl L o t.k) x = @prename M o n (sh o t) (hl M o t.k) x := by
    rw [a _ (v.lt e)]
    exact prename_eq _ (fun s m => a _ ((v.sub e).lt m)) x
  refine ⟨v.lt e |> fun _ => @Laws.lt L _ _ _ w,?_,?_⟩
  · intro j l b
    have q := @Laws.higher L _ _ _ w _ l b
    have small : lev o j < K := by have := v.lt e; unfold lev at l ⊢; omega
    have r : @lab L o j = @lab M o j := by have := a _ small; unfold hl at this; rwa [lev_lev b] at this
    rw [← r]; exact (p _).symm.trans q
  · intro s m l
    have q := @Laws.undo L _ _ _ w _ m l
    have r := ptag_eq (s:=s) (a _ ((v.sub e).lt m))
    rw [← r]; exact (p _).symm.trans q

/-- A run below height K never sees a label at height K or above. -/
theorem local_run (a : Agree o K L M) {y : Nat} (r : @RunG L o h T n y) :
    h ≤ K → Low K T → @RunG M o h T n y := by
  refine @RunG.rec L o (fun h T n y _ => h ≤ K → Low K T → @RunG M o h T n y)
    (fun k T n A m y _ => k < K → Low K T → (∀ t ∈ A, t ∈ T) → @SweepG M o k T n A m y)
    ?_ ?_ ?_ ?_ ?_ h T n y r
  · intro _ _ _ _; exact .zero
  · intro _ _ _ _ _ _ _ ih ig l v; exact .next (ih l v fun _ m => m) (ig (Nat.le_of_lt l) (v.grow l))
  · intro _ _ _ _ _ _ _; exact .done
  · intro _ _ _ _ _ _ _ g _ ih l v b
    have e := a _ (v.lt (b _ (.head _)))
    unfold hl at e; rw [e] at g
    exact .reject g (ih l v fun _ m => b _ (.tail _ m))
  · intro _ _ _ _ _ _ _ _ g w big _ _ ih ig l v b
    have m := b _ (.head _)
    have e := a _ (v.lt m)
    unfold hl at e; rw [e] at g
    have c := ih (Nat.le_of_lt (v.lt m)) (v.glue m)
    rw [ret_eq a v m] at c
    exact .invoke g (laws_eq a v m w) big c (ig l v fun _ q => b _ (.tail _ q))

/-- Change one label, at height K of radix o. -/
@[instance_reducible] def set (L : Ladder) (o K y : Nat) (pos : 0 < y) : Ladder :=
  ⟨fun p j => if p = o ∧ j = lev o K then y else L.lab p j,by
    intro p j b; split
    · exact pos
    · exact L.pos b⟩

theorem set_at {y : Nat} (pos : 0 < y) : hl (set L o K y pos) o K = y := ite_eq_left ⟨rfl,rfl⟩
theorem set_low {y : Nat} (pos : 0 < y) (lt : K < o) : Agree o K L (set L o K y pos) := by
  intro k l
  refine (ite_eq_right ?_).symm
  rintro ⟨_,e⟩
  unfold lev at e; omega
end BBZ.DOne.Port384
