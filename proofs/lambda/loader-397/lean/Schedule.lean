-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import GhostMove
/- In this comparison round every row tests the same cut, set by the current height. -/
set_option autoImplicit false
namespace BBZ.DOne.Schedule
open Driver
open Ghost (Bound emptyBound)

mutual
  inductive RunG (o : Nat) : Nat → Tab → Nat → Nat → Prop where
    | zero {T n} : RunG o 0 T n n
    | next {k T n m y} : SweepG o k T n T (n^n) m →
        RunG o k (put k T) m y → RunG o (k+1) T n y
  inductive SweepG (o : Nat) : Nat → Tab → Nat → Tab → Nat → Nat → Prop where
    | done {k T n m} : SweepG o k T n [] m m
    | reject {k T n m t js y} : 2 * birth o k < t.f (birth o k) → SweepG o k T n js (m^n) y →
        SweepG o k T n (t::js) m y
    | invoke {k T n m t js z y} : t.f (birth o k) = birth o k →
        RunG o t.k (glue t.src T (rename o n t (birth o k))) m z →
        SweepG o k T n js z y → SweepG o k T n (t::js) m y
end

variable {o n m k h y x : Nat} {T A : Tab} {t : Row} {js : Tab} {z : Node}

def Total (o : Nat) (z : Node) := ∀ {n}, Fuel o n → Bound o n z.tab →
  ∃ y, n ≤ y ∧ Fuel o y ∧ RunG o z.ht z.tab n y

/- The virtual-pin relation allows a cut with any pure label. The dummy
   row only instantiates the `s.k` parameter of Ghost.Bound.ret/restore. -/
private theorem sweep (ho : 2 ≤ o) (f : Fuel o n) (a : Bound o n T)
    (ih : ∀ w, Ghost.Child o w ⟨k+1,T⟩ → Total o w)
    (j : ∀ t ∈ js, t ∈ T) (q : Fuel o m) (b : n^n ≤ m) :
    ∃ y, m ≤ y ∧ Fuel o y ∧ SweepG o k T n js m y := by
  induction js generalizing m with
  | nil => exact ⟨_,Nat.le_refl _,q,.done⟩
  | cons t js tail =>
    have p := j _ (.head _)
    have sub : ∀ t ∈ js, t ∈ T := fun _ i => j _ (.tail _ i)
    let s := Row.mk k [] id
    by_cases ok : Ghost.accepts o t s
    · obtain ⟨x,l,v,r⟩ := ih _ (a.ret ho f p ok k) q ((a.restore ho f p s).relax b)
      obtain ⟨y,le,g,w⟩ := tail sub v (Nat.le_trans b l)
      exact ⟨y,Nat.le_trans l le,g,.invoke (a.fixed ho p ok) r w⟩
    · have hn := f.two ho
      have v := pow_ge (q.two ho) (show 1 ≤ n by omega)
      obtain ⟨y,le,g,w⟩ := tail sub (q.raise ho (by omega)) (Nat.le_trans b v)
      exact ⟨y,Nat.le_trans v le,g,.reject (Nat.lt_of_not_le ok) w⟩

theorem solve (ho : 2 ≤ o) (g : Ghost.Good o z) : Total o z := by
  induction g with
  | intro z _ ih =>
    rcases z with ⟨(_|k),T⟩
    · exact fun f _ => ⟨_,Nat.le_refl _,f,.zero⟩
    intro n f a
    have hn := f.two ho
    obtain ⟨m,b,u,q⟩ := sweep ho f a ih (fun _ i => i) (f.raise ho (m:=n) (by omega)) (Nat.le_refl _)
    have l := Nat.le_trans (pow_ge hn (show 1 ≤ n by omega)) b
    obtain ⟨y,d,e,v⟩ := ih _ .grow u ((a.relax l).grow k)
    exact ⟨_,Nat.le_trans l d,e,.next q v⟩

theorem round (ho : 2 ≤ o) :
    ∃ y, o^o ≤ y ∧ Fuel o y ∧ RunG o o [] o y := by
  cases o with
  | zero => contradiction
  | succ k =>
    have f := Fuel.first ho
    obtain ⟨y,b,u,h⟩ := solve ho ((Ghost.root_good (k+1) (k+1)).inv .grow) f ((emptyBound ho f).grow k)
    exact ⟨_,b,u,.next .done h⟩

theorem progress (ho : 2 ≤ o) (h : RunG o k T n y) : Fuel o n → n ≤ y ∧ Fuel o y := by
  induction h using RunG.rec
      (motive_2 := fun _ _ n _ m x _ => 2 ≤ n → Fuel o m → m ≤ x ∧ Fuel o x) with
  | zero => exact fun f => ⟨Nat.le_refl _,f⟩
  | next _ _ ih ig =>
    intro f
    have a := f.two ho
    obtain ⟨b,g⟩ := ih a (f.raise ho (by omega))
    obtain ⟨c,z⟩ := ig g
    exact ⟨Nat.le_trans (pow_ge a (by omega)) (Nat.le_trans b c),z⟩
  | done => rename_i f; exact ⟨Nat.le_refl _,f⟩
  | reject _ _ ih =>
    rename_i l f
    obtain ⟨b,g⟩ := ih l (f.raise ho (by omega))
    exact ⟨Nat.le_trans (pow_ge (f.two ho) (by omega)) b,g⟩
  | invoke _ _ _ ih ig =>
    rename_i l f
    obtain ⟨b,g⟩ := ih f
    obtain ⟨c,z⟩ := ig l g
    exact ⟨Nat.le_trans b c,z⟩

theorem deterministic (p : RunG o k T x y) : ∀ {z}, RunG o k T x z → y = z := by
  induction p using RunG.rec
    (motive_2 := fun k T n js m x _ => ∀ {y}, SweepG o k T n js m y → x = y) with
  | zero => intro z q; cases q; rfl
  | next _ _ ih ig =>
    intro z q; cases q with
    | next l g => cases ih l; exact ig g
  | done => rename_i z q; cases q; rfl
  | reject _ _ ih =>
    rename_i z q; cases q with
    | reject _ e => exact ih e
    | invoke => omega
  | invoke _ _ _ ih ig =>
    rename_i z q; cases q with
    | reject => omega
    | invoke _ a b => cases ih a; exact ig b

noncomputable section

def V (o : Nat) := if h : 2 ≤ o then (round h).choose else o

theorem spec (l : 2 ≤ o) : o^o ≤ V o ∧ Fuel o (V o) ∧ RunG o o [] o (V o) := by
  rw [V,dite_eq_left l]; exact (round l).choose_spec

def chain : Nat → Nat
  | 0 => 2
  | j+1 => V (chain j)

theorem chain_two (j : Nat) : 2 ≤ chain j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact (spec ih).2.1.two ih

theorem chain_step (j : Nat) : RunG (chain j) (chain j) [] (chain j) (chain (j+1)) :=
  (spec (chain_two j)).2.2

#print axioms round
#print axioms progress
#print axioms deterministic
#print axioms chain_step
end
end BBZ.DOne.Schedule
