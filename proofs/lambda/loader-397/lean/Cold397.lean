-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Tint397
/- The first saved row uses the original radix as its multiplier. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
open Driver
open Ghost (Use)
variable {o j x : Nat}

private theorem emptyPure (p : Use o [] x j) : x = birth o j := by
  cases p with
  | pure _ => rfl
  | sub b _ | image b _ => cases b

private theorem singlePure {k : Nat} (p : Use o [.mk k [] id] x j) : x = birth o j := by
  cases p with
  | pure _ => rfl
  | sub b e | image b e => cases List.mem_singleton.mp b; exact emptyPure e

/-- The first cut is maximal. The sole changed pure acquires the exceptional
    level-zero tint, meeting (not strictly below) the bound after rejection. -/
theorem cold397 (ho : 2 ≤ o) {k : Nat} (e : k+1 = o) :
    let t := Row.mk k [] id
    let T := [t]
    Laws o o t ∧ Ghost.Split o T t (lev o t.k) (rename o o (sh o t) (birth o (lev o t.k))) ∧
    Bound o (o^o) (ret o o T t) ∧ Valid o (ret o o T t) := by
  let t := Row.mk k [] id
  let T := [t]
  let u := rename o o (sh o t) (birth o (lev o t.k))
  have level : lev o t.k = 0 := by change o-1-k = 0; omega
  have val : Valid o T := (Valid.empty o).grow (k:=k) (by omega) (by omega)
  have first (j : Nat) (hj : j < o) : u (birth o j) = if j = 0 then o^o else birth o j := by
    unfold u rename
    rw [sh_src,level,show t.src = [] from rfl,shade_nil,List.foldl_nil]
    by_cases z : j = 0
    · subst j
      rw [ite_eq_right (Nat.lt_irrefl _),ite_eq_left rfl,birth,exp,Nat.sub_zero,Nat.mul_comm,
          ←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ o)]
    · rw [ite_eq_right z,ite_eq_left ((birth_ord ho hj (by omega)).mpr (by omega))]
  have lim (j : Nat) : birth o j < o^o := birth_lt ho (Fuel.first ho) j
  refine ⟨⟨show k < o by omega,?_,?_⟩,⟨fun _ => birth o 0,?_⟩,?_,?_⟩
  · intro j l h
    exact (first j h).trans (ite_eq_right (by omega))
  · intro s b; cases b
  · intro x j p
    have h := p.lt
    have eq := singlePure p
    change (lev o t.k < j ∧ j < o ∧ x = birth o j ∧ u x = x) ∨
      (j < lev o t.k ∧ Use o [] (u x) j ∧ t.f (u x) = x) ∨
      (¬Use o [] (u x) j ∧ birth o 0 = x)
    rw [eq,first j h,level]
    by_cases z : j = 0
    · subst j
      rw [ite_eq_left rfl]
      exact .inr (.inr ⟨fun bad => (Nat.ne_of_lt (lim 0)) (emptyPure bad).symm,rfl⟩)
    · exact .inl ⟨by omega,h,rfl,ite_eq_right z⟩
  · change Bound o (o^o) [Row.shift u t]
    intro x j p
    cases p with
    | pure l => exact (Bound.empty ho) (.pure l)
    | sub b q => cases List.mem_singleton.mp b; exact (Bound.empty ho) q
    | image b q =>
      cases List.mem_singleton.mp b
      rename_i y
      have h := q.lt
      change Tint o j (u y) ∧ u y ≤ o^o
      rw [emptyPure q,first j h]
      split
      · rename_i z; exact ⟨⟨h,.inr ⟨z,Fuel.first ho⟩⟩,Nat.le_refl _⟩
      · exact ⟨Tint.born h,Nat.le_of_lt (lim _)⟩
  · apply val.glue (t:=t) (.head _) (u:=u)
    intro x i y j p q eq
    have hi := p.lt
    have hj := q.lt
    rw [singlePure p,singlePure q] at eq ⊢
    rw [first i hi,first j hj] at eq
    have a := lim i
    have b := lim j
    split at eq <;> split at eq <;> first | omega | subst i; subst j; rfl

#print axioms cold397
end BBZ.DOne.Rev
