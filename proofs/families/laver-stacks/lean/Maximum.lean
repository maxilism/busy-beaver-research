-- maxilism | CC BY 4.0 for original contributions
/- Finite search space and existence of a largest halting time, without
   decidability of halting. No machine-specific assumptions. -/
namespace LaverStacks

structure Enum (α : Type) where
  all : List α
  complete : ∀ x, x ∈ all

namespace Enum
variable {α β : Type}

def fin (n : Nat) : Enum (Fin n) := ⟨List.finRange n, List.mem_finRange⟩
def bool : Enum Bool := ⟨[false,true], by intro x; cases x <;> simp⟩

def opt (a : Enum α) : Enum (Option α) :=
  ⟨none :: a.all.map some, by intro x; cases x <;> simp [a.complete]⟩

def product (a : Enum α) (b : Enum β) : Enum (α × β) :=
  ⟨a.all.flatMap fun x => b.all.map fun y => (x,y), by
    rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x, a.complete x, List.mem_map.mpr ⟨y, b.complete y, rfl⟩⟩⟩

def tab (a : Enum α) : (n : Nat) → Enum (Fin n → α)
  | 0 => ⟨[Fin.elim0], by
      intro x; exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)⟩
  | n+1 =>
    let b := product a (tab a n)
    let pack : (α × (Fin n → α)) → (Fin (n+1) → α) :=
      fun p => Fin.cases (motive := fun _ => α) p.1 p.2
    ⟨b.all.map pack, by
      intro f
      refine List.mem_map.mpr ⟨(f 0, fun i => f i.succ), b.complete _, ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => exact Fin.cases_zero
      | succ i => exact Fin.cases_succ i⟩

/-- The largest measured value, or zero if no measurements exist. -/
def Largest (R : α → Nat → Prop) (t : Nat) :=
  (t = 0 ∨ ∃ x, R x t) ∧ ∀ x k, R x k → k ≤ t

private theorem bounded (R : α → Nat → Prop)
    (det : ∀ x i j, R x i → R x j → i = j) (xs : List α) :
    ∃ t, (t = 0 ∨ ∃ x, R x t) ∧ ∀ x ∈ xs, ∀ k, R x k → k ≤ t := by
  induction xs with
  | nil => exact ⟨0, .inl rfl, fun x h => by simp at h⟩
  | cons x xs ih =>
    obtain ⟨t, ht, h⟩ := ih
    by_cases he : ∃ i, R x i
    · obtain ⟨i, hi⟩ := he
      refine ⟨max i t, ?_, ?_⟩
      · by_cases hle : i ≤ t
        · rwa [Nat.max_eq_right hle]
        · rw [Nat.max_eq_left (by omega : t ≤ i)]; exact .inr ⟨x, hi⟩
      · intro y hy j hj
        rcases List.mem_cons.mp hy with rfl|hm
        · rw [det _ _ _ hj hi]; exact Nat.le_max_left _ _
        · exact Nat.le_trans (h _ hm _ hj) (Nat.le_max_right _ _)
    · refine ⟨t, ht, ?_⟩
      intro y hy j hj
      rcases List.mem_cons.mp hy with rfl|hm
      · exact False.elim (he ⟨j,hj⟩)
      · exact h _ hm _ hj

theorem largest (a : Enum α) (R : α → Nat → Prop)
    (det : ∀ x i j, R x i → R x j → i = j) : ∃ t, Largest R t := by
  obtain ⟨t,ht,h⟩ := bounded R det a.all
  exact ⟨t, ht, fun x => h x (a.complete x)⟩

end Enum
end LaverStacks

#print axioms LaverStacks.Enum.largest
