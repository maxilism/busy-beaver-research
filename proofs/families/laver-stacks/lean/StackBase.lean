-- maxilism | CC BY 4.0 for original contributions
/- Finite-table and ordered-stack interfaces. Ordered-stack algorithm and
   Laver machine family due to hzyhhzy (busy-beaver-results/multicolor-laver). -/
namespace LaverStacks

abbrev Stack := List Nat

def Valid (N : Nat) : Stack → Prop
  | [] => True
  | a :: t => 4 ≤ a ∧ a ≤ N ∧ Valid a t

def seven : Stack := [6,6,6,6,5,4]
def ten : Stack := [5,5,5,5,5,4]

/-- A positive-representative Laver table at a single width. -/
structure Table (N : Nat) where
  op : Nat → Nat → Nat
  top : ∀ b, 1 ≤ b → b ≤ N → op N b = b
  first : ∀ a, 1 ≤ a → a < N → op a 1 = a+1
  next : ∀ a b, 1 ≤ a → a < N → 1 ≤ b → b < N → op a (b+1) = op (op a b) (a+1)
  bounds : ∀ a b, 1 ≤ a → a < N → 1 ≤ b → b ≤ N → a < op a b ∧ op a b ≤ N

abbrev Family := (n : Nat) → Table (2^n)

def Hit (T : Family) (root : Stack) (n : Nat) : Prop :=
  root.foldl (T n).op (2^n) ≠ 2^n

def First (p : Nat → Prop) (n : Nat) : Prop := p n ∧ ∀ i, i < n → ¬ p i

def Wins (T : Family) (root : Stack) (n : Nat) : Prop :=
  3 ≤ n ∧ Hit T root n ∧ ∀ i, 3 ≤ i → i < n → ¬ Hit T root i

/-- A hit at any tested order gives a first hit at or below that order. -/
theorem first_win {T : Family} {root : Stack} {m : Nat} (hm : 3 ≤ m) (hit : Hit T root m) :
    ∃ n, n ≤ m ∧ Wins T root n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases ex : ∃ i, i < m ∧ 3 ≤ i ∧ Hit T root i
    · obtain ⟨i,hi,lo,h⟩ := ex
      obtain ⟨n,le,w⟩ := ih i hi lo h
      exact ⟨n, by omega, w⟩
    · exact ⟨m, Nat.le_refl m, hm, hit, fun i lo lt h => ex ⟨i,lt,lo,h⟩⟩

/-- A path of k strictly positive macro moves. -/
inductive Chain {σ : Type} (later : σ → σ → Prop) : Nat → σ → σ → Prop where
  | nil (s : σ) : Chain later 0 s s
  | cons {k : Nat} {s u v : σ} : later s u → Chain later k u v → Chain later (k+1) s v

/-- Ordered stack simulation. `later` is one or more physical steps.
    `stop` means eventual halting. Boot is supplied separately. -/
structure Spec {σ : Type} (later : σ → σ → Prop) (stop : σ → Prop)
    (cfg : Nat → Stack → σ) (root : Stack) : Prop where
  pop : ∀ N t, 8 ≤ N → Valid N t → later (cfg N (N::t)) (cfg N t)
  single : ∀ N a, 8 ≤ N → 4 ≤ a → a < N → stop (cfg N [a])
  expand : ∀ N a b t, 8 ≤ N → a < N → 4 ≤ b → b ≤ a → Valid b t →
    later (cfg N (a::b::t)) (cfg N (List.replicate b (a+1) ++ t))
  retry : ∀ N, 8 ≤ N → later (cfg N []) (cfg (2*N) root)

end LaverStacks

#print axioms LaverStacks.first_win
