-- maxilism | CC BY 4.0 for original contributions
/- Equations for the ordered-stack 7×4 encoding due to hzyhhzy
   (busy-beaver-results/multicolor-laver). -/
import StackBase

namespace Seven

abbrev rep := @List.replicate Nat

def Good (U : List Nat) := ∀ x ∈ U, x = 1 ∨ x = 2

def count (U : List Nat) := U.count 1

def wire (N : Nat) : List Nat → List Nat
  | [] => rep (N-3) 1
  | a :: t => rep (N-a) 1 ++ 2 :: wire a t

open LaverStacks

theorem rep_succ (i x : Nat) : rep (i+1) x = x :: rep i x := List.replicate_succ

theorem rep_succ' (i x : Nat) : rep (i+1) x = rep i x ++ [x] := List.replicate_succ'

theorem rep_add (i j x : Nat) : rep (i+j) x = rep i x ++ rep j x := by
  induction i with
  | zero => simp [rep]
  | succ i ih =>
    rw [Nat.succ_add, rep_succ, rep_succ, ih, List.cons_append]

theorem wire_nil (N : Nat) : wire N [] = rep (N-3) 1 := rfl

theorem wire_pop (N : Nat) (t : List Nat) : wire N (N :: t) = 2 :: wire N t := by
  simp [wire, rep]

theorem wire_good (N : Nat) (t : List Nat) : Good (wire N t) := by
  intro x hx
  induction t generalizing N with
  | nil =>
    rw [wire] at hx
    exact .inl (List.mem_replicate.mp hx).2
  | cons a t ih =>
    rw [wire, List.mem_append, List.mem_cons] at hx
    rcases hx with h | h | h
    · exact .inl (List.mem_replicate.mp h).2
    · exact .inr h
    · exact ih a h

theorem wire_count (N : Nat) (t : List Nat) (hN : 3 ≤ N) (ht : Valid N t) :
    count (wire N t) + 3 = N := by
  unfold count
  induction t generalizing N with
  | nil =>
    rw [wire, List.count_replicate_self]
    omega
  | cons a t ih =>
    obtain ⟨h4, ha, h⟩ := ht
    have := ih a (by omega) h
    rw [wire, List.count_append, List.count_replicate_self, List.count_cons]
    simp
    omega

theorem wire_root (N : Nat) :
    wire N seven = rep (N-6) 1 ++ [2,2,2,2,1,2,1,2,1] := rfl

private theorem wire_head (N a : Nat) (t : List Nat) (ha : a < N) :
    wire N (a::t) = rep (N-a-1) 1 ++ [1,2] ++ wire a t := by
  rw [wire, show N-a = (N-a-1)+1 by omega, rep_succ', Nat.add_sub_cancel]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem wire_single (N a : Nat) (ha : a < N) :
    wire N [a] = rep (N-a-1) 1 ++ [1,2] ++ rep (a-3) 1 := by
  rw [wire_head N a [] ha, wire_nil]

private theorem wire_shift (M N : Nat) (t : List Nat) (hNM : N ≤ M) (hN : 3 ≤ N)
    (ht : Valid N t) : wire M t = rep (M-N) 1 ++ wire N t := by
  cases t with
  | nil => rw [wire, wire, show M-3 = M-N+(N-3) by omega, rep_add]
  | cons a t =>
    obtain ⟨_,ha,_⟩ := ht
    rw [wire, wire, show M-a = M-N+(N-a) by omega, rep_add, List.append_assoc]

private theorem wire_eqs (a b : Nat) (t : List Nat) :
    wire a (List.replicate b a ++ t) = rep b 2 ++ wire a t := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [List.replicate_succ, List.cons_append, wire_pop, ih, rep_succ,
      List.cons_append]

private theorem wire_copies (N a b : Nat) (t : List Nat) (hb : 0 < b) :
    wire N (List.replicate b a ++ t) = rep (N-a) 1 ++ rep b 2 ++ wire a t := by
  cases b with
  | zero => omega
  | succ b =>
    rw [List.replicate_succ, List.cons_append, wire, wire_eqs, rep_succ,
      List.append_assoc, List.cons_append]

theorem wire_expand (N a b : Nat) (t : List Nat) (ha : a < N) (hb : 4 ≤ b) (hba : b ≤ a)
    (ht : Valid b t) :
    Good (wire b t) ∧ count (wire b t) + 3 = b ∧
    wire N (a::b::t) = rep (N-a-1) 1 ++ [1,2] ++ rep (a-b) 1 ++ [2] ++ wire b t ∧
    wire N (List.replicate b (a+1) ++ t) =
      rep (N-a-1) 1 ++ rep b 2 ++ rep (a-b) 1 ++ [1] ++ wire b t := by
  refine ⟨wire_good b t, wire_count b t (by omega) ht, ?_, ?_⟩
  · rw [wire_head N a _ ha, wire]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [wire_copies N (a+1) b t (by omega), wire_shift (a+1) b t (by omega) (by omega) ht,
      show N-(a+1) = N-a-1 by omega, show a+1-b = (a-b)+1 by omega, rep_succ']
    simp only [List.append_assoc]

end Seven

#print axioms Seven.rep_succ
#print axioms Seven.rep_succ'
#print axioms Seven.rep_add
#print axioms Seven.wire_nil
#print axioms Seven.wire_pop
#print axioms Seven.wire_good
#print axioms Seven.wire_count
#print axioms Seven.wire_root
#print axioms Seven.wire_single
#print axioms Seven.wire_expand
