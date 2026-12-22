-- maxilism | CC BY 4.0
import FFull
import FLoops
import Extensional

/-! The value of the 511-bit term, and the witness property of the chain that it climbs. The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace BBZ.Free
open FiniteTypes

/-- hzyhhzy's `small_witness`, same calculus (extensional finite-order
    arithmetic), for the loop-free counter. -/
theorem small_witness_ext {R : Nat → Nat → Prop} (d : Derivable (bound R)) :
    ∃ N, ∀ i, N ≤ i → ∃ w, w ≤ B i ∧ R i w := full_witness (lower d)

/-- Powers of two iterated k times from m. -/
def pows : Nat → Nat → Nat
  | 0, m => m
  | k+1, m => pows k (2^m)
theorem pows_mono (k) {m n : Nat} (h : m ≤ n) : pows k m ≤ pows k n := by
  induction k generalizing m n with
  | zero => exact h
  | succ k ih => exact ih (Nat.pow_le_pow_right (by decide) h)
theorem F_pows (k : Nat) : ∀ {A : Tab} (_ : Good ⟨k,A⟩) (m : Nat), pows k m ≤ F ⟨k,A⟩ m := by
  induction k with
  | zero => intro A ok m; exact F_ge ok m
  | succ k ih =>
    intro A ok m
    rw [F_succ ok]
    exact Nat.le_trans (pows_mono k (sweep_above ok m)) (ih (ok.inv (low_rel k A)) _)
/-- B at i is at least a tower of i twos on top of 2. -/
theorem B_pows (i : Nat) : pows i 2 ≤ B i := F_pows i (root_good i) 2
end BBZ.Free

namespace BBZ.Code
open BBZ.Head FiniteTypes
/-- The 511-bit term yields x 27 on two markers. The chain starts at 3, x 1 is at least
    2^16, and it never decreases. Any relation that extensional finite-order arithmetic
    proves total has, from some N on, a witness for x j that is at most x (j+1). -/
theorem term511 : ∃ x : Nat → Nat, x 0 = 3 ∧ 65536 ≤ x 1 ∧
    (∀ j, x j ≤ x (j+1) ∧ Free.B (x j) ≤ x (j+1) ∧ Free.pows (x j) 2 ≤ x (j+1)) ∧
    Runs (.close program []) [.mark,.mark] (x 27) ∧
    ∀ {R : Nat → Nat → Prop}, Derivable (bound R) →
      ∃ N, ∀ j, N ≤ x j → ∃ w, w ≤ x (j+1) ∧ R (x j) w := by
  refine ⟨iter Free.D 3,rfl,?_,?_,program_runs,?_⟩
  · have p : Free.pows 3 2 = 65536 := by decide
    rw [←p]
    exact Nat.le_trans (Free.B_pows 3) (Free.iter3_step 0)
  · intro j
    exact ⟨Free.D_up (Free.iter3 j).1,Free.iter3_step j,
      Nat.le_trans (Free.B_pows _) (Free.iter3_step j)⟩
  · intro R d
    obtain ⟨N,h⟩ := Free.small_witness_ext d
    refine ⟨N,fun j hj => ?_⟩
    obtain ⟨w,l,r⟩ := h _ hj
    exact ⟨w,Nat.le_trans l (Free.iter3_step j),r⟩
end BBZ.Code
#print axioms BBZ.Free.small_witness_ext
#print axioms BBZ.Code.term511
