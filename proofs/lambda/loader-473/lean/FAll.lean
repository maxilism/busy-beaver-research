-- maxilism | CC BY 4.0
import FFull
import FLoops
import Extensional

/-! The value of the 473-bit term, and the witness property of the chain that it climbs. The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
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
/-- The 473-bit term yields x 16 on two markers. The chain starts 2, 256, a tower
    of height 256 on top of 256, and never decreases. Any relation that extensional
    finite-order arithmetic proves total has, from some N on, a witness at x j below x (j+1). -/
theorem term473 : ∃ x : Nat → Nat, x 0 = 2 ∧ x 1 = 256 ∧ Free.pows 256 256 ≤ x 2 ∧
    (∀ j, x j ≤ x (j+1) ∧ Free.B (x j) ≤ x (j+1) ∧ Free.pows (x j) 2 ≤ x (j+1)) ∧
    Runs (.close program []) [.mark,.mark] (x 16) ∧
    ∀ {R : Nat → Nat → Prop}, Derivable (bound R) →
      ∃ N, ∀ j, N ≤ x j → ∃ w, w ≤ x (j+1) ∧ R (x j) w := by
  refine ⟨iter Free.DN 2,rfl,Free.DN_two,?_,?_,program_runs,?_⟩
  · have h := Free.DN_from (x:=256) (by decide)
    have e : iter Free.DN 2 2 = Free.DN 256 := by
      change Free.DN (iter Free.DN 2 1) = _
      rw [show iter Free.DN 2 1 = 256 from Free.DN_two]
    rw [e]
    exact Nat.le_trans (Free.F_pows 256 (root_good 256) 256) h
  · intro j
    exact ⟨Free.DN_up (Free.iterN_two j),Free.iterN_step j,
      Nat.le_trans (Free.B_pows _) (Free.iterN_step j)⟩
  · intro R d
    obtain ⟨N,h⟩ := Free.small_witness_ext d
    refine ⟨N,fun j hj => ?_⟩
    obtain ⟨w,l,r⟩ := h _ hj
    exact ⟨w,Nat.le_trans l (Free.iterN_step j),r⟩
end BBZ.Code
#print axioms BBZ.Free.small_witness_ext
#print axioms BBZ.Code.term473
