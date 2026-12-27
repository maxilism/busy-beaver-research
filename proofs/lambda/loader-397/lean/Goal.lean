-- maxilism | CC BY 4.0
import LPc
import RecC

/-! Two helpers for bounding Loader's number along a chain.
    The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open BBZ.Free

/-- A largest element. -/
theorem top {p : Nat → Prop} {b : Nat} (h0 : ∃ m, p m) (h : ∀ m, p m → m ≤ b) : ∃ M, p M ∧ ∀ m, p m → m ≤ M := by
  induction b with
  | zero => obtain ⟨m,q⟩ := h0; exact ⟨m,q,fun m' q' => by have := h m' q'; omega⟩
  | succ b ih =>
    by_cases c : p (b+1)
    · exact ⟨_,c,h⟩
    · exact ih fun m q => by
        have := h m q
        rcases Nat.lt_or_ge m (b+1) with l|l
        · omega
        · exact absurd (Nat.le_antisymm this l ▸ q) c

/-- x j has passed f₆(N), and N bounds what the program has computed so far. -/
def Past (x : Nat → Nat) (j N : Nat) : Prop := 99 ≤ N ∧ fgh 6 N ≤ x j
end FiniteTypes
