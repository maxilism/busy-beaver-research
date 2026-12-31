-- maxilism | CC BY 4.0 for original contributions
import TenInitial
import TenDouble
import TenRetry
import TenExpand

/- 10×3 simulation of hzyhhzy's ordered-stack algorithm.
   TenInitial: blank → root and dispatch on first two stack entries.
   TenExpand: symbolic entry insertion using TenSweeps.
   TenDouble, TenRetry: symbolic retry on empty stack, also using TenSweeps. -/
namespace Ten
open TM LaverStacks

/-- The bounds in `size` cannot be reduced even when measured by closure
    of the initial segments of states and symbols under the table. -/
theorem size_min {n k : Nat} (h : Size M n k) : 10 ≤ n ∧ 3 ≤ k := by
  obtain ⟨hn, _, hk, hsize⟩ := h
  have hA := hsize ⟨0,hn⟩ ⟨0,hk⟩
  change 2 < k ∧ (5 < n ∨ (5 : Nat) = 26) at hA
  have hD := hsize ⟨3,by omega⟩ ⟨0,hk⟩
  change 0 < k ∧ (9 < n ∨ (9 : Nat) = 26) at hD
  omega

private theorem again (N : Nat) (hN : 8 ≤ N) :
    Later M (cfg N []) (cfg (2*N) ten) := by
  have h := double (N-2) (by omega)
  rw [show 2*(N-2) = (2*N-5)+1 by omega] at h
  exact h.trans (retry (2*N-5))

theorem spec : Spec (Later M) (Stop M) cfg ten where
  pop N t _ _ := pop N t
  single N a _ _ ha := single N a ha
  expand N a b t hN ha hb hle hv :=
    (expandPrefix N a b t ha).trans (expand N a b t hN ha hb hle hv)
  retry := again

end Ten

#print axioms Ten.size_min
#print axioms Ten.spec
