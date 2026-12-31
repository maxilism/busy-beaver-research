-- maxilism | CC BY 4.0 for original contributions
import Maximum
import TMFinite

namespace LaverStacks
open TM

/-- All n-state k-symbol tables, without restrictions on the halting action. -/
def machines (n k : Nat) : Enum (Physical n k) :=
  ((Enum.product (Enum.fin k) (Enum.product Enum.bool (Enum.opt (Enum.fin n)))).tab k).tab n

theorem existsBB (n k : Nat) : ∃ t, Enum.Largest (@Physical.Halts n k) t :=
  (machines n k).largest _ fun _ _ _ a b => a.unique b

/-- Maximal number of transitions (including the halting transition), zero if
    no machine in this class halts. Start on the all-zero two-way tape. -/
noncomputable def BB (n k : Nat) := Classical.choose (existsBB n k)

theorem bb_spec (n k : Nat) : Enum.Largest (@Physical.Halts n k) (BB n k) :=
  Classical.choose_spec (existsBB n k)

theorem bb_ge {M : Machine} {n k t : Nat} (h : Size M n k) (hh : Halts M t) :
    t ≤ BB n k := (bb_spec n k).2 h.physical t ((h.halts_iff t).mpr hh)

end LaverStacks

#print axioms LaverStacks.existsBB
#print axioms LaverStacks.bb_spec
#print axioms LaverStacks.bb_ge
