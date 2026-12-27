-- maxilism | CC BY 4.0 for original contributions
import HighShort
import HighEmpty
import HighUnion

/- The numerical alphabet. Bind the set variable in the counterexample
   predicate so that numerical induction sees only numerical parameters. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {M P : Nat} {Γ : Hyps g}

def numbers : Form [n] := .ar fun _ => True
def numberOrder : Form [n,n] := natOrder

theorem baseTrans : RPrv M P 10 Γ (transitive (order numberOrder)) := natTrans

theorem baseAnti : RPrv M P 7 Γ (anti (order numberOrder)) := antiNat

theorem baseInhabited (w : 3 ≤ M) : RPrv M P 2 Γ (inhabited numbers) :=
  RPrv.some n w (RPrv.exHere (.arith fun _ _ => True.intro))

theorem baseWO (lo : high g ≤ 3) (w : 100 ≤ M) :
    RPrv M P 81 Γ (wo numbers numberOrder) := by
  let A : Form (n::g) := .ar fun _ => True
  have c : sz (counter A natOrder) ≤ 16 :=
    Nat.le_trans (counterSize _ _) (by change 16 ≤ 16; decide)
  have s : sz (minimum (counter A natOrder) natOrder) ≤ M := by
    refine Nat.le_trans (minBound _ _) ?_
    change max 3 (max (sz (counter A natOrder)) 0) + 11 ≤ M
    omega
  refine RPrv.have' _ s ((natLeast _ lo (by omega)).mono (by decide)) ?_
  exact fromCounter A natOrder (by change 53 ≤ M; omega) (.head _)

#print axioms baseWO
end FiniteTypes.Ordered.High
