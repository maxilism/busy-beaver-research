-- maxilism | CC BY 4.0
import BudCold
namespace Bud
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

def machineText : String := "0La0Rc_1RZ1RI_0RF1RM_0LR1RA_0RF1Rf_1LU1RG_0RB1RE_1RV1RI_1RH1RJ_1RK0RL_1RC1RL_0RJ1RJ_0RN1RN_0RO0RM_0LP1RM_1RQ0LU_0LR1RX_1LC1LS_0LT0LA_1LU1LP_0LT1LF_1LW1LP_0RQ1LW_0RY1RY_1RQ0RX_0Ld1Lb_1La1RS_1RA0Lb_1LD1Le_0LW0La_1RN1RY"

private def symbol (k : Nat) : Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYabcdefZ".toList.getD k '?'

private def actionCode (q b : Nat) : String :=
  match physical q b with
  | none => "---"
  | some (w,d,y) =>
    String.mk ["01".toList.getD w '?', if d then 'R' else 'L', symbol y]

def render : String :=
  String.intercalate "_" ((List.range 31).map fun q => actionCode q 0 ++ actionCode q 1)

theorem rendered : render = machineText := by decide

theorem externalZ : physical 31 0 = none ∧ physical 31 1 = none := ⟨rfl,rfl⟩

#print axioms rendered
#print axioms externalZ
#print axioms startup
end Bud
