-- maxilism | CC BY 4.0 for original contributions
import Execution155
import Result397
set_option autoImplicit false
set_option maxRecDepth 20000
namespace FreeReturn
open BBZ.DOne.T397 (program numeral397 chain)
open BBZ.DOne.Rev (V)

theorem run397 : Halts (chain V 16 + 2) (D (start program)) :=
  start_halts (BBZ.Head.observe numeral397)
/-! ### A conventional two-way infinite tape -/
structure Phys where
  q : Nat
  pos : Int
  tape : Int → Bool
def Phys.step (c : Phys) : Phys :=
  let a := act c.q (c.tape c.pos)
  ⟨a.2.2, if a.2.1 then c.pos+1 else c.pos-1, fun i => if i = c.pos then a.1 else c.tape i⟩
/-- The machine halts at transition n exactly. The transition entering the halt counts. -/
def Phys.HaltsAt : Nat → Phys → Prop
  | 0, c => c.q = 155
  | n+1, c => c.q ≠ 155 ∧ Phys.HaltsAt n c.step
def Phys.view (c : Phys) : Cfg :=
  ⟨c.q, fun n => c.tape (c.pos-1-n), fun n => c.tape (c.pos+n)⟩
theorem Phys.view_step (c : Phys) : c.step.view = FreeReturn.step c.view := by
  obtain ⟨q,p,t⟩ := c
  have h0 : t (p + ((0:Nat):Int)) = t p := by simp
  simp only [Phys.step,Phys.view,FreeReturn.step,h0]
  generalize act q (t p) = a
  obtain ⟨w,m,k⟩ := a
  cases m with
  | true =>
    simp only [go, ite_true]
    congr 1 <;> funext n
    · cases n with
      | zero => simp [cons]
      | succ n =>
        simp only [cons]
        rw [ite_eq_right (by omega)]; congr 1; omega
    · simp only [tail]
      rw [ite_eq_right (by omega)]; congr 1; omega
  | false =>
    simp only [go, Bool.false_eq_true, ite_false]
    congr 1 <;> funext n
    · simp only [tail]
      rw [ite_eq_right (by omega)]; congr 1; omega
    · rcases n with _ | _ | n
      · simp only [cons]
        rw [ite_eq_right (by omega)]; congr 1
      · simp only [cons]
        rw [ite_eq_left (by omega)]
      · simp only [cons,tail]
        rw [ite_eq_right (by omega)]; congr 1; omega
theorem Phys.halts_of {n : Nat} {d : Cfg} : ∀ {c : Phys}, Runs n c.view d → d.q = 155 → c.HaltsAt n := by
  induction n with
  | zero => intro c r e; cases r; exact e
  | succ n ih =>
    intro c r e
    cases r with
    | cons h r => rw [← Phys.view_step] at r; exact ⟨h, ih r e⟩
end FreeReturn
#print axioms FreeReturn.run397
#print axioms FreeReturn.Phys.halts_of
