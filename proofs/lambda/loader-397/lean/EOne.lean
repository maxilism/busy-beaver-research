-- maxilism | CC BY 4.0 for original contributions
import EData

/- Single-template interface. The action is chosen without knowing the
   other templates or the rule for their eventual ordered union. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered Guard
variable {g : Ctx} {t : Lev} {K H M P d W : Nat} {Γ : Hyps g} {A : Act t}

def atLevel : Nat → Lev
  | 0 => n
  | k+1 => pwr (atLevel k)

theorem slotLevel (k : Nat) : typeSlot (atLevel k) = k+3 := by
  induction k with
  | zero => rfl
  | succ _ ih => simp only [atLevel,typeSlot,ih]

theorem Act.weightBound (A : Act t) : weight A.prior A.next ≤ max (typeSlot t+2) A.size + 7*typeSlot t+220 := by
  have a : sz A.prior ≤ A.size := A.bound _ _
  have b : sz A.next ≤ A.size := A.bound _ _
  simp only [weight,scale,cost,cell,typeSlot]; omega

theorem Act.costBound (A : Act t) : cost A.prior ≤ max (typeSlot t+2) A.size := by
  have a : sz A.prior ≤ A.size := A.bound _ _
  simp only [cost,cell,typeSlot]; omega

/-- If an existing exact output is missing, this particular action can
    produce a point on the whole valid union. It need not be that output. -/
def Triggers (A : Act t) (R : Rule (cell t)) (M P d : Nat) (a : Template K H) :=
  ∀ {Δ : Hyps (book (cell t)::pwr a.el::a.ctx)},
    (∀ b ∈ exactHyps R a, b.up (book (cell t)) ∈ Δ) →
    joined R .z ∈ Δ → valid R .z ∈ Δ → (Guard.ok (guards R) (.s .z)).neg ∈ Δ →
    RPrv M P d Δ (fires A (whole .z))

/-- The action has small syntax, local proofs for arbitrary cuts, and
    an existence proof at the final union. Only the latter proof depends
    on the size of the *whole* union rule R. -/
structure Handles (A : Act t) (a : Template K H) (W : Nat) : Prop where
  size : A.size ≤ W
  law : ∀ {M P : Nat}, W ≤ M → Local A K M P W
  trigger : ∀ {M P : Nat} (R : Rule (cell t)), (W+scale R)^2 ≤ M →
    Triggers A R M P ((W+scale R)^2) a

theorem chooseActions (L : List (Template K H))
    (p : ∀ a ∈ L, ∃ A : Act t, Handles A a W) :
    ∃ D : List (Act t), D.length = L.length ∧
      (∀ A ∈ D, A.size ≤ W ∧ (∀ {M P : Nat}, W ≤ M → Local A K M P W)) ∧
      ∀ a ∈ L, ∃ A ∈ D, Handles A a W := by
  induction L with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons a L ih =>
    obtain ⟨A,h⟩ := p a (.head _)
    obtain ⟨D,e,f,q⟩ := ih (fun b m => p b (.tail _ m))
    refine ⟨A::D,by rw [List.length_cons,List.length_cons,e],?_,?_⟩
    · intro B i
      rcases List.mem_cons.mp i with rfl|i
      · exact ⟨h.size,h.law⟩
      · exact f B i
    · intro b i
      rcases List.mem_cons.mp i with rfl|i
      · exact ⟨A,.head _,h⟩
      · obtain ⟨B,m,r⟩ := q b i
        exact ⟨B,.tail _ m,r⟩

#print axioms chooseActions
end FiniteTypes.Birth
