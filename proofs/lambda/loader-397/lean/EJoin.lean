-- maxilism | CC BY 4.0 for original contributions
import EFold
import EIdle

/- A particular template need not win the priority contest. If no
   eligible point can be emitted, each component is itself idle. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered Guard
variable {g : Ctx} {t : Lev} {K H M P W d : Nat} {Γ : Hyps g} {A : Act t}
variable {D : List (Act t)} {B : V g (book (cell t))} {a : Template K H}

structure RunSize (D : List (Act t)) (W M : Nat) : Prop where
  small : 200*typeSlot t+2000 ≤ W
  each : ∀ A ∈ D, A.size ≤ W
  space : 5000 * (W+D.length+100)^2 ≤ M

namespace RunSize

theorem linear (q : RunSize D W M) : 5000*(W+D.length+100) ≤ M := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) q.space
  rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)

theorem sizeBound (q : RunSize D W M) : (fold D).size ≤ W + 6*D.length :=
  foldSize (by have := q.small; omega) q.each

theorem bookSize (q : RunSize D W M) : weight (fold D).prior (fold D).next ≤ 2*W+6*D.length := by
  have := q.small; have := q.sizeBound
  exact Nat.le_trans (Act.weightBound _) (by omega)

theorem trigger (q : RunSize D W M) : (W + scale (fold D).prior)^2+500 ≤ M := by
  have p : W + scale (fold D).prior ≤ 6*(W+D.length+100) := by
    have := q.bookSize; unfold weight at this; omega
  have z := Nat.pow_le_pow_left p 2
  rw [Nat.mul_pow] at z
  have u := q.space
  have h : 1 ≤ (W+D.length+100)^2 := Nat.one_le_pow _ _ (by omega)
  omega

theorem room (q : RunSize D W M) : weight (fold D).prior (fold D).next + 1000 ≤ M := by
  have := q.bookSize; have := q.linear; omega

theorem applyFold (q : RunSize D W M) (p : ∀ A ∈ D, Local A K M P W) :
    Local (fold D) K M P (W+500*(D.length+1)) :=
  foldLocal p (by have := q.linear; have := q.sizeBound; omega)

theorem oneIdle (q : RunSize D W M) (l : Local (fold D) K M P (W+500*(D.length+1)))
    (m : A ∈ D) (v : valid (fold D).prior B ∈ Γ) (c : closed (fold D).next B ∈ Γ) :
    RPrv M P (W+500*(D.length+1)+13) Γ (fires A (whole B)).neg := by
  have b := q.linear; have p := q.sizeBound; have k := q.small
  have z := firesSize (fold D) (whole B)
  refine RPrv.have' _ (by rw [sz]; omega) (l.inert (by have := q.room; omega) v c) ?_
  exact (foldIdle (by omega) (.head _) m).mono (by omega)

private theorem shortStep {a b m : Nat} (h : 5000*(a+b+100) ≤ m) : a + 500*(b+1)+10 ≤ m-2+1 := by
  have u : 500*(b+1) ≤ 500*(a+b+100) := Nat.mul_le_mul_left 500 (by omega)
  have v : a+100 ≤ a+b+100 := by omega
  generalize a+b+100 = x at *
  generalize 500*(b+1) = y at *
  omega

theorem oneProgress (q : RunSize D W M) (l : Local (fold D) K M P (W+500*(D.length+1)))
    (m : A ∈ D) (h : Handles A a W) : Progress (fold D).prior (fold D).next M P M a := by
  have b := q.linear; have p := q.sizeBound; have k := q.small
  have u := q.each A m
  have r := q.room
  have z := q.trigger
  have le1 : W + 500*(D.length+1)+10 ≤ M-2+1 := shortStep b
  have le2 : 50*(D.length+1) ≤ M-2 := by omega
  have le3 : weight (fold D).prior (fold D).next + 500 ≤ M := by exact Nat.le_trans (Nat.add_le_add_left (by decide) _) r
  have le4 : (fold D).size+500 ≤ M := by clear k u r z le1 le2 le3; omega
  intro Δ s j v n
  have firesOne := h.trigger (M:=M) (P:=P) (fold D).prior (by omega) s j v n
  have y := freshSize (fold D).next (.z : V (book (cell t)::pwr a.el::a.ctx) (book (cell t)))
  have e := firesSize (fold D) (whole (.z : V (book (cell t)::pwr a.el::a.ctx) (book (cell t))))
  have e' := firesSize A (whole (.z : V (book (cell t)::pwr a.el::a.ctx) (book (cell t))))
  have y' : cost (fold D).next + 1000 ≤ M := by exact Nat.le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) _) r
  refine RPrv.mono (d:=M-2+2) ?_ (by omega)
  refine RPrv.contra ?_ (by omega)
  refine RPrv.have' _ (by rw [sz]; omega) ((l.idle le3 (.tail _ v) (.head _)).mono le1) ?_
  refine RPrv.have' _ (by rw [sz]; omega) ((foldIdle (S:=whole .z) le4 (.head _) m).mono le2) ?_
  exact RPrv.negE (.head _) ((firesOne.thin fun _ i => .tail _ (.tail _ (.tail _ i))).mono (by omega))

end RunSize
#print axioms RunSize.oneProgress
end FiniteTypes.Birth
