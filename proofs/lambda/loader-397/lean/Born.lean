-- maxilism | CC BY 4.0 for original contributions
import Guarded
import BFrame

/- The remaining proof obligation is local generation of outputs from
   a finite list. Neither the order nor its laws are assumed here. -/
set_option autoImplicit false
namespace BBZ.DOne
open FiniteTypes FiniteTypes.Guard FiniteTypes.Birth BBZ.Free

def birthBudget (K P d : Nat) := fgh 80 (K+P+2*d+2^d+1000)

def BirthRules : Prop := ∀ K P d : Nat, 1 ≤ d →
  ∀ L : List (Template K (2*d)), L.length ≤ 2^d →
    ∃ (t : Lev) (R N : Birth.Rule (Ordered.cell t)) (M e : Nat),
      M ≤ birthBudget K P d ∧ e ≤ birthBudget K P d ∧ Generator R N K (2*d) M P e L

theorem birthCost {t : Lev} {K P d M e : Nat} {L : List (Template K (2*d))}
    {R N : Birth.Rule (Ordered.cell t)} (g : Generator R N K (2*d) M P e L)
    (w : M ≤ birthBudget K P d) (h : e ≤ birthBudget K P d) :
    M ≤ guardBudget K P d ∧ closeCost (2*d) (Birth.width R N K) (measure R N e) ≤ guardBudget K P d := by
  let n := K+P+2*d+2^d+1000
  have nn := Nat.zero_le (2^d)
  have hn : 1000 ≤ n := by omega
  let b := fgh 80 n
  change M ≤ b at w
  change e ≤ b at h
  have l : n ≤ b := fgh_ge 80 n
  have z : 500*b ≤ fgh 2 b :=
    Nat.le_trans (Nat.mul_le_mul_left 500 (Nat.le_mul_of_pos_right _ (by omega))) (f2_big (by omega))
  have q : fgh 2 b ≤ fgh 90 n := Nat.le_trans (fgh_lvl (j:=80) (by decide) (by omega))
    (Nat.le_trans (fgh_two (by omega)) (fgh_lvl (by decide) (by omega)))
  have r : 500*b ≤ guardBudget K P d := Nat.le_trans z q
  have := g.space
  unfold closeCost Birth.width Birth.measure
  constructor <;> omega

theorem birthClosure (rules : BirthRules) : FiniteClosure := by
  intro K P d hd L l
  obtain ⟨t,R,N,M,e,w,h,g⟩ := rules K P d hd L l
  obtain ⟨mw,wh⟩ := birthCost g w h
  exact ⟨_,_,_,_,mw,wh,g.frame,g.admits⟩

theorem birthBd (rules : BirthRules) : RestrictedBd := guardedBd (birthClosure rules)

#print axioms birthCost
#print axioms birthClosure
#print axioms birthBd
end BBZ.DOne
