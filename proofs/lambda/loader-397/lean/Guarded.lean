-- maxilism | CC BY 4.0 for original contributions
import GuardCost
import GTree
import GClosure

/- The residual problem is now a finite ordered-domain construction.
   No typed candidates, unrestricted proof trees, term semantics or
   Loader-specific numerical claims occur in its hypotheses. -/
set_option autoImplicit false
namespace BBZ.DOne
open FiniteTypes FiniteTypes.Guard BBZ.Free

def guardBudget (K P d : Nat) := fgh 90 (K+P+2*d+2^d+1000)

/-- An idle ordered frame must admit the outputs that *already* satisfy
    the exact definition. The proof also gives existence. -/
def FiniteClosure : Prop := ∀ K P d : Nat, 1 ≤ d →
  ∀ L : List (Template K (2*d)), L.length ≤ 2^d →
    ∃ A W M e, M ≤ guardBudget K P d ∧ closeCost (2*d) W e ≤ guardBudget K P d ∧
      OrderedFrame A K (2*d) W M P e ∧ ∀ t ∈ L, Admits A M P e t

/-- The reduction does not use typing. It works for every numerical
    relation and any unrestricted source tree within the source budget. -/
theorem restrictNumerical (c : FiniteClosure) {k K P d : Nat} {R : Nat → Nat → Prop}
    (hk : 100 ≤ k) (b : threshold K P d ≤ 2^(4*k+40)) (p : Tree K P d [(bound R).neg]) :
    ∃ K' d', threshold K' P d' ≤ fgh 101 k ∧ RTree K' P d' [(bound R).neg] := by
  have hd := guardHeight p
  obtain ⟨L,q,u⟩ := boundPlan p
  obtain ⟨A,W,M,e,m,r,f,s⟩ := c K P d hd L q
  exact ⟨_,_,guardCost hk b hd m r,u f.later f.slack (fun t i => f.solve t (s t i))⟩

theorem guardedBd (c : FiniteClosure) : RestrictedBd := by
  intro k r p
  obtain ⟨K,P,d,b,t⟩ := p.tree
  obtain ⟨K',d',w,u⟩ := restrictNumerical c p.1 b t
  exact ⟨K',P,d',w,u⟩

#print axioms restrictNumerical
#print axioms guardedBd
end BBZ.DOne
