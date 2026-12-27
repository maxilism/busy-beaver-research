-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import SSound
import Hierarchy

/- Scheduled comparison, based on d1 Path, Hierarchy and CountD.
   Free Return and the proof/extraction method: hzyhhzy. The budget bound applies directly to the scheduler output. -/
set_option autoImplicit false
namespace BBZ.DOne.Sched
open FiniteTypes
open BBZ.Free (tw_big threshold)

/-- The first growth child has the anchor and budget 4. Further growth
    children still have positive height and raise that budget. -/
theorem initial {q : Arena} {i : Nat} (eq : q.o = i)
    (root : q.ok (i-1) [Row.mk (i-1) [] id] 4)
    (H c : Nat) (pos : 1 ≤ H) (hc : 2*c+1 ≤ i) (hi : H+1 ≤ i)
    (big : i ≤ 2^(i-H+1)) : ∃ W : World q c, W.h = H ∧ i ≤ W.x := by
  have grow : ∀ j : Nat, j+2 ≤ i → ∃ W : World q c, W.h + j = i-1 ∧ 2^(j+2) ≤ W.x := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨⟨i-1,_,4,root,by decide,by omega,by omega⟩,rfl,Nat.le_refl _⟩
    | succ j ih =>
      intro hj
      obtain ⟨W,h,b⟩ := ih (by omega)
      obtain ⟨Z,_,e,g⟩ := W.raise (by omega)
      have : j+2 < 2^(j+2) := Nat.lt_two_pow_self
      exact ⟨Z,by omega,Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) g⟩
  obtain ⟨W,h,b⟩ := grow (i-H-1) (by omega)
  rw [show i-H-1+2 = i-H+1 by omega] at b
  exact ⟨W,by omega,Nat.le_trans big b⟩

variable {K d P : Nat} {R : Nat → Nat → Prop}

/-- Apply the restricted witness theorem inside a scheduler arena. -/
theorem pathWitness (p : RDer K d [(bound R).neg]) (i : Nat) (hi : 2*max d K+51 ≤ i)
    {y : Nat} (b : Supports i y) : ∃ w, w ≤ y ∧ R i w := by
  obtain ⟨q,eq,root,small⟩ := b
  let H := max (20+max d (5+i/1000)) (K+8)
  let c := max (K+8) 11
  have big : i ≤ 2^(i-H+1) := by
    have a : i/2 < 2^(i/2) := Nat.lt_two_pow_self
    have t : 2^(i/2+1) ≤ 2^(i-H+1) := Nat.pow_le_pow_right (by decide) (by unfold H; omega)
    rw [Nat.pow_succ] at t
    omega
  obtain ⟨W,h,nx⟩ := initial eq root H c (by unfold H; omega) (by unfold c; omega)
    (by unfold H; omega) big
  have l := tw_big (i/1000)
  unfold c H at *
  obtain ⟨w,⟨_,_,_,ok,le⟩,t⟩ := witnessAt p (s:=5+i/1000) W (by omega)
    (by omega) (by omega) (by omega) (by omega) nx
  exact ⟨w,Nat.le_trans le (small ok),t⟩

theorem sizeWitness (p : RTree K P d [(bound R).neg]) (i : Nat) (hi : threshold K P d ≤ i)
    {y : Nat} (b : Supports i y) : ∃ w, w ≤ y ∧ R i w := by
  have q : RDer K (load K P d) [(bound R).neg] := p.der
  refine pathWitness q i ?_ b
  have : (4*P+14)*d = 2*((2*P+7)*d) := by rw [←Nat.mul_assoc]; congr 1; omega
  unfold load threshold at *
  omega

theorem fghBound (m j i : Nat) (index : j < 2^m) (enough : 2*m+73 ≤ i)
    {y : Nat} (b : Supports i y) : fgh j i ≤ y := by
  obtain ⟨w,t,r⟩ := pathWitness (R:=graph (fgh j)) (balanced m j index) i (by omega) b
  exact (show w = fgh j i from r) ▸ t

#print axioms initial
#print axioms sizeWitness
#print axioms fghBound
end BBZ.DOne.Sched
