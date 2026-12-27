-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Spine397
import Rows397
/- Use a low anchor to return to the first level in a sibling block. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
open Driver
variable {a O H n k N Y : Nat} {T U : Tab} {R : Rel}

/-- The first a growth steps produce precisely the a low anchors. -/
theorem start (ha : 2 ≤ a) (ho : 2*a+2 ≤ O) (r : RunG O O [] O Y) :
    ∃ N, O ≤ N ∧ RunG O (O-1-a+1) (anchors O a) N Y := by
  have pos : 2 ≤ O := by omega
  suffices ∀ i, i < O → ∃ N, O ≤ N ∧ RunG O (O-1-i+1) (anchors O i) N Y from
    this a (by omega)
  intro i hi
  induction i with
  | zero =>
    rw [show O-1-0+1 = O by omega,anchors]
    exact ⟨_,Nat.le_refl _,r⟩
  | succ i ih =>
    obtain ⟨N,e,q⟩ := ih (by omega)
    cases q with
    | next s g =>
      have f := Nat.le_trans pos e
      rw [show O-1-(i+1)+1 = O-1-i by omega,anchors]
      exact ⟨_,Nat.le_trans e (advance pos s f f),g⟩

/-- An anchor at level k is guaranteed to invoke. Inside that invocation,
    follow the growth continuation to cursor a. Only k low anchors remain
    required. The shifted copies witness the same old table. -/
theorem spend (ha : 2 ≤ a) (ho : 2*a+2 ≤ O) (hN : 2 ≤ N) (b : k<a) (hH : 0<H)
    (p : Rep a O n (k+1) R T U) (r : RunG O H U N Y) :
    ∃ M V E Z, N ≤ M ∧ Rep a O n k E T V ∧ RunG O (O-1-a+1) V M Z ∧ Z ≤ Y := by
  have pos : 2 ≤ O := by omega
  let u := Row.mk (lev O k) (anchors O k) id
  have e : u ∈ U := by
    obtain ⟨V,v⟩ := p.2.1
    rw [v,anchors,put]
    exact List.mem_append_left _ (List.mem_append_right _ (.head _))
  cases r with
  | zero => omega
  | next s g =>
    obtain ⟨x,z,l,laws,c,q⟩ := identityChild pos hN hN s e rfl
    have j : lev O u.k = k := by change O-1-(O-1-k) = k; omega
    obtain ⟨E,rp⟩ := p.spend b ho laws j rfl
    have h : O-1-a+1 ≤ u.k := by change O-1-a+1 ≤ O-1-k; omega
    obtain ⟨V,M,d,w,_⟩ := descent pos (Nat.le_trans hN l) c h
    have j' := progress pos g (Nat.le_trans hN (advance pos s hN hN))
    exact ⟨_,_,_,_,Nat.le_trans l d,rp.right V,w,Nat.le_trans q j'⟩

/-- From the already charged first growth, build siblings up to level
    2a−1 before spending an anchor. Their saved projections all retain it. -/
theorem regrow (ha : 2 ≤ a) (ho : 2*a+2 ≤ O) (hN : 2 ≤ N) (b : k<a)
    (p : Rep a O n (k+1) R T U) (r : RunG O (O-1-a) (put (O-1-a) U) N Y) :
    ∃ M V E Z, N ≤ M ∧ Rep a O n k E (put k T) V ∧ RunG O (O-1-a+1) V M Z ∧ Z ≤ Y := by
  obtain ⟨V,P,e,g,c⟩ := extendBand ha ho hN r
  obtain ⟨M,W,E,Z,d,q⟩ := spend ha ho (Nat.le_trans hN e) b (by omega : 0 < O-2*a) (p.grow b c) g
  exact ⟨M,W,E,Z,Nat.le_trans e d,q⟩

#print axioms start
#print axioms spend
#print axioms regrow
end BBZ.DOne.Rev
