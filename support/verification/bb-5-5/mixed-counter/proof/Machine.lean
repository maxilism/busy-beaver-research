/- The blank run of U: first writing halt, elapsed time and nonzero count. -/
import Compose
namespace BB55Machine
open Raw Raw.Q Raw.S Raw.Dir Raw.M BB55Growth BB55Compose

theorem certifiedRules : Rules where
  one1 n p := ⟨_,rankOneL1 U p n⟩
  oneS k n p := ⟨_,regularL1 U p k n⟩
  two k n p := by cases k <;> exact ⟨_,regularL2 U p _ n⟩
  three k n p := ⟨_,regularL3 U k n p⟩
  four k n p := ⟨_,U_L4 k n p⟩
  rank1Three n p := ⟨_,rankOneL3 U p n⟩
  halt b := by
    obtain ⟨k,n⟩ := b
    unfold normal BB55Compose.D
    rw [zeroBlank]; cases k <;> exact ⟨_,regularL5 U _ n⟩

abbrev runU := run U

def initial : Cfg := ⟨Q.A,blank,s0,blank⟩

/-- From the blank initial configuration to the entire halted tape. -/
theorem exactFinal : ∃ t, runU t initial = fin finalPair :=
  seq (show Goes initial bootEnd from ⟨153,boot⟩) (afterBoot certifiedRules)

private theorem rep_inside (x : S) (k : Nat) (p : Side) (j : Nat) (hj : j < k) : rep x k p j = x := by
  induction k generalizing j with
  | zero => omega
  | succ k ih => cases j with
    | zero => rfl
    | succ j => exact ih j (by omega)
private theorem rep_after (x : S) (k : Nat) (p : Side) (j : Nat) : rep x k p (j+k) = p j := by
  induction k with | zero => rfl | succ k ih => exact ih

/-- Exhibit more than `2 * f_(omega+3)(2)` distinct cells of value 2
    immediately in a consecutive block to the right of the halted head.
    `right 0` is the immediate right neighbor. -/
theorem blank_halt_large_block : ∃ t offset K : Nat,
    (runU t initial).q = Z ∧ 2*fw3 2 < K ∧
    ∀ j < K, (runU t initial).right (j+offset) = s2 := by
  obtain ⟨t,ht⟩ := exactFinal
  have blockWitness (p : St) (hp : 2*fw3 2 < val p) :
      ∃ a K, 2*fw3 2 < K ∧ ∀ j < K, (fin p).right (j+a) = s2 := by
    let K := p.2+(p.1+2)+2
    let a := if p.1=0 then 1 else 0
    exact ⟨a,K,Nat.lt_of_lt_of_le hp (by change p.2 ≤ p.2+(p.1+2)+2; omega),
      fun j hj => (rep_after s3 a (rep s2 K blank) j).trans (rep_inside s2 K blank j hj)⟩
  obtain ⟨a,K,hK,h⟩ := blockWitness finalPair final_ones
  exact ⟨t,a,K,ht ▸ rfl,hK,fun j hj => ht ▸ h j hj⟩

private theorem later (t : Nat) (c : Cfg) : runU (t+1) c = step U (runU t c) := by
  induction t generalizing c with | zero => rfl | succ t ih => exact ih (step U c)

def outBlank (k : Nat) (c : Cfg) := ∀ j, k ≤ j → c.left j = s0 ∧ c.right j = s0
private theorem outside_step {k : Nat} {c : Cfg} (hc : outBlank k c) : outBlank (k+1) (step U c) := by
  intro j hj
  cases j with
  | zero => omega
  | succ j =>
    have h0 := hc j (by omega); have h2 := hc (j+2) (by omega)
    obtain ⟨q,l,x,r⟩ := c
    simp only [step]
    rcases hh : canonicalTable U q x with ⟨w,d,q'⟩
    cases d with
    | L => exact ⟨h2.1,h0.2⟩
    | R => exact ⟨h0.1,h2.2⟩
private theorem outside (t : Nat) : outBlank t (runU t initial) := by
  induction t with
  | zero => exact fun _ _ => ⟨rfl,rfl⟩
  | succ t ih => rw [later]; exact outside_step ih

/-- First writing halt, a certified number K of distinct nonzero cells, and
    the raw time bound for the very same blank run; no schedule hypotheses. -/
theorem U_lower_bound : ∃ t a K : Nat,
    (runU t initial).q = Z ∧ (∀ u < t, (runU u initial).q ≠ Z) ∧
    2*fw3 2 < K ∧ K ≤ t ∧ ∀ j < K, (runU t initial).right (j+a) = s2 := by
  obtain ⟨t,a,K,hz,lb,h⟩ := blank_halt_large_block
  refine ⟨t,a,K,hz,?_,lb,?_,h⟩
  · exact fun _ hu => firstHalt U t initial hz hu
  · apply Nat.le_of_not_gt; intro hc
    have h2 := h t hc
    have h0 := (outside t (t+a) (by omega)).2
    rw [h2] at h0; contradiction

private theorem scoreFin (p : St) : score (fin p) (productivity p) := by
  let a := if p.1 = 0 then 1 else 0
  let b := p.2+(p.1+2)+2
  have h : score (fin p) (a+b+2) := haltedScore a b
  have e : a+b+2 = productivity p := by change a+(p.2+(p.1+2)+2)+2 = p.2+(p.1+2)+4+a; omega
  exact e ▸ h

/-- The literal nonzero cardinality of the halted canonical tape is the
    stated recursive value; that value exceeds the stated hierarchy bound. -/
theorem U_exact_score : ∃ t, (runU t initial).q = Raw.Q.Z ∧
    score (runU t initial) (productivity finalPair) ∧ 2*fw3 2 < productivity finalPair := by
  obtain ⟨t,ht⟩ := exactFinal
  exact ⟨t,ht ▸ rfl,ht ▸ scoreFin finalPair,final_bound⟩

#print axioms U_lower_bound
#print axioms U_exact_score
end BB55Machine
