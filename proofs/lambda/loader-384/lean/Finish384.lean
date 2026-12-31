-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import RelabelRun
set_option autoImplicit false
namespace BBZ.DOne.Port384.Auxiliary
open Phys
open Udigit (tm tm_two tm_lt)
variable {o : Nat}

theorem double_tm (ho : 2 ≤ o) {a b : Nat} (l : a < b) : 2 * tm o a ≤ tm o b := by
  have p : o^a < o^b := Nat.pow_lt_pow_right ho l
  have r := Nat.pow_le_pow_right (show 0 < o by omega) (show o^a + 1 ≤ o^b from p)
  rw [Nat.pow_succ,Nat.mul_comm] at r
  exact Nat.le_trans (Nat.mul_le_mul_right _ ho) r

theorem restore {L : Ladder} (ho : 4 ≤ o) (b : Built L o o) :
    ∃ M, Match L M o ∧ hl M o 1 = tm o 1 := by
  have two : 2 ≤ o := by omega
  have pos : 0 < tm o 1 := by have := tm_two two 1;omega
  let M := set L o 1 (tm o 1) pos
  have one : hl M o 1 = tm o 1 := set_at pos
  have eq (k : Nat) (s : 2 ≤ k) (l : k < o) : hl L o k = hl M o k := by
    refine (ite_eq_right ?_).symm
    rintro ⟨_,e⟩
    unfold lev at e
    omega
  have a := (@ready L o o ho (Nat.le_refl _) b).1
  have g : @Good L o o := @Built.good L o o b a
  have q : hl L o 2 = tm o 3 := @ColdAttack.label_two o _ L two (b.run _ (by decide) (by omega))
  have high (j : Nat) (l : 2 ≤ j) (u : j < o) : High o (hl L o j) := by
    refine ⟨?_,@Good.pow L o o g j u⟩
    rw [←q]
    rcases Nat.eq_or_lt_of_le l with e|z
    · rw [e];exact Nat.le_refl _
    exact Nat.le_of_lt (a _ _ z u)
  have h0 : hl M o 0 = 1 := (set_low (L:=L) (K:=1) pos (by omega) 0 (by decide)).symm.trans b.zero
  have g' : @Good M o o := by
    constructor
    · intro j l
      change ∃ c, hl M o j = o^c
      rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl|rfl|h
      · exact ⟨0,h0.trans (Nat.pow_zero o).symm⟩
      · exact ⟨_,one⟩
      · rw [←eq j h l]; exact @Good.pow L o o g j l
    · intro i j ij l
      change hl M o i < hl M o j
      by_cases j1 : j = 1
      · subst j;rw [show i = 0 by omega,h0,one];exact tm_two two _
      have j2 : 2 ≤ j := by omega
      rw [←eq _ j2 l]
      rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl|rfl|h
      · rw [h0];exact Nat.lt_of_lt_of_le (tm_two two _) (high j j2 l).1
      · rw [one];exact Nat.lt_of_lt_of_le (tm_lt two (by decide : 1 < 3)) (high j j2 l).1
      · rw [←eq i h (by omega)];exact a _ _ ij l
  exact ⟨M,⟨ho,⟨g,by rw [b.one]; exact double_tm two (by decide),high⟩,
    ⟨g',by rw [one]; exact double_tm two (by decide),fun k s l => by rw [←eq k s l];exact high k s l⟩,eq⟩,one⟩

theorem rounds (ho : 4 ≤ o) : ∃ y, ColdReader.Sparse.HasRound o y := by
  obtain ⟨F,b⟩ := make ho (show 2 ≤ o by omega) (Nat.le_refl _)
  obtain ⟨M,p,e⟩ := restore ho b
  obtain ⟨y,_,r⟩ := @finish F o o ho (Nat.le_refl _) b
  refine ⟨y,M,?_,@empty_run M o o y F p b (Nat.le_refl _) r⟩
  intro k pos ko
  change @RunG M o k [] o (hl M o k)
  by_cases l : k = 1
  · subst k
    have num : tm o 1 = o^o := by rw [tm,Nat.pow_one]
    rw [e,num]
    exact @RunG.next M o 0 [] o o _ (@SweepG.done M _ _ _ _ _) (@RunG.zero M _ _ _)
  · rw [←p.eq k (by omega) ko]
    exact @empty_run M o k _ F p b (Nat.le_of_lt ko) (b.run k (by omega) ko)

theorem needed : ColdReader.Sparse.Needed := fun _ b => rounds (by have := b.large; omega)

open BBZ.Beta (church closedAt)
open ColdReader (program bits)
theorem result384 :
    (Audit.encode program = Audit.bits bits ∧ bits.length = 384 ∧
      Audit.decode 384 (Audit.bits bits) = some (program, []) ∧ (Audit.encode program).length = 384 ∧
      closedAt 0 program = true) ∧
    (∀ m, Loader.Returns m ↔ m = Loader.number) ∧
    ∃ Y, Loader.number < Y ∧
      (∀ u, (Audit.Many program u ∧ Audit.redexFree u = true) ↔ u = church Y) ∧
      (Audit.encode (church Y)).length = 5*Y+6 := by
  obtain ⟨code,len,dec,_,cl⟩ := ColdReader.literal384
  have r := T397.sufficient.1
  exact ⟨⟨code,len,dec,by rw [code,Audit.bits,List.length_map,len],cl⟩,
    fun m => ⟨fun h => h.unique r,fun h => h ▸ r⟩,ColdReader.Sparse.conditional384 needed⟩

#print axioms rounds
#print axioms needed
#print axioms result384
end BBZ.DOne.Port384.Auxiliary
