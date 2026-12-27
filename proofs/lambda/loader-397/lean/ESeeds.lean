-- maxilism | CC BY 4.0 for original contributions
import EIdle
import ESeed

/- Include a parameter-free empty set action for every positive sort.
   Tags for the different sorts can overlap neither as points nor as
   arguments to a template. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {t i j : Lev} {K M P W : Nat}

private def roster (t : Lev) : (i : Lev) → Le i t → List (Act t)
  | n, _ => []
  | pwr i, u => seed u :: roster t i (toLevel i t (by have := High.raiseSlot u; simp only [typeSlot] at this; omega))

def seeds (t : Lev) := roster t t (.refl _)

private theorem rosterLength (u : Le i t) : (roster t i u).length + 3 = typeSlot i := by
  induction i with
  | n => rfl
  | pwr i ih => rw [roster,List.length_cons,typeSlot,← ih (toLevel i t (by have := High.raiseSlot u; simp only [typeSlot] at this; omega))]

theorem seedsLength (t : Lev) : (seeds t).length ≤ typeSlot t := by
  have := rosterLength (Le.refl t); unfold seeds; omega

private theorem seedRoster (u : Le i t) (v : Le (pwr j) t) (l : typeSlot (pwr j) ≤ typeSlot i) :
    seed v ∈ roster t i u := by
  induction i with
  | n => have := typeSlot_pos j; simp only [typeSlot] at l; omega
  | pwr i ih =>
    rw [roster]
    by_cases a : typeSlot (pwr j) ≤ typeSlot i
    · exact .tail _ (ih _ a)
    have e : j = i := slotEq (by simp only [typeSlot] at a l; omega)
    subst j
    rw [levelEq v u]; exact .head _

theorem seedMem (u : Le (pwr i) t) : seed u ∈ seeds t := seedRoster (.refl _) u (High.raiseSlot u)

private theorem fromRoster (u : Le i t) {A : Act t} (m : A ∈ roster t i u) :
    ∃ j, ∃ v : Le (pwr j) t, A = seed v := by
  induction i with
  | n => cases m
  | pwr i ih =>
    rw [roster] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨i,u,rfl⟩
    · exact ih _ m

theorem fromSeeds (w : 200*typeSlot t+2000 ≤ W) (b : W ≤ M) {A : Act t} (m : A ∈ seeds t) :
    A.size ≤ W ∧ Local A K M P W := by
  obtain ⟨j,v,rfl⟩ := fromRoster (.refl t) m
  exact ⟨by rw [seedSize]; omega,(seedLocal v (by omega)).up w⟩

#print axioms seedMem
end FiniteTypes.Birth
