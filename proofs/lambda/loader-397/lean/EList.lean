-- maxilism | CC BY 4.0 for original contributions
import ESeeds
import EJoin

/- Assemble the action for an arbitrary list from independently chosen
   single-template actions. The empty list is allowed. The initial block
   seeds every positive sort with the empty set. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered Guard
variable {t : Lev} {K H M P W : Nat} {L : List (Template K H)} {D : List (Act t)}

namespace RunSize

private theorem tall {a b m : Nat} (z : 5000*(a+b+100) ≤ m) : a+500*(b+1)+100 ≤ m := by
  have u : 500*(b+1) ≤ 500*(a+b+100) := Nat.mul_le_mul_left 500 (by omega)
  have v : a+100 ≤ a+b+100 := by omega
  generalize a+b+100 = x at *
  generalize 500*(b+1) = y at *
  omega

theorem seeded (q : RunSize D W M) (l : Local (fold D) K M P (W+500*(D.length+1)))
    (e : ∀ A ∈ seeds t, A ∈ D) : Seeded (fold D).prior (fold D).next K M P M := by
  intro g Δ B i u _ j v c
  have m := e _ (seedMem u)
  have h := q.oneIdle l m v c
  have b := q.small; have z := q.linear; have r := q.each _ m
  have a := firesSize (seed u) (whole B)
  have p : scale (fold D).prior + 1000 ≤ M :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) _) q.room
  have le := tall z
  refine RPrv.mono (d:=W+500*(D.length+1)+13+1) ?_ (Nat.le_trans (Nat.add_le_add_left (by decide : 14 ≤ 100) _) le)
  refine RPrv.have' _ (by rw [sz]; omega) h ?_
  exact (seedFill u p (.tail _ j) (.head _)).mono (Nat.le_trans b (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

theorem assemble (q : RunSize D W M) (big : K ≤ typeSlot t) (y : H ≤ W)
    (e : ∀ A ∈ seeds t, A ∈ D) (locality : ∀ A ∈ D, Local A K M P W)
    (covers : ∀ a ∈ L, ∃ A ∈ D, Handles A a W) :
    Generator (fold D).prior (fold D).next K H M P M L := by
  have l := q.applyFold locality
  have h := tall q.linear
  have b := q.small; have z := q.linear; have v := q.sizeBound
  have m : (fold D).size + 500 ≤ M := by clear h b big y; omega
  have p := q.bookSize
  refine ⟨big,by clear h v m; omega,?_,q.seeded l e,?_,?_⟩
  · have le : W+500*(D.length+1) ≤ M-50 := Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left (by decide) _) h)
    have x := (l.up le).laws m
    rwa [Nat.sub_add_cancel (by clear b z v m p; omega)] at x
  · exact (l.up (e:=M) (Nat.le_trans (Nat.le_add_right _ _) h)).safe
  · intro a i
    obtain ⟨A,iA,g⟩ := covers a i
    exact q.oneProgress l iA g

end RunSize

/-- No bound on numerical predicates, no enumeration of their syntax,
    and no requirement of a uniform implementation across templates. -/
theorem fromSingle (L : List (Template K H)) (big : K ≤ typeSlot t) (y : H ≤ W)
    (b : 200*typeSlot t+2000 ≤ W) (m : 5000*(W+(typeSlot t+L.length)+100)^2 ≤ M)
    (p : ∀ a ∈ L, ∃ A : Act t, Handles A a W) :
    ∃ (R N : Rule (cell t)), Generator R N K H M P M L := by
  obtain ⟨D,h,s,c⟩ := chooseActions L p
  have l : W ≤ M := by
    have u : 5000*(W+(typeSlot t+L.length)+100) ≤ M := by
      refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) m
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have x : ∀ A ∈ seeds t ++ D, A.size ≤ W ∧ Local A K M P W := by
    intro A i
    rcases List.mem_append.mp i with i|i
    · exact fromSeeds b l i
    · exact ⟨(s _ i).1,(s _ i).2 l⟩
  have q : RunSize (seeds t ++ D) W M := by
    refine ⟨b,fun A i => (x A i).1,Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)) m⟩
    have := seedsLength t
    rw [List.length_append,h]; omega
  refine ⟨_,_,q.assemble big y (fun A i => List.mem_append_left _ i) (fun A i => (x A i).2) ?_⟩
  intro a i
  obtain ⟨A,j,r⟩ := c a i
  exact ⟨A,List.mem_append_right _ j,r⟩

#print axioms RunSize.seeded
#print axioms fromSingle
end FiniteTypes.Birth
