-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Progress397
/- Extract a descendant of a reverse schedule derivation with budget bounds. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
open Driver
variable {a O H k N M Y : Nat} {U A : Tab} {t : Row}

/-- Growth from height H down to k adds an identity row at every height
    in [k,H). Its source contains the entire original table as a prefix. -/
theorem descent (ho : 2 ≤ O) (f : 2 ≤ N) (r : RunG O H U N Y) (l : k ≤ H) :
    ∃ V M, N ≤ M ∧ RunG O k (U++V) M Y ∧
      ∀ j, k ≤ j → j < H → ∃ u ∈ V, u.k=j ∧ u.f=id ∧ ∃ W, u.src=U++W := by
  induction l generalizing U N with
  | refl => exact ⟨[],N,Nat.le_refl _,by simpa using r,by intros; omega⟩
  | @step h _ ih =>
    cases r with
    | next s g =>
      have p := advance ho s f f
      obtain ⟨V,M,e,w,c⟩ := ih (Nat.le_trans f p) g
      let u := Row.mk h U id
      have z : put h U ++ V = U ++ u :: V := by rw [put,List.append_assoc]; rfl
      rw [z] at w
      refine ⟨u::V,M,Nat.le_trans p e,w,?_⟩
      intro j i jh
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ jh) with rfl|jb
      · exact ⟨u,.head _,rfl,rfl,[],(List.append_nil _).symm⟩
      obtain ⟨v,d,y,q,W,x⟩ := c j i jb
      exact ⟨v,.tail _ d,y,q,u::W,x.trans (by rw [put,List.append_assoc]; rfl)⟩

/-- The caller has already paid for its sweep at cursor a. Include the
    newly appended row in the sibling interval, then stop at cursor 2a. -/
theorem extendBand (ha : 2 ≤ a) (ho : 2*a+2 ≤ O) (f : 2 ≤ N)
    (r : RunG O (O-1-a) (put (O-1-a) U) N Y) :
    ∃ V M, N ≤ M ∧ RunG O (O-2*a) (U++V) M Y ∧
      ∀ i, i < a → ∃ u ∈ V, lev O u.k=a+i ∧ u.f=id ∧ ∃ W, u.src=U++W := by
  obtain ⟨V,M,p,w,c⟩ := descent (k:=O-2*a) (by omega) f r (by omega)
  let u := Row.mk (O-1-a) U id
  have z : put (O-1-a) U ++ V = U ++ u :: V := by rw [put,List.append_assoc]; rfl
  rw [z] at w
  refine ⟨u::V,M,p,w,?_⟩
  intro i hi
  cases i with
  | zero =>
    exact ⟨u,.head _,show O-1-(O-1-a) = a+0 by omega,rfl,[],(List.append_nil _).symm⟩
  | succ i =>
    obtain ⟨v,d,y,q,W,x⟩ := c (O-1-(a+(i+1))) (by omega) (by omega)
    exact ⟨v,.tail _ d,by unfold lev; omega,q,u::W,x.trans (by rw [put,List.append_assoc]; rfl)⟩

/-- Any identity occurrence in the jobs must invoke. The preceding jobs
    and the tail can both be discarded for a lower bound. -/
theorem identityChild (ho : 2 ≤ O) (f : 2 ≤ N) (g : 2 ≤ M)
    (s : SweepG O H U N A M Y) (e : t ∈ A) (b : t.f = id) :
    ∃ x z, M ≤ x ∧ Laws O N t ∧ RunG O t.k (ret O N U t) x z ∧ z ≤ Y := by
  induction A generalizing M with
  | nil => cases e
  | cons u A ih =>
    rcases List.mem_cons.mp e with rfl|e
    · cases s with
      | reject h _ => exact (disjoint (t:=t) ho (by rw [b]; rfl) h).elim
      | invoke _ l _ c a =>
        exact ⟨_,_,Nat.le_refl _,l,c,advance ho a f (Nat.le_trans g (progress ho c g))⟩
    · cases s with
      | reject _ a =>
        have p := pow_ge g (show 1 ≤ N by omega)
        obtain ⟨x,z,q,r⟩ := ih (Nat.le_trans g p) a e
        exact ⟨x,z,Nat.le_trans p q,r⟩
      | invoke _ _ _ c a =>
        have p := progress ho c g
        obtain ⟨x,z,q,r⟩ := ih (Nat.le_trans g p) a e
        exact ⟨x,z,Nat.le_trans p q,r⟩

#print axioms descent
#print axioms extendBand
#print axioms identityChild
end BBZ.DOne.Rev
