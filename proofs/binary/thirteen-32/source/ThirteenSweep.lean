-- maxilism | CC BY 4.0
import ThirteenPhysical

namespace Thirteen
open SafeL SafeL.HotB Deep.Seed
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem pairs (n : Nat) (l r : Band) :
    ∃ k, Reach physical (2*n) (R 17 l (enc (List.replicate n .o) ++ r))
      (R 17 k r) ∧ Score.nz k = Score.nz l := by
  induction n generalizing l with
  | zero => exact ⟨l,fun x => ⟨x,.refl _⟩,rfl⟩
  | succ n ih =>
    have h : Reach physical 2
      (R 17 l (O ++ (enc (List.replicate n .o) ++ r)))
      (R 17 (0::0::l) (enc (List.replicate n .o) ++ r)) := verified (by rfl)
    obtain ⟨k,run,score⟩ := ih (0::0::l)
    refine ⟨k,?_,?_⟩
    · rw [List.replicate_succ, enc, List.append_assoc, show 2*(n+1) = 2+2*n by omega]
      exact h.join run
    · simpa [Score.nz] using score

private theorem fieldStep (n : Nat) (l r : Band) :
    ∃ k, Reach physical (2*(n+1)+3) (R 17 l (enc (field (n+1)) ++ r)) (R 17 k r) ∧
      Score.nz k = Score.nz l + 2 := by
  have h : Reach physical 5
      (R 17 l (S ++ (O ++ (enc (List.replicate n .o) ++ r))))
      (R 17 (0::1::0::1::0::l) (enc (List.replicate n .o) ++ r)) := verified (by rfl)
  obtain ⟨k,run,score⟩ := pairs n (0::1::0::1::0::l) r
  refine ⟨k,?_,?_⟩
  · rw [field, List.replicate_succ, enc, enc, List.append_assoc, List.append_assoc,
        show 2*(n+1)+3 = 5+2*n by omega]
    exact h.join run
  · rw [score]
    simp only [Score.nz, Nat.one_ne_zero, if_true, if_false]
    omega

private theorem fieldsStep (u : List Nat) (pos : ∀ v ∈ u, 0 < v) (l r : Band) :
    ∃ k, Reach physical (2*Score.sum u + 3*u.length)
      (R 17 l (enc (fields u) ++ r)) (R 17 k r) ∧
      Score.nz k = Score.nz l + 2*u.length := by
  induction u generalizing l with
  | nil => exact ⟨l,fun x => ⟨x,.refl _⟩,rfl⟩
  | cons x u ih =>
    have px := pos x (by simp)
    cases x with
    | zero => contradiction
    | succ n =>
      obtain ⟨j,h,q⟩ := fieldStep n l (enc (fields u) ++ r)
      obtain ⟨k,g,v⟩ := ih (by intro y h; exact pos y (List.mem_cons_of_mem _ h)) j
      refine ⟨k,?_,?_⟩
      · rw [fields, enc_append, List.append_assoc, Score.sum, List.length_cons,
            show 2*(n+1+Score.sum u)+3*(u.length+1) =
              (2*(n+1)+3)+(2*Score.sum u + 3*u.length) by omega]
        exact h.join g
      · rw [List.length_cons]
        omega

def sweepTime (u : List Nat) := 2*Score.sum u + 3*u.length + 7

/-- The sixth move across the trailer executes `D1` and halts. -/
theorem sweep (u : List Nat) (pos : ∀ x ∈ u, 0 < x) (d : Band) :
    ∃ l r, Reach physical (sweepTime u)
      (L 0 (0::d) (enc (fields (u ++ [0])) ++ B ++ enc (List.replicate (u.length+1) .m)))
      (R 32 l r) ∧ Score.nz l + Score.nz r = Score.nz d + 3*u.length + 4 := by
  let z := enc (List.replicate u.length .m)
  let rest : Band := 0::1::0::0::0::1::0::z
  have go : Reach physical 1 (L 0 (0::d) (enc (fields u) ++ rest))
    (R 17 (1::d) (enc (fields u) ++ rest)) := verified (by rfl)
  obtain ⟨k,trip,pop⟩ := fieldsStep u pos (1::d) rest
  have stop : Reach physical 6 (R 17 k rest)
      (R 32 (1::0::1::0::1::0::k) (0::z)) := verified (by rfl)
  refine ⟨1::0::1::0::1::0::k,0::z,?_,?_⟩
  · rw [show sweepTime u = 1+(2*Score.sum u + 3*u.length)+6 by
      rw [sweepTime]; omega]
    rw [fields_append,enc_append,List.replicate_succ,enc,List.append_assoc,List.append_assoc]
    exact (go.join trip).join stop
  · have h : Score.nz z = u.length := Score.ms _
    simp only [Score.nz, Nat.one_ne_zero,if_true,if_false] at pop ⊢
    omega

#print axioms sweep
end Thirteen
