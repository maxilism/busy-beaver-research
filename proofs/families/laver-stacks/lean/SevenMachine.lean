-- maxilism | CC BY 4.0 for original contributions
import SevenStep

namespace Seven
open TM

private theorem runR {q x y : Nat}
    (s : ∀ l r : W, Later M (R q l (x :: r)) (R q (l ++ [y]) r)) (n : Nat) (l r : W) :
    Star M (R q l (rep n x ++ r)) (R q (l ++ rep n y) r) := by
  induction n generalizing l with
  | zero => simp only [rep,List.replicate_zero,List.nil_append,List.append_nil]; exact Star.refl _ _
  | succ n ih =>
    have h := Later.star (s l (rep n x ++ r)) (ih (l ++ [y]))
    simpa only [rep,List.replicate_succ,List.append_assoc,List.cons_append,List.nil_append]
      using Many.weaken h (j := 0) (by decide)

private theorem runL {q x y : Nat}
    (s : ∀ l r : W, Later M (L q (l ++ [x]) r) (L q l (y :: r))) (n : Nat) (l r : W) :
    Star M (L q (l ++ rep n x) r) (L q l (rep n y ++ r)) := by
  induction n generalizing l with
  | zero => simp only [rep,List.replicate_zero,List.nil_append,List.append_nil]; exact Star.refl _ _
  | succ n ih =>
    have h := Star.later (ih (l ++ [x])) (s l (rep n y ++ r))
    simpa only [rep,List.replicate_succ,List.append_assoc,List.cons_append,List.nil_append]
      using Many.weaken h (j := 0) (by decide)

theorem runA1 (n : Nat) (l r : W) : Star M (R A l (rep n 1 ++ r)) (R A (l ++ rep n 2) r) :=
  runR sRA1 n l r

theorem runB1 (n : Nat) (l r : W) : Star M (R B l (rep n 1 ++ r)) (R B (l ++ rep n 2) r) :=
  runR sRB1 n l r

theorem runC1 (n : Nat) (l r : W) : Star M (L C (l ++ rep n 1) r) (L C l (rep n 2 ++ r)) :=
  runL sLC1 n l r

theorem runC2 (n : Nat) (l r : W) : Star M (L C (l ++ rep n 2) r) (L C l (rep n 1 ++ r)) :=
  runL sLC2 n l r

theorem runD3 (n : Nat) (l r : W) : Star M (R D l (rep n 3 ++ r)) (R D (l ++ rep n 2) r) :=
  runR sRD3 n l r

theorem runE2 (n : Nat) (l r : W) : Star M (R E l (rep n 2 ++ r)) (R E (l ++ rep n 1) r) :=
  runR sRE2 n l r

theorem runE3 (n : Nat) (l r : W) : Star M (R E l (rep n 3 ++ r)) (R E (l ++ rep n 2) r) :=
  runR sRE3 n l r

theorem runF1 (n : Nat) (l r : W) : Star M (L F (l ++ rep n 1) r) (L F l (rep n 2 ++ r)) :=
  runL sLF1 n l r

theorem runF2 (n : Nat) (l r : W) : Star M (L F (l ++ rep n 2) r) (L F l (rep n 3 ++ r)) :=
  runL sLF2 n l r

theorem runG2 (n : Nat) (l r : W) : Star M (R G l (rep n 2 ++ r)) (R G (l ++ rep n 1) r) :=
  runR sRG2 n l r

theorem sLF0' (l r : W) : Later M (L F (l ++ [0]) r) (R D (l ++ [2]) r) :=
  lr' l r (by decide) rfl

theorem flip_flip (U : W) (h : Good U) : flipW (flipW U) = U := by
  induction U with
  | nil => rfl
  | cons x xs ih =>
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases h x (by simp) with rfl | rfl <;>
      exact congrArg (List.cons _) hh

theorem good_flip (U : W) (h : Good U) : Good (flipW U) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  rcases h y hy with rfl | rfl <;> decide

private theorem wordL {q : Nat} {f : Nat → Nat}
    (step : ∀ x, (x = 1 ∨ x = 2) → ∀ l r : W, Later M (L q (l ++ [x]) r) (L q l (f x :: r)))
    (U : W) (h : Good U) (l r : W) :
    Star M (L q (l ++ U) r) (L q l (U.map f ++ r)) := by
  induction U generalizing l with
  | nil => simp only [List.map_nil,List.append_nil,List.nil_append]; exact Star.refl _ _
  | cons x xs ih =>
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (l ++ [x])
    have hs := step x (h x (by simp)) l (xs.map f ++ r)
    simpa only [List.map_cons,List.append_assoc,List.cons_append,List.nil_append]
      using Many.weaken (Star.later hr hs) (j := 0) (by decide)

theorem runC (U : W) (h : Good U) (l r : W) :
    Star M (L C (l ++ U) r) (L C l (flipW U ++ r)) := by
  refine wordL (f := fun x => 3-x) ?_ U h l r
  rintro x (rfl | rfl)
  · exact sLC1
  · exact sLC2

theorem runF (U : W) (h : Good U) (l r : W) :
    Star M (L F (l ++ U) r) (L F l (incW U ++ r)) := by
  refine wordL (f := fun x => x+1) ?_ U h l r
  rintro x (rfl | rfl)
  · exact sLF1
  · exact sLF2

theorem runE (U : W) (h : Good U) (l r : W) :
    Star M (R E l (incW U ++ r)) (R E (l ++ U) r) := by
  induction U generalizing l with
  | nil => simp only [incW,List.map_nil,List.nil_append,List.append_nil]; exact Star.refl _ _
  | cons x xs ih =>
    have hs : Later M (R E l (incW (x :: xs) ++ r)) (R E (l ++ [x]) (incW xs ++ r)) := by
      rcases h x (by simp) with rfl | rfl
      · exact sRE2 _ _
      · exact sRE3 _ _
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (l ++ [x])
    simpa only [List.append_assoc,List.cons_append,List.nil_append]
      using Many.weaken (Later.star hs hr) (j := 0) (by decide)

end Seven

#print axioms Seven.runA1
#print axioms Seven.runB1
#print axioms Seven.runC1
#print axioms Seven.runC2
#print axioms Seven.runD3
#print axioms Seven.runE2
#print axioms Seven.runE3
#print axioms Seven.runF1
#print axioms Seven.runF2
#print axioms Seven.runG2
#print axioms Seven.sLF0'
#print axioms Seven.flip_flip
#print axioms Seven.good_flip
#print axioms Seven.runC
#print axioms Seven.runF
#print axioms Seven.runE
