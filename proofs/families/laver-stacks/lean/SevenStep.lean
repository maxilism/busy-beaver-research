-- maxilism | CC BY 4.0 for original contributions
import SevenHead

namespace Seven
open TM

/-- Use the natural, left-to-right order on both sides of the cut. -/
abbrev R := rcut
abbrev L := lcut

theorem size : Size M 7 4 := by decide

theorem halt_entry : ∀ q : Fin 7, ∀ x : Fin 4,
    (M q x).2.2 = Z ↔ q.val = B ∧ x.val = 0 := by decide

theorem sRA0 (l : W) : Later M (R A l []) (L C l [1]) :=
  rl0' l (by decide) rfl

theorem sRA1 (l r : W) : Later M (R A l (1 :: r)) (R A (l ++ [2]) r) :=
  rr' l r (by decide) rfl

theorem sRA2 (l r : W) : Later M (R A l (2 :: r)) (L G l (1 :: r)) :=
  rl' l r (by decide) rfl

theorem sRB0 (l : W) : Later M (R B l []) (R Z (l ++ [1]) []) :=
  rr0' l (by decide) rfl

theorem sRB1 (l r : W) : Later M (R B l (1 :: r)) (R B (l ++ [2]) r) :=
  rr' l r (by decide) rfl

theorem sRB2 (l r : W) : Later M (R B l (2 :: r)) (L F l (3 :: r)) :=
  rl' l r (by decide) rfl

theorem sRB3 (l r : W) : Later M (R B l (3 :: r)) (R F (l ++ [1]) r) :=
  rr' l r (by decide) rfl

theorem sLC0 (r : W) : Later M (L C [] r) (R A [3] r) :=
  lr0' r (by decide) rfl

theorem sLC1 (l r : W) : Later M (L C (l ++ [1]) r) (L C l (2 :: r)) :=
  ll' l r (by decide) rfl

theorem sLC2 (l r : W) : Later M (L C (l ++ [2]) r) (L C l (1 :: r)) :=
  ll' l r (by decide) rfl

theorem sLC3 (l r : W) : Later M (L C (l ++ [3]) r) (R E (l ++ [0]) r) :=
  lr' l r (by decide) rfl

theorem sRD0 (l : W) : Later M (R D l []) (R G (l ++ [1]) []) :=
  rr0' l (by decide) rfl

theorem sRD1 (l r : W) : Later M (R D l (1 :: r)) (R A (l ++ [3]) r) :=
  rr' l r (by decide) rfl

theorem sRD2 (l r : W) : Later M (R D l (2 :: r)) (L E l (2 :: r)) :=
  rl' l r (by decide) rfl

theorem sRD3 (l r : W) : Later M (R D l (3 :: r)) (R D (l ++ [2]) r) :=
  rr' l r (by decide) rfl

theorem sRE0 (l : W) : Later M (R E l []) (L C l []) :=
  rl0' (M := M) (q := E) (y := 0) (t := C) l (by decide) rfl

theorem sRE1 (l r : W) : Later M (R E l (1 :: r)) (L F l (3 :: r)) :=
  rl' l r (by decide) rfl

theorem sRE2 (l r : W) : Later M (R E l (2 :: r)) (R E (l ++ [1]) r) :=
  rr' l r (by decide) rfl

theorem sRE3 (l r : W) : Later M (R E l (3 :: r)) (R E (l ++ [2]) r) :=
  rr' l r (by decide) rfl

theorem sLE2 (l r : W) : Later M (L E (l ++ [2]) r) (R E (l ++ [1]) r) :=
  lr' l r (by decide) rfl

theorem sRF0 (l : W) : Later M (R F l []) (R D (l ++ [2]) []) :=
  rr0' l (by decide) rfl

theorem sLF0 (r : W) : Later M (L F [] r) (R D [2] r) :=
  lr0' r (by decide) rfl

theorem sLF1 (l r : W) : Later M (L F (l ++ [1]) r) (L F l (2 :: r)) :=
  ll' l r (by decide) rfl

theorem sLF2 (l r : W) : Later M (L F (l ++ [2]) r) (L F l (3 :: r)) :=
  ll' l r (by decide) rfl

theorem sLF3 (l r : W) : Later M (L F (l ++ [3]) r) (R D (l ++ [2]) r) :=
  lr' l r (by decide) rfl

theorem sRG0 (l : W) : Later M (R G l []) (L C l [3]) :=
  rl0' l (by decide) rfl

theorem sRG1 (l r : W) : Later M (R G l (1 :: r)) (R B (l ++ [1]) r) :=
  rr' l r (by decide) rfl

theorem sRG2 (l r : W) : Later M (R G l (2 :: r)) (R G (l ++ [1]) r) :=
  rr' l r (by decide) rfl

theorem sLG2 (l r : W) : Later M (L G (l ++ [2]) r) (R G (l ++ [1]) r) :=
  lr' l r (by decide) rfl

theorem sLG3 (l r : W) : Later M (L G (l ++ [3]) r) (R D (l ++ [0]) r) :=
  lr' l r (by decide) rfl

/-- Even allowing different rectangular bounds for this same transition table,
    both dimensions are necessary. -/
theorem size_lower {n k : Nat} (h : Size M n k) : 7 ≤ n ∧ 4 ≤ k := by
  obtain ⟨hn,_,hk,h⟩ := h
  have hC := (h ⟨0,hn⟩ ⟨0,hk⟩).2
  change 2 < n ∨ 2 = 26 at hC
  have h3 := (h ⟨2,by omega⟩ ⟨0,hk⟩).1
  change 3 < k at h3
  have hG := (h ⟨0,hn⟩ ⟨2,by omega⟩).2
  change 6 < n ∨ 6 = 26 at hG
  omega

end Seven

#print axioms Seven.size
#print axioms Seven.halt_entry
#print axioms Seven.sRA0
#print axioms Seven.sRA1
#print axioms Seven.sRA2
#print axioms Seven.sRB0
#print axioms Seven.sRB1
#print axioms Seven.sRB2
#print axioms Seven.sRB3
#print axioms Seven.sLC0
#print axioms Seven.sLC1
#print axioms Seven.sLC2
#print axioms Seven.sLC3
#print axioms Seven.sRD0
#print axioms Seven.sRD1
#print axioms Seven.sRD2
#print axioms Seven.sRD3
#print axioms Seven.sRE0
#print axioms Seven.sRE1
#print axioms Seven.sRE2
#print axioms Seven.sRE3
#print axioms Seven.sLE2
#print axioms Seven.sRF0
#print axioms Seven.sLF0
#print axioms Seven.sLF1
#print axioms Seven.sLF2
#print axioms Seven.sLF3
#print axioms Seven.sRG0
#print axioms Seven.sRG1
#print axioms Seven.sRG2
#print axioms Seven.sLG2
#print axioms Seven.sLG3
#print axioms Seven.size_lower
