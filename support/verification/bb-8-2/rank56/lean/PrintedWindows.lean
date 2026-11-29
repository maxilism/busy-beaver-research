-- Adapted from the rank-56 release. Copyright 2026 maxilism.
-- SPDX-License-Identifier: CC-BY-4.0
import PrintedSteps
namespace BB.PrintedEngine
open Eight
open BB.Engine (edge rotateAppend)
-- Each finite trace executes Record.machine in the reference state labels.
set_option linter.unusedSimpArgs false

/-- Binary words in generated traces elaborate to ordinary Boolean list literals. -/
local macro:max "bits!" s:str : term => do
  let bits ← s.getString.toList.mapM fun c =>
    match c with
    | '0' => `(false)
    | '1' => `(true)
    | _ => Lean.Macro.throwError "expected a binary word"
  `([$((bits.toArray)),*])

local macro "align_frames" : tactic =>
  `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, rotateAppend] at *)

local macro "finish_clock" h:ident : tactic =>
  `(tactic| (
    unfold Exactly
    simp only [F, O, I, U, V, K, Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd, Nat.add_one_sub_one, Nat.reduceSub, pow_zero, pow_succ, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, rotateAppend] at $h:ident ⊢
    apply Steps.changeCount $h:ident
    simp only [Nat.succ_mul, Nat.zero_mul, Nat.zero_add,
      Nat.succ_add, Nat.add_succ, Nat.add_zero] <;> ac_rfl))

private theorem film0 :
    Steps 22 (edge .F true bits!"011" bits!"01")
             (edge .F true bits!"11011" []) := rfl

theorem stepsShift : Exactly (22) (F K U) (F (V++K) []) := by
  have h := film0
  finish_clock h

private theorem film1 :
    Steps 5 (edge .F true bits!"1011" bits!"0")
             (edge .A true bits!"10111" []) := rfl

private theorem film2 :
    Steps 2 (edge .A true [] bits!"01")
             (edge .A true bits!"11" []) := rfl

private theorem film3 :
    Steps 3 (edge .A true [] bits!"00")
             (edge .D false [] bits!"01") := rfl

private theorem film4 :
    Steps 4 (edge .D false bits!"11" [])
             (edge .D false [] bits!"01") := rfl

private theorem film5 :
    Steps 7 (edge .D false bits!"10111" [])
             (edge .D false [] bits!"00001") := rfl

private theorem film6 :
    Steps 13 (edge .D false bits!"011" [])
             (edge .C true bits!"110" []) := rfl

private theorem film7 :
    Steps 2 (edge .C true [] bits!"01")
             (edge .C true bits!"10" []) := rfl

private theorem film8 :
    Steps 2 (edge .C true [] bits!"00001")
             (edge .F true bits!"11" bits!"001") := rfl

private theorem reflectLeaf0 (n0 n1 : Nat) :
    Steps (5 + 2 * n1 + 3 + 4 * n1 + 7 + 4 * n0 + 13 + 2 * n0 + 2)
         (edge .F true (bits!"011" ++ pow bits!"11" n0 ++ bits!"1011") (bits!"0" ++ pow bits!"01" n1 ++ bits!"00"))
         (edge .F true (bits!"110" ++ pow bits!"10" n0 ++ bits!"11") (bits!"001" ++ pow bits!"01" n1 ++ bits!"01")) := by
  have h0 := Steps.frame (bits!"011" ++ pow bits!"11" n0) (pow bits!"01" n1 ++ bits!"00") film1
  have h1 := Steps.frame (bits!"011" ++ pow bits!"11" n0 ++ bits!"10111") bits!"00" (Steps.sweepR .A bits!"01" bits!"11" film2 n1)
  have h2 := Steps.frame (bits!"011" ++ pow bits!"11" n0 ++ bits!"10111" ++ pow bits!"11" n1) [] film3
  have h3 := Steps.frame (bits!"011" ++ pow bits!"11" n0 ++ bits!"10111") bits!"01" (Steps.sweepL .D bits!"11" bits!"01" film4 n1)
  have h4 := Steps.frame (bits!"011" ++ pow bits!"11" n0) (pow bits!"01" n1 ++ bits!"01") film5
  have h5 := Steps.frame bits!"011" (bits!"00001" ++ pow bits!"01" n1 ++ bits!"01") (Steps.sweepL .D bits!"11" bits!"01" film4 n0)
  have h6 := Steps.frame [] (pow bits!"01" n0 ++ bits!"00001" ++ pow bits!"01" n1 ++ bits!"01") film6
  have h7 := Steps.frame bits!"110" (bits!"00001" ++ pow bits!"01" n1 ++ bits!"01") (Steps.sweepR .C bits!"01" bits!"10" film7 n0)
  have h8 := Steps.frame (bits!"110" ++ pow bits!"10" n0) (pow bits!"01" n1 ++ bits!"01") film8
  align_frames
  exact (Steps.join (Steps.join (Steps.join (Steps.join (Steps.join (Steps.join (Steps.join (Steps.join h0 h1) h2) h3) h4) h5) h6) h7) h8)

theorem stepsReflect : ∀ b j : Nat, 1 ≤ b →
  Exactly (24 + 6 * b + 6 * j) (F (U++pow V b++K) (O++pow U j++O++O))
      (F (V++pow U b++I) (O++pow U (j+2))) := by
  intro x0 x1 g0
  cases x0 with
  | zero =>
    cases g0
  | succ x0 =>
    have h := reflectLeaf0 x0 x1
    finish_clock h

private theorem film9 :
    Steps 5 (edge .F true bits!"01011" bits!"0")
             (edge .A true bits!"010111" []) := rfl

private theorem film10 :
    Steps 13 (edge .D false bits!"010111" [])
             (edge .F true bits!"1011" bits!"01") := rfl

private theorem turnLeaf0 (n0 : Nat) :
    Steps (5 + 2 * n0 + 3 + 4 * n0 + 13)
         (edge .F true bits!"01011" (bits!"0" ++ pow bits!"01" n0 ++ bits!"00"))
         (edge .F true bits!"1011" (bits!"01" ++ pow bits!"01" n0 ++ bits!"01")) := by
  have h0 := Steps.frame [] (pow bits!"01" n0 ++ bits!"00") film9
  have h1 := Steps.frame bits!"010111" bits!"00" (Steps.sweepR .A bits!"01" bits!"11" film2 n0)
  have h2 := Steps.frame (bits!"010111" ++ pow bits!"11" n0) [] film3
  have h3 := Steps.frame bits!"010111" bits!"01" (Steps.sweepL .D bits!"11" bits!"01" film4 n0)
  have h4 := Steps.frame [] (pow bits!"01" n0 ++ bits!"01") film10
  align_frames
  exact (Steps.join (Steps.join (Steps.join (Steps.join h0 h1) h2) h3) h4)

theorem stepsTurn : ∀ j : Nat, Exactly (21 + 6 * j) (F (pow U 2++I) (O++pow U j++O++O)) (F (I++K) (pow U (j+2))) := by
  intro x0
  have h := turnLeaf0 x0
  finish_clock h

private theorem film11 :
    Steps 15 (edge .F true bits!"1011" bits!"000")
             (edge .D false [] bits!"0000101") := rfl

private theorem film12 :
    Steps 9 (edge .D false bits!"0101" [])
             (edge .F true bits!"1011" []) := rfl

private theorem skipLeaf0 (n0 : Nat) :
    Steps (15 + 4 * n0 + 9)
         (edge .F true (bits!"0101" ++ pow bits!"11" n0 ++ bits!"1011") bits!"000")
         (edge .F true bits!"1011" (pow bits!"01" n0 ++ bits!"0000101")) := by
  have h0 := Steps.frame (bits!"0101" ++ pow bits!"11" n0) [] film11
  have h1 := Steps.frame bits!"0101" bits!"0000101" (Steps.sweepL .D bits!"11" bits!"01" film4 n0)
  have h2 := Steps.frame [] (pow bits!"01" n0 ++ bits!"0000101") film12
  align_frames
  exact (Steps.join (Steps.join h0 h1) h2)

theorem stepsSkip : ∀ m : Nat, Exactly (24 + 4 * m) (F (pow U 2++I++pow V m++K) (pow O 3)) (F (I++K) (pow U m++pow O 3++pow U 2)) := by
  intro x0
  have h := skipLeaf0 x0
  finish_clock h

private theorem film13 :
    Steps 18 (edge .D false bits!"011101" [])
             (edge .F true bits!"11011" bits!"0") := rfl

private theorem spillLeaf0 (n0 : Nat) :
    Steps (15 + 4 * n0 + 18)
         (edge .F true (bits!"011101" ++ pow bits!"11" n0 ++ bits!"1011") bits!"000")
         (edge .F true bits!"11011" (bits!"0" ++ pow bits!"01" n0 ++ bits!"0000101")) := by
  have h0 := Steps.frame (bits!"011101" ++ pow bits!"11" n0) [] film11
  have h1 := Steps.frame bits!"011101" bits!"0000101" (Steps.sweepL .D bits!"11" bits!"01" film4 n0)
  have h2 := Steps.frame [] (pow bits!"01" n0 ++ bits!"0000101") film13
  align_frames
  exact (Steps.join (Steps.join h0 h1) h2)

theorem stepsSpill : ∀ m : Nat, Exactly (33 + 4 * m) (F (U++V++U++I++pow V m++K) (pow O 3)) (F (V++K) (O++pow U m++pow O 3++pow U 2)) := by
  intro x0
  have h := spillLeaf0 x0
  finish_clock h

private theorem film14 :
    Steps 22 (edge .F true bits!"11011" bits!"01")
             (edge .F true bits!"1111011" []) := rfl

private theorem film15 :
    Steps 6 (edge .F true bits!"11011" bits!"00")
             (edge .B true bits!"1101111" []) := rfl

private theorem film16 :
    Steps 2 (edge .B true [] bits!"10")
             (edge .B true bits!"11" []) := rfl

private theorem film17 :
    Steps 3 (edge .B true [] bits!"11")
             (edge .D false [] bits!"00") := rfl

private theorem film18 :
    Steps 19 (edge .D false bits!"1101111" [])
             (edge .C true bits!"1111010" []) := rfl

private theorem film19 :
    Steps 2 (edge .C true [] bits!"00")
             (edge .F true bits!"11" []) := rfl

private theorem closeLeaf1 (n0 : Nat) :
    Steps (6 + 2 * n0 + 3 + 4 * n0 + 19 + 2 * n0 + 2)
         (edge .F true bits!"11011" (bits!"00" ++ pow bits!"10" n0 ++ bits!"11"))
         (edge .F true (bits!"1111010" ++ pow bits!"10" n0 ++ bits!"11") []) := by
  have h0 := Steps.frame [] (pow bits!"10" n0 ++ bits!"11") film15
  have h1 := Steps.frame bits!"1101111" bits!"11" (Steps.sweepR .B bits!"10" bits!"11" film16 n0)
  have h2 := Steps.frame (bits!"1101111" ++ pow bits!"11" n0) [] film17
  have h3 := Steps.frame bits!"1101111" bits!"00" (Steps.sweepL .D bits!"11" bits!"01" film4 n0)
  have h4 := Steps.frame [] (pow bits!"01" n0 ++ bits!"00") film18
  have h5 := Steps.frame bits!"1111010" bits!"00" (Steps.sweepR .C bits!"01" bits!"10" film7 n0)
  have h6 := Steps.frame (bits!"1111010" ++ pow bits!"10" n0) [] film19
  align_frames
  exact (Steps.join (Steps.join (Steps.join (Steps.join (Steps.join (Steps.join h0 h1) h2) h3) h4) h5) h6)

theorem stepsClose : ∀ j : Nat, Exactly (22 + 8 * j) (F (V++K) (O++pow U j++I)) (F (pow V 2++pow U j++K) []) := by
  intro x0
  cases x0 with
  | zero =>
    have h := film14
    finish_clock h
  | succ x0 =>
    have h := closeLeaf1 x0
    finish_clock h

set_option maxRecDepth 2048 in
private theorem film20 :
    Steps 133 (edge .D false bits!"000000011110111" [])
             (edge .F true bits!"110101010101011" []) := rfl

private theorem resetLeaf0 (n0 : Nat) :
    Steps (15 + 4 * n0 + 133)
         (edge .F true (bits!"000000011110111" ++ pow bits!"11" n0 ++ bits!"1011") bits!"000")
         (edge .F true bits!"110101010101011" (pow bits!"01" n0 ++ bits!"0000101")) := by
  have h0 := Steps.frame (bits!"000000011110111" ++ pow bits!"11" n0) [] film11
  have h1 := Steps.frame bits!"000000011110111" bits!"0000101" (Steps.sweepL .D bits!"11" bits!"01" film4 n0)
  have h2 := Steps.frame [] (pow bits!"01" n0 ++ bits!"0000101") film20
  align_frames
  exact (Steps.join (Steps.join h0 h1) h2)

theorem stepsReset : ∀ m : Nat, 1 ≤ m → Exactly (144 + 4 * m) (F (pow O 7++pow V 2++U++I++pow V m++K) (pow O 3))
  (F (V++pow U 5++K) (pow U (m-1)++pow O 3++pow U 2)) := by
  intro x0 g0
  cases x0 with
  | zero =>
    cases g0
  | succ x0 =>
    have h := resetLeaf0 x0
    finish_clock h

#print axioms stepsReflect
end BB.PrintedEngine
