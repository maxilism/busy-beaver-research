import MacroReturnKernel

open MacroReturn

/-!
# HydraMacro — Formal Verification of the 8-State 4-Symbol Dyck-Hydra Macro-Machine

Symbols: `0 = '.' (00)`, `1 = '0' (01)`, `2 = '#' (10)`, `3 = '1' (11)`.
States : `0 = G@0`, `1 = P@0`, `2 = R@1`, `3 = S@1`, `4 = B@1`, `5 = E@1`, `6 = F@0`, `7 = M@0`.

The 4 unused / exit slots `(G, .)`, `(G, #)` (= `L0` exit), `(M, 0)`, `(M, 1)` are set to `none`
in `hydraMacro`. Consequently, every `Path hydraMacro k c1 c2` proved in this file uses ONLY the
28 active block-to-block macro-transitions and therefore lifts automatically (via `macro_path_sim`)
to ANY binary Turing machine whose 2-bit blocks simulate those 28 transitions — in particular both
canonical `1RB`-TNF champions `M22_NAT_TNF` (`BB(22)`) and `M23_F3_TNF` (`BB(23)`).

Attribution: The 8-state 4-symbol Dyck-tree / forest Hydra macro-core architecture originates
from hzyhhzy's BB(20)/BB(21) forest machines (github.com/hzyhhzy/busy-beaver-results).
This Lean 4 formalization and all proofs in this file are © 2026 maxilism (CC BY 4.0).
-/

namespace HydraMacro

set_option maxRecDepth 64000

abbrev qG : Nat := 0
abbrev qP : Nat := 1
abbrev qR : Nat := 2
abbrev qS : Nat := 3
abbrev qB : Nat := 4
abbrev qE : Nat := 5
abbrev qF : Nat := 6
abbrev qM : Nat := 7

abbrev sDot  : Nat := 0  -- '.' = 00
abbrev sZero : Nat := 1  -- '0' = 01
abbrev sHash : Nat := 2  -- '#' = 10
abbrev sOne  : Nat := 3  -- '1' = 11

/-- Exact 8-state 4-symbol Hydra macro-machine with the 4 unused/exit slots set to `none`. -/
def hydraMacro : TM := [
  [none, some ⟨0, true, some 6⟩, none, some ⟨2, true, some 1⟩],
  [some ⟨2, false, some 3⟩, some ⟨3, true, some 1⟩, some ⟨3, false, some 2⟩, some ⟨1, true, some 1⟩],
  [some ⟨0, true, some 0⟩, some ⟨3, false, some 2⟩, some ⟨2, true, some 0⟩, some ⟨1, false, some 2⟩],
  [some ⟨2, false, some 4⟩, some ⟨0, false, some 5⟩, some ⟨0, false, some 4⟩, some ⟨2, false, some 3⟩],
  [some ⟨3, true, some 0⟩, some ⟨3, false, some 4⟩, some ⟨3, false, some 5⟩, some ⟨1, false, some 4⟩],
  [some ⟨0, true, some 1⟩, some ⟨2, true, some 6⟩, some ⟨2, true, some 6⟩, some ⟨2, false, some 5⟩],
  [some ⟨3, true, some 7⟩, some ⟨3, true, some 6⟩, some ⟨1, false, some 4⟩, some ⟨1, true, some 6⟩],
  [some ⟨0, false, some 4⟩, none, some ⟨3, false, some 2⟩, none]
]

/-! ## Part 1: Generic 2-Bit Block Bisimulation Lifting Theorem -/

def encSym : Nat → W
  | 0 => [0, 0]
  | 1 => [0, 1]
  | 2 => [1, 0]
  | _ => [1, 1]

def encTape (w : W) : W := w.flatMap encSym

theorem encSym_length (s : Nat) : (encSym s).length = 2 := by
  cases s with
  | zero => rfl
  | succ s =>
    cases s with
    | zero => rfl
    | succ s =>
      cases s with
      | zero => rfl
      | succ _ => rfl

theorem encTape_append (u v : W) : encTape (u ++ v) = encTape u ++ encTape v :=
  List.flatMap_append

theorem encTape_length (w : W) : (encTape w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [encTape, List.flatMap_cons, List.length_append, encSym_length, List.length_cons] at ih ⊢
    omega

/-- A binary TM `bm` simulates all 28 active block-to-block transitions of `hydraMacro` via entry ports `port`. -/
def Simulates28 (bm : TM) (port : Nat → Nat × Nat) : Prop :=
  ∀ q s w' right q',
    (hydraMacro[q]?.bind (fun row => row[s]?)).join = some ⟨w', right, some q'⟩ →
    ∃ k, Path bm k
      ⟨(port q).1, ((port q).2 : Int), encSym s⟩
      ⟨(port q').1, (if right then (2 : Int) else (-2 : Int)) + ((port q').2 : Int), encSym w'⟩

private theorem list_split_at {α : Type} (w : List α) (i : Nat) (hi : i < w.length) :
    w = w.take i ++ [w[i]] ++ w.drop (i + 1) := by
  induction w generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (ih i (Nat.lt_of_succ_lt_succ hi))

private theorem list_set_split {α : Type} (w : List α) (i : Nat) (x : α) (hi : i < w.length) :
    w.set i x = w.take i ++ [x] ++ w.drop (i + 1) := by
  induction w generalizing i with
  | nil => cases hi
  | cons a xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (a :: ·) (ih i (Nat.lt_of_succ_lt_succ hi))

def encCfg (port : Nat → Nat × Nat) (c : C) : C :=
  ⟨(port c.q).1, 2 * c.h + ((port c.q).2 : Int), encTape c.w⟩

theorem macro_step_sim {bm : TM} {port : Nat → Nat × Nat} (hsim : Simulates28 bm port)
    {c c' : C} (hs : step hydraMacro c = some c') :
    ∃ k, Path bm k (encCfg port c) (encCfg port c') := by
  by_cases hneg : c.h < 0
  · simp [step, hneg] at hs
  cases he : c.w[c.h.toNat]? with
  | none => simp [step, hneg, he] at hs
  | some s =>
    have hlt : c.h.toNat < c.w.length := (List.getElem?_eq_some_iff.mp he).choose
    have hget : c.w[c.h.toNat] = s := (List.getElem?_eq_some_iff.mp he).choose_spec
    simp only [step, hneg, ↓reduceIte, he] at hs
    cases hr : hydraMacro[c.q]? with
    | none => simp [hr] at hs
    | some row =>
      cases ha : row[s]? with
      | none => simp [hr, ha] at hs
      | some oact =>
        cases oact with
        | none => simp [hr, ha] at hs
        | some act =>
          cases hnx : act.next with
          | none => simp [hr, ha, hnx] at hs
          | some q' =>
            simp [hr, ha, hnx] at hs
            subst c'
            cases act with
            | mk aw ar an =>
              simp only at hnx
              subst an
              have hact : (hydraMacro[c.q]?.bind (fun r => r[s]?)).join =
                  some ⟨aw, ar, some q'⟩ := by
                simp [hr, ha]
              obtain ⟨k, hpath⟩ := hsim c.q s aw ar q' hact
              refine ⟨k, ?_⟩
              have hfr := framed hpath (encTape (c.w.take c.h.toNat)) (encTape (c.w.drop (c.h.toNat + 1)))
              have hsplit0 : c.w = c.w.take c.h.toNat ++ [s] ++ c.w.drop (c.h.toNat + 1) := by
                rw [← hget]; exact list_split_at c.w c.h.toNat hlt
              have hsplit : encTape c.w =
                  encTape (c.w.take c.h.toNat) ++ (encSym s ++ encTape (c.w.drop (c.h.toNat + 1))) := by
                have h := congrArg encTape hsplit0
                simpa [encTape, List.append_assoc] using h
              have hset : encTape (c.w.set c.h.toNat aw) =
                  encTape (c.w.take c.h.toNat) ++ (encSym aw ++ encTape (c.w.drop (c.h.toNat + 1))) := by
                rw [list_set_split c.w c.h.toNat aw hlt]
                simp [encTape, List.append_assoc]
              have hlen : (encTape (c.w.take c.h.toNat)).length = 2 * c.h.toNat := by
                rw [encTape_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
              have hpos1 : ((encTape (c.w.take c.h.toNat)).length : Int) + ((port c.q).2 : Int) =
                  2 * c.h + ((port c.q).2 : Int) := by
                rw [hlen]; omega
              have hpos2 : ((encTape (c.w.take c.h.toNat)).length : Int) +
                  ((if ar then (2 : Int) else -2) + ((port q').2 : Int)) =
                  2 * (c.h + if ar then 1 else -1) + ((port q').2 : Int) := by
                rw [hlen]; cases ar <;> simp <;> omega
              simpa [encCfg, frame, hsplit, hset, hpos1, hpos2] using hfr

theorem macro_path_sim {bm : TM} {port : Nat → Nat × Nat} (hsim : Simulates28 bm port)
    {n : Nat} {c c' : C} (hp : Path hydraMacro n c c') :
    ∃ k, Path bm k (encCfg port c) (encCfg port c') := by
  induction n generalizing c with
  | zero =>
    simp [Path, run] at hp
    subst c'
    exact ⟨0, rfl⟩
  | succ n ih =>
    cases hs : step hydraMacro c with
    | none => simp [Path, run, hs] at hp
    | some v =>
      obtain ⟨k1, hk1⟩ := macro_step_sim hsim hs
      obtain ⟨k2, hk2⟩ := ih (by simpa [Path, run, hs] using hp)
      exact ⟨k1 + k2, join hk1 hk2⟩

/-! ## Part 2: Core Inductive Laws on `hydraMacro` -/

theorem copies_length (a : W) (n : Nat) : (copies a n).length = n * a.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    simp only [copies, List.length_append, ih, Nat.succ_mul]
    omega

theorem copies_add (a : W) (m n : Nat) : copies a (m + n) = copies a m ++ copies a n := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    simp only [Nat.succ_add, copies, ih, List.append_assoc]

private theorem copies_snoc (a : W) (n : Nat) : copies a (n + 1) = copies a n ++ a := by
  rw [copies_add]; simp [copies]

private theorem copies_cons (a : W) (n : Nat) : copies a (n + 1) = a ++ copies a n := rfl

private theorem copies_comm_elem (a : Nat) (n : Nat) : copies [a] n ++ [a] = a :: copies [a] n := by
  rw [← copies_snoc]; rfl

private theorem shift_hash_1hash (m : Nat) :
    ([2] : W) ++ copies [3, 2] m = copies [2, 3] m ++ [2] := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    simp only [copies]
    calc ([2] : W) ++ ([3, 2] ++ copies [3, 2] m)
        = [2, 3] ++ ([2] ++ copies [3, 2] m) := by simp
      _ = [2, 3] ++ (copies [2, 3] m ++ [2]) := by rw [ih]
      _ = ([2, 3] ++ copies [2, 3] m) ++ [2] := by simp

private theorem path_cast {m : TM} {k : Nat} {q1 q2 : Nat} {h1 h1' h2 h2' : Int} {w1 w1' w2 w2' : W}
    (hp : Path m k ⟨q1, h1, w1⟩ ⟨q2, h2, w2⟩)
    (hh1 : h1 = h1') (hw1 : w1 = w1') (hh2 : h2 = h2') (hw2 : w2 = w2') :
    Path m k ⟨q1, h1', w1'⟩ ⟨q2, h2', w2'⟩ := by
  subst hh1; subst hw1; subst hh2; subst hw2; exact hp

/-- Exact Single-Left-`#` Law (4 macro steps, framed for all right exteriors `post` / all `N >= 0`):
    `. . # [E:.] .` -> `. [E:.] 1 # #` (used in comparing against `BB(21)`'s single-restart pass). -/
theorem single_left_hash (pre post : W) :
    Path hydraMacro 4
      (frame pre post ⟨qE, 3, [0, 0, 2, 0, 0]⟩)
      (frame pre post ⟨qE, 1, [0, 0, 3, 2, 2]⟩) :=
  framed (by decide) pre post

/-- Exact Base-Boundary Macro Law (4 macro steps, framed for all `N >= 0`):
    `. [E:.] .` -> `1 [G:#] #` (then 1 binary step `G:# -> L@1` enters the reflection counter). -/
theorem base_boundary_macro (pre post : W) :
    Path hydraMacro 4
      (frame pre post ⟨qE, 1, [0, 0, 0]⟩)
      (frame pre post ⟨qG, 1, [3, 2, 2]⟩) :=
  framed (by decide) pre post

/-- Exact Finite-Tail Successor Step (`[E:.] (10)^a 10 .` -> `[E:.] (10)^a . ##` in `6*a + 6` steps,
    valid for ALL `a >= 0` and ALL right `#^n` exteriors `post`!). -/
theorem finite_tail_step (a : Nat) (pre post : W) :
    Path hydraMacro (6 + a * 6)
      (frame pre post (left qE 0 [0] [3, 1] [3, 1, 0] a))
      (frame pre post (left qE 0 [0] [3, 1] [0, 2, 2] a)) := by
  have p0 : Path hydraMacro 1
      (left qE 0 [0] [3, 1] [3, 1, 0] a)
      (left qP 1 [0] [3, 1] [3, 1, 0] a) :=
    fixedL [3, 1] [3, 1, 0] a (show Path hydraMacro 1 ⟨qE, 0, [0]⟩ ⟨qP, 1, [0]⟩ from by decide)
  have p1 : Path hydraMacro (a * 2)
      (left qP 1 [0] [3, 1] [3, 1, 0] a)
      (right qP 0 [0] [1, 3] [3, 1, 0] a) :=
    slideR (m := hydraMacro) (k := 2) (q := qP) 0 [0] [3, 1] [1, 3] [] [3, 1, 0] a (by decide)
  have p2 : Path hydraMacro 5
      (right qP 0 [0] [1, 3] [3, 1, 0] a)
      (right qE (-1) [0] [1, 3] [0, 2, 2] a) :=
    fixedR [0] [1, 3] a (show Path hydraMacro 5 ⟨qP, 0, [3, 1, 0]⟩ ⟨qE, -1, [0, 2, 2]⟩ from by decide)
  have p3 : Path hydraMacro (a * 4)
      (right qE (-1) [0] [1, 3] [0, 2, 2] a)
      (left qE 0 [0] [3, 1] [0, 2, 2] a) := by
    have h := slideL (m := hydraMacro) (k := 4) (q := qE) (-1) [0] [1, 3] [3, 1] [] [0, 2, 2] a (by decide)
    simpa [left, right] using h
  rw [show 6 + a * 6 = 1 + a * 2 + 5 + a * 4 by omega]
  exact framed (join (join (join p0 p1) p2) p3) pre post

/-- Exact Finite-Tail Consumption Theorem (`∀ c n`, `[E:.] (10)^c . #^n ->+ [E:.] . #^{n + 2c}`,
    strictly framed with ZERO left-crossing!). -/
theorem finite_tail_consume (c n : Nat) (pre post : W) :
    ∃ steps, Path hydraMacro steps
      (frame pre post ⟨qE, 0, [0] ++ copies [3, 1] c ++ [0] ++ copies [2] n⟩)
      (frame pre post ⟨qE, 0, [0] ++ [0] ++ copies [2] (n + 2 * c)⟩) := by
  induction c generalizing n with
  | zero =>
    refine ⟨0, ?_⟩
    simp [Path, run, copies]
  | succ c ih =>
    have h1 := finite_tail_step c pre (copies [2] n ++ post)
    simp only [left, frame, List.append_assoc] at h1
    have hsplit : copies [3, 1] (c + 1) = copies [3, 1] c ++ [3, 1] := copies_snoc [3, 1] c
    have hstep : Path hydraMacro (6 + c * 6)
        (frame pre post ⟨qE, 0, [0] ++ copies [3, 1] (c + 1) ++ [0] ++ copies [2] n⟩)
        (frame pre post ⟨qE, 0, [0] ++ copies [3, 1] c ++ [0] ++ copies [2] (n + 2)⟩) := by
      have h2 : copies [2] (n + 2) = [2, 2] ++ copies [2] n := by
        rw [Nat.add_comm n 2, copies_add]; simp [copies]
      simpa [frame, hsplit, h2, List.append_assoc] using h1
    obtain ⟨s2, hs2⟩ := ih (n + 2)
    have hadd : n + 2 + 2 * c = n + 2 * (c + 1) := by omega
    rw [hadd] at hs2
    exact ⟨(6 + c * 6) + s2, join hstep hs2⟩

private theorem base_omega_unwind (a k : Nat) (tail : W) :
    Path hydraMacro (4 + k * 4 + a * 4)
      ⟨qE, 2 * (a : Int) + 2 * (k + 1 : Int),
        [0] ++ copies [1, 3] a ++ copies [2, 3] (k + 1) ++ ([3, 1, 0, 2, 2] ++ tail)⟩
      ⟨qE, 0,
        [0] ++ copies [3, 1] (a + k + 2) ++ ([0, 2, 2] ++ tail)⟩ := by
  have p1 := framed (pushL (m := hydraMacro) (q := qE) (k := 4) (-1) [2, 3] [3, 1] [] (by decide) (k + 1))
    ([0] ++ copies [1, 3] a) ([3, 1, 0, 2, 2] ++ tail)
  have p2 := framed (pushL (m := hydraMacro) (q := qE) (k := 4) (-1) [1, 3] [3, 1] [] (by decide) a)
    [0] (copies [3, 1] (k + 1) ++ ([3, 1, 0, 2, 2] ++ tail))
  have hl1 : (copies [1, 3] a).length = 2 * a := by rw [copies_length]; simp [Nat.mul_comm]
  have hl2 : (copies [2, 3] (k + 1)).length = 2 * (k + 1) := by rw [copies_length]; simp [Nat.mul_comm]
  have p1' : Path hydraMacro ((k + 1) * 4)
      ⟨qE, 2 * (a : Int) + 2 * (k + 1 : Int),
        [0] ++ copies [1, 3] a ++ copies [2, 3] (k + 1) ++ ([3, 1, 0, 2, 2] ++ tail)⟩
      ⟨qE, 2 * (a : Int),
        [0] ++ copies [1, 3] a ++ (copies [3, 1] (k + 1) ++ ([3, 1, 0, 2, 2] ++ tail))⟩ :=
    path_cast p1
      (by simp [hl1, hl2]; omega)
      (by simp [List.append_assoc])
      (by simp [hl1]; omega)
      (by simp)
  have p2' : Path hydraMacro (a * 4)
      ⟨qE, 2 * (a : Int),
        [0] ++ copies [1, 3] a ++ (copies [3, 1] (k + 1) ++ ([3, 1, 0, 2, 2] ++ tail))⟩
      ⟨qE, 0,
        [0] ++ copies [3, 1] (a + k + 2) ++ ([0, 2, 2] ++ tail)⟩ :=
    path_cast p2
      (by simp [hl1]; omega)
      (by simp)
      (by simp)
      (by
        have hcat : copies [3, 1] (a + k + 2) = copies [3, 1] a ++ copies [3, 1] (k + 1) ++ [3, 1] := by
          rw [show a + k + 2 = (a + (k + 1)) + 1 by omega, copies_add, copies_add]; simp [copies]
        simp [hcat, List.append_assoc])
  rw [show 4 + k * 4 + a * 4 = (k + 1) * 4 + a * 4 by omega]
  exact join p1' p2'

private theorem base_omega_front (a k : Nat) (suf : W) :
    Path hydraMacro (24 + a * 2 + k * 10)
      ⟨qE, 0, [0] ++ copies [3, 1] a ++ [3, 3, 1, 1, 0] ++ copies [2, 2] k ++ suf⟩
      ⟨qG, 2 * (a : Int) + 2 * (k + 1 : Int) + 2,
        [0] ++ copies [1, 3] a ++ copies [2, 3] (k + 1) ++ [2, 1, 3] ++ suf⟩ := by
  let R0 : W := [3, 3, 1, 1, 0] ++ copies [2, 2] k ++ suf
  let R1 : W := [2, 1, 3] ++ copies [2, 2] (k + 1) ++ suf
  have hl1 : (copies [1, 3] a).length = 2 * a := by rw [copies_length]; simp [Nat.mul_comm]
  have hl3 : (copies [3, 2] (k + 1)).length = 2 * (k + 1) := by rw [copies_length]; simp [Nat.mul_comm]
  have p0 : Path hydraMacro 1
      ⟨qE, 0, [0] ++ copies [3, 1] a ++ R0⟩
      ⟨qP, 1, [0] ++ copies [3, 1] a ++ R0⟩ := by
    simpa [frame, List.append_assoc] using
      framed (show Path hydraMacro 1 ⟨qE, 0, [0]⟩ ⟨qP, 1, [0]⟩ from by decide) [] (copies [3, 1] a ++ R0)
  have p1_raw := framed (pushR (m := hydraMacro) (q := qP) (k := 2) 0 [3, 1] [1, 3] [] (by decide) a) [0] R0
  have p1 : Path hydraMacro (a * 2)
      ⟨qP, 1, [0] ++ copies [3, 1] a ++ R0⟩
      ⟨qP, 1 + 2 * (a : Int), [0] ++ copies [1, 3] a ++ R0⟩ :=
    path_cast p1_raw (by simp) (by simp) (by simp [hl1]) (by simp)
  have p2_raw := framed (show Path hydraMacro 13 ⟨qP, 0, [3, 3, 1, 1, 0]⟩ ⟨qG, 1, [2, 1, 3, 2, 2]⟩ from by decide)
    ([0] ++ copies [1, 3] a) (copies [2, 2] k ++ suf)
  have p2 : Path hydraMacro 13
      ⟨qP, 1 + 2 * (a : Int), [0] ++ copies [1, 3] a ++ R0⟩
      ⟨qG, 2 + 2 * (a : Int), [0] ++ copies [1, 3] a ++ R1⟩ :=
    path_cast p2_raw
      (by simp [hl1]; omega)
      (by simp [R0, List.append_assoc])
      (by simp [hl1]; omega)
      (by simp [R1, copies_cons, List.append_assoc])
  have p3_raw := framed (pushR (m := hydraMacro) (q := qG) (k := 10) 0 [2, 2] [3, 2] [1, 3] (by decide) (k + 1))
    ([0] ++ copies [1, 3] a ++ [2]) suf
  have p3 : Path hydraMacro ((k + 1) * 10)
      ⟨qG, 2 + 2 * (a : Int), [0] ++ copies [1, 3] a ++ R1⟩
      ⟨qG, 2 * (a : Int) + 2 * (k + 1 : Int) + 2,
        [0] ++ copies [1, 3] a ++ copies [2, 3] (k + 1) ++ [2, 1, 3] ++ suf⟩ :=
    path_cast p3_raw
      (by simp [hl1]; omega)
      (by simp [R1, List.append_assoc])
      (by simp [hl1, hl3]; omega)
      (by
        have hsh := shift_hash_1hash (k + 1)
        calc ([0] ++ copies [1, 3] a ++ [2]) ++ (copies [3, 2] (k + 1) ++ [1, 3] ++ suf)
            = [0] ++ copies [1, 3] a ++ (([2] ++ copies [3, 2] (k + 1)) ++ [1, 3] ++ suf) := by simp [List.append_assoc]
          _ = [0] ++ copies [1, 3] a ++ ((copies [2, 3] (k + 1) ++ [2]) ++ [1, 3] ++ suf) := by rw [hsh]
          _ = [0] ++ copies [1, 3] a ++ copies [2, 3] (k + 1) ++ [2, 1, 3] ++ suf := by simp [List.append_assoc])
  rw [show 24 + a * 2 + k * 10 = 1 + a * 2 + 13 + (k + 1) * 10 by omega]
  simpa [R0, List.append_assoc] using join (join (join p0 p1) p2) p3

/-- Exact Last-Limit-Step Parity Law (EVEN fuel `n = 2*k`):
    `[E:.] (10)^a 1100 . #^{2k} .^5 -> [E:.] (10)^{a + k + 2} . ## .^3` in `42 + 6*a + 14*k` steps. -/
theorem base_omega_even (a k : Nat) (pre post : W) :
    Path hydraMacro (42 + a * 6 + k * 14)
      (frame pre post ⟨qE, 0, [0] ++ copies [3, 1] a ++ [3, 3, 1, 1, 0] ++ copies [2, 2] k ++ [0, 0, 0, 0, 0]⟩)
      (frame pre post ⟨qE, 0, [0] ++ copies [3, 1] (a + k + 2) ++ [0, 2, 2, 0, 0, 0]⟩) := by
  have pf := base_omega_front a k [0, 0, 0, 0, 0]
  have hl1 : (copies [1, 3] a).length = 2 * a := by rw [copies_length]; simp [Nat.mul_comm]
  have hl2 : (copies [2, 3] (k + 1)).length = 2 * (k + 1) := by rw [copies_length]; simp [Nat.mul_comm]
  have pturn_raw := framed
    (show Path hydraMacro 14 ⟨qG, 1, [2, 1, 3, 0, 0, 0, 0, 0]⟩ ⟨qE, -1, [3, 1, 0, 2, 2, 0, 0, 0]⟩ from by decide)
    ([0] ++ copies [1, 3] a ++ copies [2, 3] (k + 1)) []
  have pturn : Path hydraMacro 14
      ⟨qG, 2 * (a : Int) + 2 * (k + 1 : Int) + 2,
        [0] ++ copies [1, 3] a ++ copies [2, 3] (k + 1) ++ [2, 1, 3] ++ [0, 0, 0, 0, 0]⟩
      ⟨qE, 2 * (a : Int) + 2 * (k + 1 : Int),
        [0] ++ copies [1, 3] a ++ copies [2, 3] (k + 1) ++ ([3, 1, 0, 2, 2] ++ [0, 0, 0])⟩ :=
    path_cast pturn_raw
      (by simp [hl1, hl2]; omega)
      (by simp [List.append_assoc])
      (by simp [hl1, hl2]; omega)
      (by simp [List.append_assoc])
  have pu := base_omega_unwind a k [0, 0, 0]
  rw [show 42 + a * 6 + k * 14 = (24 + a * 2 + k * 10) + 14 + (4 + k * 4 + a * 4) by omega]
  exact framed (join (join pf pturn) pu) pre post

/-- Exact Last-Limit-Step Parity Law (ODD fuel `n = 2*k + 1`):
    `[E:.] (10)^a 1100 . #^{2k+1} .^4 -> [E:.] (10)^{a + k + 2} . ## .^3` in `40 + 6*a + 14*k` steps. -/
theorem base_omega_odd (a k : Nat) (pre post : W) :
    Path hydraMacro (40 + a * 6 + k * 14)
      (frame pre post ⟨qE, 0, [0] ++ copies [3, 1] a ++ [3, 3, 1, 1, 0] ++ copies [2, 2] k ++ [2, 0, 0, 0, 0]⟩)
      (frame pre post ⟨qE, 0, [0] ++ copies [3, 1] (a + k + 2) ++ [0, 2, 2, 0, 0, 0]⟩) := by
  have pf := base_omega_front a k [2, 0, 0, 0, 0]
  have hl1 : (copies [1, 3] a).length = 2 * a := by rw [copies_length]; simp [Nat.mul_comm]
  have hl2 : (copies [2, 3] (k + 1)).length = 2 * (k + 1) := by rw [copies_length]; simp [Nat.mul_comm]
  have pturn_raw := framed
    (show Path hydraMacro 12 ⟨qG, 1, [2, 1, 3, 2, 0, 0, 0, 0]⟩ ⟨qE, -1, [3, 1, 0, 2, 2, 0, 0, 0]⟩ from by decide)
    ([0] ++ copies [1, 3] a ++ copies [2, 3] (k + 1)) []
  have pturn : Path hydraMacro 12
      ⟨qG, 2 * (a : Int) + 2 * (k + 1 : Int) + 2,
        [0] ++ copies [1, 3] a ++ copies [2, 3] (k + 1) ++ [2, 1, 3] ++ [2, 0, 0, 0, 0]⟩
      ⟨qE, 2 * (a : Int) + 2 * (k + 1 : Int),
        [0] ++ copies [1, 3] a ++ copies [2, 3] (k + 1) ++ ([3, 1, 0, 2, 2] ++ [0, 0, 0])⟩ :=
    path_cast pturn_raw
      (by simp [hl1, hl2]; omega)
      (by simp [List.append_assoc])
      (by simp [hl1, hl2]; omega)
      (by simp [List.append_assoc])
  have pu := base_omega_unwind a k [0, 0, 0]
  rw [show 40 + a * 6 + k * 14 = (24 + a * 2 + k * 10) + 12 + (4 + k * 4 + a * 4) by omega]
  exact framed (join (join pf pturn) pu) pre post

/-- Combined Exact Base-`ω` Even-Exit Theorem (for ALL `a >= 0` and ALL `n >= 0`, even OR odd):
    `[E:.] (10)^a 1100 . #^n .^5 ->+ [E:.] . #^{2 * (a + n/2 + 3)} .^{3 + n%2}`,
    proving every limit-terminated Hydra run exits with strictly EVEN `#`-count `>= 6`
    (in particular `N + 1 >= 7 >= 3`, satisfying the precondition of `tower2_all_m`). -/
theorem base_omega_even_exit (a n : Nat) (pre post : W) :
    ∃ steps, Path hydraMacro steps
      (frame pre post ⟨qE, 0, [0] ++ copies [3, 1] a ++ [3, 3, 1, 1, 0] ++ copies [2] n ++ [0, 0, 0, 0, 0]⟩)
      (frame pre post ⟨qE, 0, [0, 0] ++ copies [2] (2 * (a + n / 2 + 3)) ++ copies [0] (3 + n % 2)⟩) := by
  have hcopies_22 : ∀ m, copies [2] (2 * m) = copies [2, 2] m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 + 2 * m by omega, copies_add, ih]
      simp [copies]
  let k := n / 2
  by_cases hmod : n % 2 = 0
  · have hn_eq : n = 2 * k := by omega
    have h1 := base_omega_even a k pre post
    obtain ⟨s2, hs2⟩ := finite_tail_consume (a + k + 2) 2 pre ([0, 0, 0] ++ post)
    have h1' : Path hydraMacro (42 + a * 6 + k * 14)
        (frame pre post ⟨qE, 0, [0] ++ copies [3, 1] a ++ [3, 3, 1, 1, 0] ++ copies [2] n ++ [0, 0, 0, 0, 0]⟩)
        (frame pre ([0, 0, 0] ++ post) ⟨qE, 0, [0] ++ copies [3, 1] (a + k + 2) ++ [0] ++ copies [2] 2⟩) := by
      rw [hn_eq, hcopies_22]
      simpa [frame, copies, List.append_assoc] using h1
    have h2' : Path hydraMacro s2
        (frame pre ([0, 0, 0] ++ post) ⟨qE, 0, [0] ++ copies [3, 1] (a + k + 2) ++ [0] ++ copies [2] 2⟩)
        (frame pre post ⟨qE, 0, [0, 0] ++ copies [2] (2 * (a + k + 3)) ++ copies [0] (3 + n % 2)⟩) := by
      have hn2 : 2 + 2 * (a + k + 2) = 2 * (a + k + 3) := by omega
      rw [hn2] at hs2
      simpa [frame, hmod, copies, List.append_assoc] using hs2
    exact ⟨(42 + a * 6 + k * 14) + s2, join h1' h2'⟩
  · have hmod1 : n % 2 = 1 := by omega
    have hn_eq : n = 2 * k + 1 := by omega
    have h1 := base_omega_odd a k pre ([0] ++ post)
    obtain ⟨s2, hs2⟩ := finite_tail_consume (a + k + 2) 2 pre ([0, 0, 0, 0] ++ post)
    have h1' : Path hydraMacro (40 + a * 6 + k * 14)
        (frame pre post ⟨qE, 0, [0] ++ copies [3, 1] a ++ [3, 3, 1, 1, 0] ++ copies [2] n ++ [0, 0, 0, 0, 0]⟩)
        (frame pre ([0, 0, 0, 0] ++ post) ⟨qE, 0, [0] ++ copies [3, 1] (a + k + 2) ++ [0] ++ copies [2] 2⟩) := by
      have hc : copies [2] n = copies [2, 2] k ++ [2] := by
        rw [hn_eq, copies_snoc, hcopies_22]
      rw [hc]
      simpa [frame, copies, List.append_assoc] using h1
    have h2' : Path hydraMacro s2
        (frame pre ([0, 0, 0, 0] ++ post) ⟨qE, 0, [0] ++ copies [3, 1] (a + k + 2) ++ [0] ++ copies [2] 2⟩)
        (frame pre post ⟨qE, 0, [0, 0] ++ copies [2] (2 * (a + k + 3)) ++ copies [0] (3 + n % 2)⟩) := by
      have hn2 : 2 + 2 * (a + k + 2) = 2 * (a + k + 3) := by omega
      rw [hn2] at hs2
      simpa [frame, hmod1, copies, List.append_assoc] using hs2
    exact ⟨(40 + a * 6 + k * 14) + s2, join h1' h2'⟩

/-! ## Part 2b: Exact All-`m >= 3` Tower Law 2 (`[E:.] #^m ->+ [E:.] 1^{m-1} 0^{m-1} . #`) -/

private theorem tower2_inner_step (s : Nat) (hs : s = 1 ∨ s = 2) (i : Nat) (pre post : W) :
    Path hydraMacro (3 + i * 4)
      (frame pre post ⟨qE, 0, [s] ++ copies [3] i ++ copies [1] i ++ [2]⟩)
      (frame pre post ⟨qE, -1, copies [3] (i + 1) ++ copies [1] (i + 1)⟩) := by
  have hli : ∀ a, (copies [a] i).length = i := fun a => by rw [copies_length]; simp
  have p0_core : Path hydraMacro 1 ⟨qE, 0, [s]⟩ ⟨qF, 1, [2]⟩ := by
    rcases hs with rfl | rfl <;> decide
  have p0 : Path hydraMacro 1
      ⟨qE, 0, [s] ++ copies [3] i ++ copies [1] i ++ [2]⟩
      ⟨qF, 1, [2] ++ copies [3] i ++ copies [1] i ++ [2]⟩ :=
    path_cast (framed p0_core [] (copies [3] i ++ copies [1] i ++ [2]))
      (by simp) (by simp [List.append_assoc]) (by simp) (by simp [List.append_assoc])
  have h1 : Path hydraMacro (i * 1)
      ⟨qF, 1, [2] ++ copies [3] i ++ copies [1] i ++ [2]⟩
      ⟨qF, 1 + (i : Int), [2] ++ copies [1] i ++ copies [1] i ++ [2]⟩ :=
    path_cast (framed (pushR 0 [3] [1] [] (by decide) i) [2] (copies [1] i ++ [2]))
      (by simp) (by simp [List.append_assoc]) (by simp [hli]) (by simp [List.append_assoc])
  have h2 : Path hydraMacro (i * 1)
      ⟨qF, 1 + (i : Int), [2] ++ copies [1] i ++ copies [1] i ++ [2]⟩
      ⟨qF, 1 + 2 * (i : Int), [2] ++ copies [1] i ++ copies [3] i ++ [2]⟩ :=
    path_cast (framed (pushR 0 [1] [3] [] (by decide) i) ([2] ++ copies [1] i) [2])
      (by simp [hli]; omega) (by simp [List.append_assoc]) (by simp [hli]; omega) (by simp [List.append_assoc])
  have h3 : Path hydraMacro 1
      ⟨qF, 1 + 2 * (i : Int), [2] ++ copies [1] i ++ copies [3] i ++ [2]⟩
      ⟨qB, 2 * (i : Int), [2] ++ copies [1] i ++ copies [3] i ++ [1]⟩ :=
    path_cast (framed (show Path hydraMacro 1 ⟨qF, 0, [2]⟩ ⟨qB, -1, [1]⟩ from by decide)
      ([2] ++ copies [1] i ++ copies [3] i) [])
      (by simp [hli]; omega) (by simp [List.append_assoc]) (by simp [hli]; omega) (by simp [List.append_assoc])
  have h4 : Path hydraMacro (i * 1)
      ⟨qB, 2 * (i : Int), [2] ++ copies [1] i ++ copies [3] i ++ [1]⟩
      ⟨qB, (i : Int), [2] ++ copies [1] i ++ copies [1] i ++ [1]⟩ :=
    path_cast (framed (pushL (-1) [3] [1] [] (by decide) i) ([2] ++ copies [1] i) [1])
      (by simp [hli]; omega) (by simp [List.append_assoc]) (by simp [hli]; omega) (by simp [List.append_assoc])
  have h5 : Path hydraMacro (i * 1)
      ⟨qB, (i : Int), [2] ++ copies [1] i ++ copies [1] i ++ [1]⟩
      ⟨qB, 0, [2] ++ copies [3] i ++ copies [1] i ++ [1]⟩ :=
    path_cast (framed (pushL (-1) [1] [3] [] (by decide) i) [2] (copies [1] i ++ [1]))
      (by simp [hli]; omega) (by simp [List.append_assoc]) (by simp) (by simp [List.append_assoc])
  have h6 : Path hydraMacro 1
      ⟨qB, 0, [2] ++ copies [3] i ++ copies [1] i ++ [1]⟩
      ⟨qE, -1, copies [3] (i + 1) ++ copies [1] (i + 1)⟩ :=
    path_cast (framed (show Path hydraMacro 1 ⟨qB, 0, [2]⟩ ⟨qE, -1, [3]⟩ from by decide)
      [] (copies [3] i ++ copies [1] i ++ [1]))
      (by simp) (by simp [List.append_assoc]) (by simp)
      (by simp [copies_cons, copies_comm_elem, List.append_assoc])
  rw [show 3 + i * 4 = 1 + i * 1 + i * 1 + 1 + i * 1 + i * 1 + 1 by omega]
  exact framed (join (join (join (join (join (join p0 h1) h2) h3) h4) h5) h6) pre post

private theorem tower2_inner_zeros (m i : Nat) (pre post : W) :
    ∃ steps, Path hydraMacro steps
      (frame pre post ⟨qE, (m : Int) - 1, copies [1] m ++ copies [3] i ++ copies [1] i ++ copies [2] m⟩)
      (frame pre post ⟨qE, -1, copies [3] (i + m) ++ copies [1] (i + m)⟩) := by
  induction m generalizing i with
  | zero =>
    refine ⟨0, ?_⟩
    simp [Path, run, copies]
  | succ m ih =>
    have hli : ∀ a k, (copies [a] k).length = k := fun a k => by rw [copies_length]; simp
    have hs := tower2_inner_step 1 (Or.inl rfl) i (pre ++ copies [1] m) (copies [2] m ++ post)
    have h1 : Path hydraMacro (3 + i * 4)
        (frame pre post ⟨qE, (m + 1 : Int) - 1,
          copies [1] (m + 1) ++ copies [3] i ++ copies [1] i ++ copies [2] (m + 1)⟩)
        (frame pre post ⟨qE, (m : Int) - 1,
          copies [1] m ++ copies [3] (i + 1) ++ copies [1] (i + 1) ++ copies [2] m⟩) :=
      path_cast hs
        (by simp [hli])
        (by
          have hc1 : copies [1] (m + 1) = copies [1] m ++ [1] := copies_snoc [1] m
          have hc2 : copies [2] (m + 1) = [2] ++ copies [2] m := copies_cons [2] m
          rw [hc1, hc2]; simp [List.append_assoc])
        (by simp [hli]; omega)
        (by simp [List.append_assoc])
    obtain ⟨s2, hs2⟩ := ih (i + 1)
    have hadd : i + 1 + m = i + (m + 1) := by omega
    rw [hadd] at hs2
    exact ⟨(3 + i * 4) + s2, join h1 hs2⟩

/-- Exact Tower Law 2 Wrap (`∀ j >= 1`):
    `[E:#] 1^j 0^j . # . ->+ 1^{j+1} 0^{j+1} . #` at `E@(-1)` (framed for arbitrary left/right tape). -/
theorem tower2_wrap (j : Nat) (hj : j ≥ 1) (pre post : W) :
    ∃ steps, Path hydraMacro steps
      (frame pre post ⟨qE, 0, [2] ++ copies [3] j ++ copies [1] j ++ [0, 2, 0]⟩)
      (frame pre post ⟨qE, -1, copies [3] (j + 1) ++ copies [1] (j + 1) ++ [0, 2]⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hli : ∀ a n, (copies [a] n).length = n := fun a n => by rw [copies_length]; simp
  have p0 : Path hydraMacro 1
      ⟨qE, 0, [2] ++ copies [3] (m + 1) ++ copies [1] (m + 1) ++ [0, 2, 0]⟩
      ⟨qF, 1, [2] ++ copies [3] (m + 1) ++ copies [1] (m + 1) ++ [0, 2, 0]⟩ :=
    path_cast (framed (show Path hydraMacro 1 ⟨qE, 0, [2]⟩ ⟨qF, 1, [2]⟩ from by decide)
      [] (copies [3] (m + 1) ++ copies [1] (m + 1) ++ [0, 2, 0]))
      (by simp) (by simp [List.append_assoc]) (by simp) (by simp [List.append_assoc])
  have h1 : Path hydraMacro ((m + 1) * 1)
      ⟨qF, 1, [2] ++ copies [3] (m + 1) ++ copies [1] (m + 1) ++ [0, 2, 0]⟩
      ⟨qF, 1 + (m + 1 : Int), [2] ++ copies [1] (m + 1) ++ copies [1] (m + 1) ++ [0, 2, 0]⟩ :=
    path_cast (framed (pushR 0 [3] [1] [] (by decide) (m + 1)) [2] (copies [1] (m + 1) ++ [0, 2, 0]))
      (by simp) (by simp [List.append_assoc]) (by simp [hli]) (by simp [List.append_assoc])
  have h2 : Path hydraMacro ((m + 1) * 1)
      ⟨qF, 1 + (m + 1 : Int), [2] ++ copies [1] (m + 1) ++ copies [1] (m + 1) ++ [0, 2, 0]⟩
      ⟨qF, 1 + 2 * (m + 1 : Int), [2] ++ copies [1] (m + 1) ++ copies [3] (m + 1) ++ [0, 2, 0]⟩ :=
    path_cast (framed (pushR 0 [1] [3] [] (by decide) (m + 1)) ([2] ++ copies [1] (m + 1)) [0, 2, 0])
      (by simp [hli]; omega) (by simp [List.append_assoc]) (by simp [hli]; omega) (by simp [List.append_assoc])
  have h3 : Path hydraMacro 3
      ⟨qF, 1 + 2 * (m + 1 : Int), [2] ++ copies [1] (m + 1) ++ copies [3] (m + 1) ++ [0, 2, 0]⟩
      ⟨qR, 2 * (m + 1 : Int), [2] ++ copies [1] (m + 1) ++ copies [3] (m + 1) ++ [1, 3, 0]⟩ :=
    path_cast (framed (show Path hydraMacro 3 ⟨qF, 0, [0, 2, 0]⟩ ⟨qR, -1, [1, 3, 0]⟩ from by decide)
      ([2] ++ copies [1] (m + 1) ++ copies [3] (m + 1)) [])
      (by simp [hli]; omega) (by simp [List.append_assoc]) (by simp [hli]; omega) (by simp [List.append_assoc])
  have h4 : Path hydraMacro ((m + 1) * 1)
      ⟨qR, 2 * (m + 1 : Int), [2] ++ copies [1] (m + 1) ++ copies [3] (m + 1) ++ [1, 3, 0]⟩
      ⟨qR, (m + 1 : Int), [2] ++ copies [1] (m + 1) ++ copies [1] (m + 1) ++ [1, 3, 0]⟩ :=
    path_cast (framed (pushL (-1) [3] [1] [] (by decide) (m + 1)) ([2] ++ copies [1] (m + 1)) [1, 3, 0])
      (by simp [hli]; omega) (by simp [List.append_assoc]) (by simp [hli]; omega) (by simp [List.append_assoc])
  have h5 : Path hydraMacro ((m + 1) * 1)
      ⟨qR, (m + 1 : Int), [2] ++ copies [1] (m + 1) ++ copies [1] (m + 1) ++ [1, 3, 0]⟩
      ⟨qR, 0, [2] ++ copies [3] (m + 1) ++ copies [1] (m + 1) ++ [1, 3, 0]⟩ :=
    path_cast (framed (pushL (-1) [1] [3] [] (by decide) (m + 1)) [2] (copies [1] (m + 1) ++ [1, 3, 0]))
      (by simp [hli]; omega) (by simp [List.append_assoc]) (by simp) (by simp [List.append_assoc])
  have h6 : Path hydraMacro 2
      ⟨qR, 0, [2] ++ copies [3] (m + 1) ++ copies [1] (m + 1) ++ [1, 3, 0]⟩
      ⟨qP, 2, [2, 2] ++ copies [3] m ++ copies [1] (m + 2) ++ [3, 0]⟩ :=
    path_cast (framed (show Path hydraMacro 2 ⟨qR, 0, [2, 3]⟩ ⟨qP, 2, [2, 2]⟩ from by decide)
      [] (copies [3] m ++ copies [1] (m + 2) ++ [3, 0]))
      (by simp)
      (by
        have hc3 : copies [3] (m + 1) = [3] ++ copies [3] m := copies_cons [3] m
        have hc1 : copies [1] (m + 2) = copies [1] (m + 1) ++ [1] := copies_snoc [1] (m + 1)
        simp [hc3, hc1, List.append_assoc])
      (by simp)
      (by simp [List.append_assoc])
  have h7 : Path hydraMacro (m * 1)
      ⟨qP, 2, [2, 2] ++ copies [3] m ++ copies [1] (m + 2) ++ [3, 0]⟩
      ⟨qP, 2 + (m : Int), [2, 2] ++ copies [1] m ++ copies [1] (m + 2) ++ [3, 0]⟩ :=
    path_cast (framed (pushR 0 [3] [1] [] (by decide) m) [2, 2] (copies [1] (m + 2) ++ [3, 0]))
      (by simp) (by simp [List.append_assoc]) (by simp [hli]) (by simp [List.append_assoc])
  have h8 : Path hydraMacro ((m + 2) * 1)
      ⟨qP, 2 + (m : Int), [2, 2] ++ copies [1] m ++ copies [1] (m + 2) ++ [3, 0]⟩
      ⟨qP, 4 + 2 * (m : Int), [2, 2] ++ copies [1] m ++ copies [3] (m + 2) ++ [3, 0]⟩ :=
    path_cast (framed (pushR 0 [1] [3] [] (by decide) (m + 2)) ([2, 2] ++ copies [1] m) [3, 0])
      (by simp [hli]; omega) (by simp [List.append_assoc]) (by simp [hli]; omega) (by simp [List.append_assoc])
  have h9 : Path hydraMacro 3
      ⟨qP, 4 + 2 * (m : Int), [2, 2] ++ copies [1] m ++ copies [3] (m + 2) ++ [3, 0]⟩
      ⟨qE, 3 + 2 * (m : Int), [2, 2] ++ copies [1] m ++ copies [3] (m + 2) ++ [0, 2]⟩ :=
    path_cast (framed (show Path hydraMacro 3 ⟨qP, 0, [3, 0]⟩ ⟨qE, -1, [0, 2]⟩ from by decide)
      ([2, 2] ++ copies [1] m ++ copies [3] (m + 2)) [])
      (by simp [hli]; omega) (by simp [List.append_assoc]) (by simp [hli]; omega) (by simp [List.append_assoc])
  have h10 : Path hydraMacro ((m + 2) * 1)
      ⟨qE, 3 + 2 * (m : Int), [2, 2] ++ copies [1] m ++ copies [3] (m + 2) ++ [0, 2]⟩
      ⟨qE, 1 + (m : Int), [2, 2] ++ copies [1] m ++ copies [2] (m + 2) ++ [0, 2]⟩ :=
    path_cast (framed (pushL (-1) [3] [2] [] (by decide) (m + 2)) ([2, 2] ++ copies [1] m) [0, 2])
      (by simp [hli]; omega) (by simp [List.append_assoc]) (by simp [hli]; omega) (by simp [List.append_assoc])
  obtain ⟨sz, hsz⟩ := tower2_inner_zeros m 0 [2, 2] ([2, 2, 0, 2])
  have h11 : Path hydraMacro sz
      ⟨qE, 1 + (m : Int), [2, 2] ++ copies [1] m ++ copies [2] (m + 2) ++ [0, 2]⟩
      ⟨qE, 1, [2, 2] ++ copies [3] m ++ copies [1] m ++ [2, 2, 0, 2]⟩ :=
    path_cast hsz
      (by simp; omega)
      (by
        have hc2 : copies [2] (m + 2) = copies [2] m ++ [2, 2] := by
          rw [copies_snoc, copies_snoc]; simp [List.append_assoc]
        rw [hc2]; simp [copies, List.append_assoc])
      (by simp)
      (by simp [List.append_assoc])
  have h12 : Path hydraMacro (3 + m * 4)
      ⟨qE, 1, [2, 2] ++ copies [3] m ++ copies [1] m ++ [2, 2, 0, 2]⟩
      ⟨qE, 0, [2] ++ copies [3] (m + 1) ++ copies [1] (m + 1) ++ [2, 0, 2]⟩ :=
    path_cast (tower2_inner_step 2 (Or.inr rfl) m [2] [2, 0, 2])
      (by simp) (by simp [List.append_assoc]) (by simp) (by simp [List.append_assoc])
  have h13 : Path hydraMacro (3 + (m + 1) * 4)
      ⟨qE, 0, [2] ++ copies [3] (m + 1) ++ copies [1] (m + 1) ++ [2, 0, 2]⟩
      ⟨qE, -1, copies [3] (m + 2) ++ copies [1] (m + 2) ++ [0, 2]⟩ :=
    path_cast (tower2_inner_step 2 (Or.inr rfl) (m + 1) [] [0, 2])
      (by simp) (by simp [List.append_assoc]) (by simp) (by simp [List.append_assoc])
  have h_all := join (join (join (join (join (join (join (join (join (join (join (join (join p0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13
  exact ⟨_, framed h_all pre post⟩

/-- Exact All-`m >= 3` Tower Law 2 (`[E:.] #^{n+3} .^{n+3} ->+ [E:.] 1^{n+2} 0^{n+2} . #`):
    Proves `M22_NAT_TNF` and `M23_F3_TNF` convert ANY `#^m` wall (`m >= 3`) into the exact
    canonical height-`(m-2)` Hydra tower `1^{m-1} 0^{m-1} . #` (`ord = ω ↑↑ (m - 2)`) with
    ZERO left-crossing. -/
theorem tower2_all_m (n : Nat) (pre post : W) :
    ∃ steps, Path hydraMacro steps
      (frame pre post ⟨qE, 0, [0] ++ copies [2] (n + 3) ++ copies [0] (n + 3)⟩)
      (frame pre post ⟨qE, 0, [0] ++ copies [3] (n + 2) ++ copies [1] (n + 2) ++ [0, 2]⟩) := by
  have hli : ∀ a k, (copies [a] k).length = k := fun a k => by rw [copies_length]; simp
  have p0 : Path hydraMacro 1
      ⟨qE, 0, [0] ++ copies [2] (n + 3) ++ copies [0] (n + 3)⟩
      ⟨qP, 1, [0] ++ copies [2] (n + 3) ++ copies [0] (n + 3)⟩ :=
    path_cast (framed (show Path hydraMacro 1 ⟨qE, 0, [0]⟩ ⟨qP, 1, [0]⟩ from by decide)
      [] (copies [2] (n + 3) ++ copies [0] (n + 3)))
      (by simp) (by simp) (by simp) (by simp)
  have p1a : Path hydraMacro 3
      ⟨qP, 1, [0] ++ copies [2] (n + 3) ++ copies [0] (n + 3)⟩
      ⟨qP, 2, [0] ++ copies [2] (n + 3) ++ copies [0] (n + 3)⟩ :=
    path_cast (framed (show Path hydraMacro 3 ⟨qP, 1, [0, 2]⟩ ⟨qP, 2, [0, 2]⟩ from by decide)
      [] (copies [2] (n + 2) ++ copies [0] (n + 3)))
      (by simp) (by simp [copies_cons]) (by simp) (by simp [copies_cons])
  have p1b : Path hydraMacro ((n + 2) * 3)
      ⟨qP, 2, [0] ++ copies [2] (n + 3) ++ copies [0] (n + 3)⟩
      ⟨qP, (n + 4 : Int), [0] ++ copies [2] (n + 3) ++ copies [0] (n + 3)⟩ :=
    path_cast (framed (pushR 1 [2] [2] [2] (by decide) (n + 2)) [0] (copies [0] (n + 3)))
      (by simp)
      (by simp [copies_cons])
      (by simp [hli]; omega)
      (by simp [copies_snoc, List.append_assoc])
  have p2 : Path hydraMacro 19
      ⟨qP, (n + 4 : Int), [0] ++ copies [2] (n + 3) ++ copies [0] (n + 3)⟩
      ⟨qE, (n + 1 : Int), [0] ++ copies [2] (n + 1) ++ copies [3] 1 ++ copies [1] 1 ++ [0, 2] ++ copies [0] (n + 1)⟩ :=
    path_cast (framed (show Path hydraMacro 19 ⟨qP, 3, [2, 2, 2, 0, 0]⟩ ⟨qE, 0, [2, 3, 1, 0, 2]⟩ from by decide)
      ([0] ++ copies [2] n) (copies [0] (n + 1)))
      (by simp [hli]; omega)
      (by
        have h1 : copies [2] (n + 3) = copies [2] n ++ [2, 2, 2] := by
          rw [copies_snoc, copies_snoc, copies_snoc]; simp [List.append_assoc]
        have h2 : copies [0] (n + 3) = [0, 0] ++ copies [0] (n + 1) := by
          rw [copies_cons, copies_cons]; simp
        simp [h1, h2, List.append_assoc])
      (by simp [hli])
      (by
        have hc : copies [2] (n + 1) = copies [2] n ++ [2] := copies_snoc [2] n
        rw [hc]; simp [copies, List.append_assoc])
  have hwrap_loop : ∀ (r j : Nat), j ≥ 1 →
      ∃ s, Path hydraMacro s
        ⟨qE, (r : Int), [0] ++ copies [2] r ++ copies [3] j ++ copies [1] j ++ [0, 2] ++ copies [0] r⟩
        ⟨qE, 0, [0] ++ copies [3] (j + r) ++ copies [1] (j + r) ++ [0, 2]⟩ := by
    intro r
    induction r with
    | zero =>
      intro j _
      refine ⟨0, ?_⟩
      simp [Path, run, copies]
    | succ r ih =>
      intro j hj
      obtain ⟨s1, hs1⟩ := tower2_wrap j hj ([0] ++ copies [2] r) (copies [0] r)
      have h1 : Path hydraMacro s1
          ⟨qE, (r + 1 : Int), [0] ++ copies [2] (r + 1) ++ copies [3] j ++ copies [1] j ++ [0, 2] ++ copies [0] (r + 1)⟩
          ⟨qE, (r : Int), [0] ++ copies [2] r ++ copies [3] (j + 1) ++ copies [1] (j + 1) ++ [0, 2] ++ copies [0] r⟩ :=
        path_cast hs1
          (by simp [hli])
          (by
            have hc2 : copies [2] (r + 1) = copies [2] r ++ [2] := copies_snoc [2] r
            have hc0 : copies [0] (r + 1) = [0] ++ copies [0] r := copies_cons [0] r
            rw [hc2, hc0]; simp [List.append_assoc])
          (by simp [hli]; omega)
          (by simp [List.append_assoc])
      obtain ⟨s2, hs2⟩ := ih (j + 1) (by omega)
      have hadd : j + 1 + r = j + (r + 1) := by omega
      rw [hadd] at hs2
      exact ⟨s1 + s2, join h1 hs2⟩
  obtain ⟨sw, hsw⟩ := hwrap_loop (n + 1) 1 (by omega)
  have hadd : 1 + (n + 1) = n + 2 := by omega
  rw [hadd] at hsw
  have htotal := join (join (join (join p0 p1a) p1b) p2) hsw
  exact ⟨_, framed htotal pre post⟩

/-! ## Part 3: Concrete Kernel-Checked Initial-Seed Reductions (`M22`, `BB(21)`, `M23`) -/

/-- `BB(21)` Pass-1 seed (`111010010010 . ##`, `ω^(ω^2+1)+1`) reduces in 488 macro steps (2 turns) to
    `11101000 111001010010 . ##` (`ω^(ω^2) + ω^(ω+2) + 1`). -/
theorem bb21_seed_to_turn2 (pre post : W) :
    Path hydraMacro 488
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2] ++ List.replicate 8 0⟩)
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 0, 2, 2]⟩) :=
  framed (by decide) pre post

/-- `M22_NAT_TNF` boot seed (`11110000`, `ω^(ω^ω)`) reduces in 310 macro steps (1 turn) to
    `11101010010010 . ##` (`ω^(ω^3+1) + 1`). -/
theorem m22_step1_dominates_bb21 (pre post : W) :
    Path hydraMacro 310
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 3, 1, 1, 1, 1] ++ List.replicate 11 0⟩)
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2, 0, 0]⟩) :=
  framed (by decide) pre post

/-- `M22_NAT_TNF` Turn 1 -> Turn 3 (788 macro steps):
    `11101010010010 . ##` -> `1110101000 111010011001010010 . ##` (`ω^(ω^3) + ω^(ω^2+ω+2) + 1`). -/
theorem m22_turn1_to_turn3 (pre post : W) :
    Path hydraMacro 788
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2] ++ List.replicate 14 0⟩)
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 1, 3, 1, 3, 1, 1, 1, 3, 3, 3, 1, 3, 1, 1, 3, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 0, 2, 2]⟩) :=
  framed (by decide) pre post

/-- `M22_NAT_TNF` Turn 3 -> Turn 5 (760 macro steps):
    `1110101000 111010011001010010 . ##` -> `1110101000 11101001100100 111001010010 . ##`
    (`ω^(ω^3) + ω^(ω^2+ω+1) + ω^(ω+2) + 1`), exposing the EXACT shared suffix `111001010010 . ##`
    with `BB(21)` Turn 2! -/
theorem m22_turn3_to_turn5 (pre post : W) :
    Path hydraMacro 760
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 1, 3, 1, 3, 1, 1, 1, 3, 3, 3, 1, 3, 1, 1, 3, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 0, 2, 2] ++ List.replicate 8 0⟩)
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 1, 3, 1, 3, 1, 1, 1, 3, 3, 3, 1, 3, 1, 1, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 0, 2, 2]⟩) :=
  framed (by decide) pre post

/-- Combined `M22_NAT_TNF` Boot Seed -> Turn 5 (1,858 macro steps, zero left-crossing). -/
theorem m22_seed_to_turn5 (pre post : W) :
    Path hydraMacro 1858
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 3, 1, 1, 1, 1] ++ List.replicate 31 0⟩)
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 1, 3, 1, 3, 1, 1, 1, 3, 3, 3, 1, 3, 1, 1, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 0, 2, 2]⟩) := by
  have h1 := m22_step1_dominates_bb21 pre (List.replicate 20 0 ++ post)
  have h2 := m22_turn1_to_turn3 pre (List.replicate 8 0 ++ post)
  have h3 := m22_turn3_to_turn5 pre post
  have h1' : Path hydraMacro 310
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 3, 1, 1, 1, 1] ++ List.replicate 31 0⟩)
      (frame pre (List.replicate 8 0 ++ post) ⟨qE, 0, [0, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2] ++ List.replicate 14 0⟩) := by
    simpa [frame, List.append_assoc] using h1
  have h2' : Path hydraMacro 788
      (frame pre (List.replicate 8 0 ++ post) ⟨qE, 0, [0, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2] ++ List.replicate 14 0⟩)
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 1, 3, 1, 3, 1, 1, 1, 3, 3, 3, 1, 3, 1, 1, 3, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 0, 2, 2] ++ List.replicate 8 0⟩) := by
    simpa [frame, List.append_assoc] using h2
  rw [show 1858 = 310 + 788 + 760 by omega]
  exact join (join h1' h2') h3

/-- `M23_F3_TNF` boot seed (`1111100000`, `ω^(ω^(ω^ω))`) reduces in 506 macro steps (1 turn) to
    `111101010010010010 . ##` (`ω^(ω^(ω^3+1)+1) + 1`). -/
theorem m23_step1 (pre post : W) :
    Path hydraMacro 506
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1] ++ List.replicate 13 0⟩)
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2, 0, 0]⟩) :=
  framed (by decide) pre post

/-- `M23_F3_TNF` Turn 1 -> Turn 3 (870 macro steps):
    `111101010010010010 . ##` -> `11110101001000 1111001010010010 . ##`
    (`ω^(ω^(ω^3+1)) + ω^(ω^(ω+2)+1) + 1`). -/
theorem m23_turn1_to_turn3 (pre post : W) :
    Path hydraMacro 870
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2] ++ List.replicate 12 0⟩)
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 1, 3, 3, 3, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2]⟩) :=
  framed (by decide) pre post

/-- Combined `M23_F3_TNF` Boot Seed -> Turn 3 (1,376 macro steps, zero left-crossing). -/
theorem m23_seed_to_turn3 (pre post : W) :
    Path hydraMacro 1376
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1] ++ List.replicate 23 0⟩)
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 1, 3, 3, 3, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2]⟩) := by
  have h1 := m23_step1 pre (List.replicate 10 0 ++ post)
  have h2 := m23_turn1_to_turn3 pre post
  have h1' : Path hydraMacro 506
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1] ++ List.replicate 23 0⟩)
      (frame pre post ⟨qE, 0, [0, 3, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2] ++ List.replicate 12 0⟩) := by
    simpa [frame, List.append_assoc] using h1
  rw [show 1376 = 506 + 870 by omega]
  exact join h1' h2

end HydraMacro
