import MacroReturnKernel

open MacroReturn

/-!
# LPrSSMacro — Parametric `hzyhhzy` `local(d)` LPrSS Core, Left-Wall Invariance & `J = 9` Portal

Formalizes `hzyhhzy`'s parametric `18 + 3d` LPrSS macro-machine `lprssMacro d` (`7 + d` macro
states, `4` two-bit symbols `Z=00, G=01, O=10, C=11`, `22 + 4d` internal rules + `T(Z)` pass-exit
rule = `23 + 4d` core rules for every `d ≥ 1`), proves:
1. Exact rule counts (`31 / 35 / 39` for `d = 2, 3, 4` and `23 + 4d` for all `d ≥ 1`).
2. Sound decidable checkers (`checkSimulatesDirect_sound`, `checkSimulatesMirrored_sound`) verifying
   all `23 + 4d` core rules on any binary `1RB`-TNF TM.
3. Global multi-step lifting + `RunInBounds` left-wall invariance (`min_pos ≥ -2`, arbitrary left
   prefix `L` at `pos ≤ -3` 100% untouched across arbitrary sequences of core steps and `T(Z)` exit),
   for both direct (`F2`) and mirrored (`F4`) machines.
4. Structural left-wall theorem directly on `lprssMacro d`: no left-moving state ever steps left
   off sentinel block `0 = Z`, and `ValidHeadPos` is preserved by every step.
5. Generic all-`K ≥ 2` `J = 9` self-reflection portal induction lemmas and all-`K ≥ 0` framed-halt
   lemmas for both `F2` (direct, `8K + 3` / `2` steps) and `F4` (mirrored, `8K + 3`, `8K + 5`,
   `8K + 3` / `3` steps).
6. Concrete 633-macro-step Pass 1 of `d = 2` (`[0, 2]` at `h = 4` → `T(Z)` with `O^19`, exact `h₁ = 18`).

Original Lean 4 formalization © 2026 maxilism (CC BY 4.0).
The underlying `18 + 3d` LPrSS macro-core architecture originates from hzyhhzy's `bb24-27-30`
machines (github.com/hzyhhzy/busy-beaver-results); see SOURCES.md.
-/

namespace LPrSSMacro

set_option maxRecDepth 64000

/-! ## Part 1: Parametric `local(d)` Macro-Machine (`23 + 4d` Core Rules) -/

abbrev qS : Nat := 0
abbrev qB : Nat := 1
abbrev qR : Nat := 2
abbrev qK : Nat := 3
abbrev qA : Nat := 4
abbrev qF : Nat := 5
abbrev qT : Nat := 6
/-- Phase state `P_j` for `1 ≤ j ≤ d` (`qP 1 = 7`, `qP 2 = 8`, `qP 3 = 9`, `qP 4 = 10`). -/
abbrev qP (j : Nat) : Nat := 6 + j

abbrev sZ : Nat := 0  -- Z = 00
abbrev sG : Nat := 1  -- G = 01
abbrev sO : Nat := 2  -- O = 10
abbrev sC : Nat := 3  -- C = 11

/-- Left-entry macro states `{S, B, R, T}` enter a 2-bit block at offset `1` (right cell). -/
def isLeftEntry (q : Nat) : Bool :=
  q == qS || q == qB || q == qR || q == qT

/-- Transition row for phase state `P_{k+1}` (`k ≥ 1`, i.e., `j = 2 .. d`, row index `7 + k`). -/
def phaseRow (k : Nat) : List (Option Act) :=
  [some ⟨sC, true, some qF⟩,
   some ⟨sC, true, some (7 + k)⟩,
   some ⟨sC, true, some (6 + k)⟩,
   some ⟨sO, true, some (7 + k)⟩]

/-- Build phase rows `P_2 .. P_d` (`d - 1` rows when `d ≥ 1`). -/
def upperPhaseRows (d : Nat) : TM :=
  (List.range (d - 1)).map fun i => phaseRow (i + 1)

/-- Exact `(7 + d)`-state, 4-symbol `hzyhhzy` `local(d)` macro-machine (`d ≥ 1`).
The `T(Z)` pass-exit slot `(qT, sZ)` is `none` here and proved separately as rule `23 + 4d`. -/
def lprssMacro (d : Nat) : TM :=
  [ -- 0 = S (left-entry)
    [some ⟨sZ, true, some qA⟩, some ⟨sG, true, some (qP d)⟩, some ⟨sG, true, some (qP d)⟩, some ⟨sO, false, some qS⟩],
    -- 1 = B (left-entry)
    [some ⟨sC, true, some qK⟩, some ⟨sC, false, some qS⟩, some ⟨sC, false, some qB⟩, some ⟨sG, false, some qB⟩],
    -- 2 = R (left-entry)
    [none, some ⟨sG, true, some qK⟩, some ⟨sC, false, some qR⟩, some ⟨sG, false, some qR⟩],
    -- 3 = K (right-entry)
    [none, some ⟨sZ, true, some (qP 1)⟩, none, some ⟨sG, true, some qA⟩],
    -- 4 = A (right-entry)
    [some ⟨sO, false, some qT⟩, some ⟨sC, true, some qA⟩, some ⟨sC, false, some qR⟩, some ⟨sO, true, some qA⟩],
    -- 5 = F (right-entry)
    [some ⟨sZ, false, some qB⟩, none, some ⟨sC, false, some qR⟩, none],
    -- 6 = T (left-entry; T(Z) exits pass to raw state 18 at pos -2)
    [none, some ⟨sZ, false, some qS⟩, some ⟨sZ, false, some qS⟩, some ⟨sO, false, some qT⟩],
    -- 7 = P_1 (right-entry)
    [some ⟨sC, true, some qF⟩, some ⟨sC, true, some (qP 1)⟩, some ⟨sG, false, some qB⟩, some ⟨sO, true, some (qP 1)⟩]
  ] ++ upperPhaseRows d

/-- Count of defined transitions in a macro table. -/
def countDefined (m : TM) : Nat :=
  (m.flatMap fun row => row.filter Option.isSome).length

theorem lprssMacro_length (d : Nat) (hd : 1 ≤ d) : (lprssMacro d).length = 7 + d := by
  simp only [lprssMacro, upperPhaseRows, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range]
  omega

theorem lprssMacro_row_length (d q : Nat) (row : List (Option Act))
    (h : (lprssMacro d)[q]? = some row) : row.length = 4 := by
  unfold lprssMacro at h
  by_cases h8 : q < 8
  · rw [List.getElem?_append_left (by simp; omega)] at h
    match q, h8 with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      simp at h; subst h; rfl
  · rw [List.getElem?_append_right (by simp; omega)] at h
    simp only [upperPhaseRows, List.getElem?_map, List.length_cons, List.length_nil] at h
    cases hi : (List.range (d - 1))[q - 8]? with
    | none => simp [hi] at h
    | some idx =>
      simp [hi] at h
      subst h
      rfl

private theorem countDefined_upperPhaseRows (n : Nat) :
    countDefined ((List.range n).map fun i => phaseRow (i + 1)) = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold countDefined at ih ⊢
    rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append, ih]
    simp [phaseRow]
    omega

/-- General active core rule count for ALL `d ≥ 1`: `22 + 4d` internal rules + `T(Z)` = `23 + 4d`. -/
theorem lprssMacro_rule_count (d : Nat) (hd : 1 ≤ d) :
    countDefined (lprssMacro d) + 1 = 23 + 4 * d := by
  have hsplit : countDefined (lprssMacro d) = 26 + countDefined (upperPhaseRows d) := by
    unfold lprssMacro countDefined
    rw [List.flatMap_append, List.length_append]
    rfl
  rw [hsplit, upperPhaseRows, countDefined_upperPhaseRows]
  omega

theorem lprssMacro_rule_count_d2 : countDefined (lprssMacro 2) + 1 = 31 := by decide
theorem lprssMacro_rule_count_d3 : countDefined (lprssMacro 3) + 1 = 35 := by decide
theorem lprssMacro_rule_count_d4 : countDefined (lprssMacro 4) + 1 = 39 := by decide

/-! ## Part 2: Structural Left-Wall Invariance Directly on `lprssMacro d` -/

/-- Entry-side consistency: left-entry states `{S, B, R, T}` have `h ≥ 0`; right-entry states
`{K, A, F, P_1..P_d}` have `h ≥ 1` (since they only arrive from the left of a block). -/
def ValidHeadPos (c : C) : Prop :=
  (isLeftEntry c.q = true → 0 ≤ c.h) ∧ (isLeftEntry c.q = false → 1 ≤ c.h)

/-- Every defined transition of `lprssMacro d` preserves entry-side polarity: moving right enters a
right-entry state (`isLeftEntry q' = false`), and moving left enters a left-entry state
(`isLeftEntry q' = true`). -/
theorem lprssMacro_dir_polarity (d : Nat) (hd : 1 ≤ d) (q s w' : Nat) (right : Bool) (q' : Nat)
    (h : ((lprssMacro d)[q]?.bind fun row => row[s]?).join = some ⟨w', right, some q'⟩) :
    isLeftEntry q' = !right := by
  unfold lprssMacro at h
  by_cases h8 : q < 8
  · rw [List.getElem?_append_left (by simp; omega)] at h
    by_cases hs : s < 4
    · match q, h8, s, hs with
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
      | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
      | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _
      | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _
      | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _
      | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _
      | 7, _, 0, _ | 7, _, 1, _ | 7, _, 2, _ | 7, _, 3, _ =>
        simp [isLeftEntry, qS, qB, qR, qT, qK, qA, qF, qP] at h ⊢
        try (rcases h with ⟨_, rfl, rfl⟩; simp; try omega)
    · match q, h8 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some] at h
        have hnone : ∀ (r : List (Option Act)), r.length = 4 → r[s]? = none :=
          fun r hr => List.getElem?_eq_none (by omega)
        rw [hnone _ rfl] at h; simp at h
  · rw [List.getElem?_append_right (by simp; omega)] at h
    simp only [upperPhaseRows, List.getElem?_map, List.length_cons, List.length_nil] at h
    cases hi : (List.range (d - 1))[q - 8]? with
    | none => simp [hi] at h
    | some idx =>
      simp only [hi, Option.map_some, Option.bind_some] at h
      by_cases hs : s < 4
      · match s, hs with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          simp [phaseRow] at h
          rcases h with ⟨_, rfl, rfl⟩
          simp [isLeftEntry, qS, qB, qR, qT, qF]
          try omega
      · have hnone : (phaseRow (idx + 1))[s]? = none :=
          List.getElem?_eq_none (by simp [phaseRow]; omega)
        rw [hnone] at h; simp at h

/-- On sentinel symbol `sZ = 0`, NO left-entry state `{S, B, R, T}` ever moves left (`right = false`):
`S(Z)` and `B(Z)` bounce right, while `R(Z)` and `T(Z)` are blocked (`T(Z)` exits to `qExit` at `-2`). -/
theorem lprssMacro_left_wall_at_Z (d q w' : Nat) (right : Bool) (q' : Nat)
    (hle : isLeftEntry q = true)
    (h : ((lprssMacro d)[q]?.bind fun row => row[sZ]?).join = some ⟨w', right, some q'⟩) :
    right = true := by
  have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 6 := by
    simp [isLeftEntry, qS, qB, qR, qT] at hle
    omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp [lprssMacro, sZ] at h
  · exact h.2.1
  · exact h.2.1

/-- Inductive step invariant on `lprssMacro d`: whenever `ValidHeadPos c` and block `0` holds `Z`,
any single macro step preserves `ValidHeadPos c'` (and in particular NEVER steps left to block `-1`!). -/
theorem lprssMacro_step_preserves_validHeadPos {d : Nat} (hd : 1 ≤ d) {c c' : C}
    (hv : ValidHeadPos c) (hz : c.w[0]? = some sZ)
    (hs : step (lprssMacro d) c = some c') :
    ValidHeadPos c' ∧ 0 ≤ c'.h := by
  by_cases hneg : c.h < 0
  · simp [step, hneg] at hs
  cases he : c.w[c.h.toNat]? with
  | none => simp [step, hneg, he] at hs
  | some s =>
    simp only [step, hneg, ↓reduceIte, he] at hs
    cases hr : (lprssMacro d)[c.q]? with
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
              have hact : ((lprssMacro d)[c.q]?.bind fun r => r[s]?).join = some ⟨aw, ar, some q'⟩ := by
                simp [hr, ha]
              have hpol := lprssMacro_dir_polarity d hd c.q s aw ar q' hact
              cases ar with
              | true =>
                simp only [Bool.not_true] at hpol
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · intro h; simp [hpol] at h
                · intro _; simp; omega
                · simp; omega
              | false =>
                simp only [Bool.not_false] at hpol
                have hpos : 1 ≤ c.h := by
                  by_cases h0 : c.h = 0
                  · have hto0 : c.h.toNat = 0 := by omega
                    rw [hto0, hz] at he
                    injection he with hsZ
                    subst hsZ
                    cases hle : isLeftEntry c.q with
                    | true =>
                      have htr := lprssMacro_left_wall_at_Z d c.q aw false q' hle hact
                      cases htr
                    | false =>
                      have := hv.2 hle; omega
                  · omega
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · intro _; simp; omega
                · intro h; simp [hpol] at h
                · simp; omega

/-! ## Part 3: 2-Bit Block Encoding & Generic Lifting + `RunInBounds` Left-Wall Invariance -/

def encSym : Nat → W
  | 0 => [0, 0]
  | 1 => [0, 1]
  | 2 => [1, 0]
  | _ => [1, 1]

def encSymRev (s : Nat) : W := (encSym s).reverse

def encTape (w : W) : W := w.flatMap encSym

def encTapeRev (w : W) : W := (encTape w).reverse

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

theorem encTape_copies (s n : Nat) : encTape (copies [s] n) = copies (encSym s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [copies, encTape, List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
      List.append_nil]
    exact congrArg (encSym s ++ ·) ih

theorem encTapeRev_append (u v : W) : encTapeRev (u ++ v) = encTapeRev v ++ encTapeRev u := by
  simp [encTapeRev, encTape_append, List.reverse_append]

theorem encTapeRev_length (w : W) : (encTapeRev w).length = 2 * w.length := by
  simp [encTapeRev, encTape_length]

theorem encTapeRev_copies (s n : Nat) : encTapeRev (copies [s] n) = copies (encSymRev s) n := by
  simp [encTapeRev, encTape_copies, copies_reverse, encSymRev]

def encCfg (port : Nat → Nat × Nat) (c : C) : C :=
  ⟨(port c.q).1, 2 * c.h + ((port c.q).2 : Int), encTape c.w⟩

def encCfgMirrored (port : Nat → Nat × Nat) (c : C) : C :=
  ⟨(port c.q).1, (2 * (c.w.length : Int) - 1) - (2 * c.h + ((port c.q).2 : Int)), encTapeRev c.w⟩

/-- Direct core bisimulation: binary TM `bm` faithfully simulates all `22 + 4d` internal rules of
`lprssMacro d` on 2-cell blocks (staying strictly inside `[0, 1]`), PLUS the `(23 + 4d)`-th rule
`T(Z)` exiting block `0 = [0, 0]` to `qExit` at cell `0` (physical `pos = -2`). -/
def SimulatesLPrSS (d : Nat) (bm : TM) (port : Nat → Nat × Nat) (qExit : Nat) : Prop :=
  (∀ q s w' right q',
    ((lprssMacro d)[q]?.bind fun row => row[s]?).join = some ⟨w', right, some q'⟩ →
    ∃ k, Path bm k
      ⟨(port q).1, ((port q).2 : Int), encSym s⟩
      ⟨(port q').1, (if right then (2 : Int) else (-2 : Int)) + ((port q').2 : Int), encSym w'⟩)
  ∧ Path bm 1 ⟨(port qT).1, 1, [0, 0]⟩ ⟨qExit, 0, [0, 0]⟩

/-- Mirrored core bisimulation: binary TM `bm` faithfully simulates all `22 + 4d` internal rules of
`lprssMacro d` in reverse on 2-cell blocks `encSymRev s`, PLUS mirrored `T(Z)` exiting block
`0 = [0, 0]` to `qExit` at cell `1` (logical `pos = -2`). -/
def SimulatesLPrSSMirrored (d : Nat) (bm : TM) (port : Nat → Nat × Nat) (qExit : Nat) : Prop :=
  (∀ q s w' right q',
    ((lprssMacro d)[q]?.bind fun row => row[s]?).join = some ⟨w', right, some q'⟩ →
    ∃ k, Path bm k
      ⟨(port q).1, (1 - (port q).2 : Int), encSymRev s⟩
      ⟨(port q').1, (if right then (-2 : Int) else (2 : Int)) + (1 - (port q').2 : Int), encSymRev w'⟩)
  ∧ Path bm 1 ⟨(port qT).1, 0, [0, 0]⟩ ⟨qExit, 1, [0, 0]⟩

/-! ### Decidable Core Simulation Checkers & Kernel Soundness Proofs -/

def checkRuleDirect (bm : TM) (port : Nat → Nat × Nat) (q s w' : Nat) (right : Bool) (q' : Nat) : Bool :=
  (List.range 6).any fun k =>
    run bm k ⟨(port q).1, ((port q).2 : Int), encSym s⟩ ==
      some ⟨(port q').1, (if right then (2 : Int) else (-2 : Int)) + ((port q').2 : Int), encSym w'⟩

def checkSimulatesDirect (d : Nat) (bm : TM) (port : Nat → Nat × Nat) (qExit : Nat) : Bool :=
  let m := lprssMacro d
  (List.range m.length).all (fun q =>
    (List.range 4).all (fun s =>
      match (m[q]?.bind fun row => row[s]?).join with
      | none => true
      | some a =>
        match a.next with
        | none => true
        | some q' => checkRuleDirect bm port q s a.write a.right q'))
  && (run bm 1 ⟨(port qT).1, 1, [0, 0]⟩ == some ⟨qExit, 0, [0, 0]⟩)

def checkRuleMirrored (bm : TM) (port : Nat → Nat × Nat) (q s w' : Nat) (right : Bool) (q' : Nat) : Bool :=
  (List.range 6).any fun k =>
    run bm k ⟨(port q).1, (1 - (port q).2 : Int), encSymRev s⟩ ==
      some ⟨(port q').1, (if right then (-2 : Int) else (2 : Int)) + (1 - (port q').2 : Int), encSymRev w'⟩

def checkSimulatesMirrored (d : Nat) (bm : TM) (port : Nat → Nat × Nat) (qExit : Nat) : Bool :=
  let m := lprssMacro d
  (List.range m.length).all (fun q =>
    (List.range 4).all (fun s =>
      match (m[q]?.bind fun row => row[s]?).join with
      | none => true
      | some a =>
        match a.next with
        | none => true
        | some q' => checkRuleMirrored bm port q s a.write a.right q'))
  && (run bm 1 ⟨(port qT).1, 0, [0, 0]⟩ == some ⟨qExit, 1, [0, 0]⟩)

theorem checkSimulatesDirect_sound {d : Nat} {bm : TM} {port : Nat → Nat × Nat} {qExit : Nat}
    (h : checkSimulatesDirect d bm port qExit = true) :
    SimulatesLPrSS d bm port qExit := by
  unfold checkSimulatesDirect at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rcases h with ⟨hAll, hTZ⟩
  refine ⟨?_, hTZ⟩
  intro q s w' right q' hact
  cases hq : (lprssMacro d)[q]? with
  | none => simp [hq] at hact
  | some row =>
    have hq_lt : q < (lprssMacro d).length := (List.getElem?_eq_some_iff.mp hq).choose
    have hrlen : row.length = 4 := lprssMacro_row_length d q row hq
    cases hs : row[s]? with
    | none => simp [hq, hs] at hact
    | some oact =>
      have hs_lt : s < 4 := by
        have := (List.getElem?_eq_some_iff.mp hs).choose
        omega
      have hchk := hAll q hq_lt s hs_lt
      rw [hact] at hchk
      unfold checkRuleDirect at hchk
      simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hchk
      rcases hchk with ⟨k, _, hk⟩
      exact ⟨k, hk⟩

theorem checkSimulatesMirrored_sound {d : Nat} {bm : TM} {port : Nat → Nat × Nat} {qExit : Nat}
    (h : checkSimulatesMirrored d bm port qExit = true) :
    SimulatesLPrSSMirrored d bm port qExit := by
  unfold checkSimulatesMirrored at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rcases h with ⟨hAll, hTZ⟩
  refine ⟨?_, hTZ⟩
  intro q s w' right q' hact
  cases hq : (lprssMacro d)[q]? with
  | none => simp [hq] at hact
  | some row =>
    have hq_lt : q < (lprssMacro d).length := (List.getElem?_eq_some_iff.mp hq).choose
    have hrlen : row.length = 4 := lprssMacro_row_length d q row hq
    cases hs : row[s]? with
    | none => simp [hq, hs] at hact
    | some oact =>
      have hs_lt : s < 4 := by
        have := (List.getElem?_eq_some_iff.mp hs).choose
        omega
      have hchk := hAll q hq_lt s hs_lt
      rw [hact] at hchk
      unfold checkRuleMirrored at hchk
      simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hchk
      rcases hchk with ⟨k, _, hk⟩
      exact ⟨k, hk⟩

/-! ### Global Multi-Step Lifting + `min_pos ≥ -2` Left-Wall Invariance -/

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

theorem lprss_step_sim {d : Nat} {bm : TM} {port : Nat → Nat × Nat} {qExit : Nat}
    (hsim : SimulatesLPrSS d bm port qExit)
    {c c' : C} (hs : step (lprssMacro d) c = some c') :
    ∃ k, Path bm k (encCfg port c) (encCfg port c') := by
  by_cases hneg : c.h < 0
  · simp [step, hneg] at hs
  cases he : c.w[c.h.toNat]? with
  | none => simp [step, hneg, he] at hs
  | some s =>
    have hlt : c.h.toNat < c.w.length := (List.getElem?_eq_some_iff.mp he).choose
    have hget : c.w[c.h.toNat] = s := (List.getElem?_eq_some_iff.mp he).choose_spec
    simp only [step, hneg, ↓reduceIte, he] at hs
    cases hr : (lprssMacro d)[c.q]? with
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
              have hact : ((lprssMacro d)[c.q]?.bind fun r => r[s]?).join =
                  some ⟨aw, ar, some q'⟩ := by
                simp [hr, ha]
              obtain ⟨k, hpath⟩ := hsim.1 c.q s aw ar q' hact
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

/-- Multi-step direct core lifting (unframed on `encTape c.w`, hence strictly `0 ≤ pos < 2 * c.w.length`). -/
theorem lprss_path_sim {d : Nat} {bm : TM} {port : Nat → Nat × Nat} {qExit : Nat}
    (hsim : SimulatesLPrSS d bm port qExit)
    {n : Nat} {c c' : C} (hp : Path (lprssMacro d) n c c') :
    ∃ k, Path bm k (encCfg port c) (encCfg port c') := by
  induction n generalizing c with
  | zero =>
    simp [Path, run] at hp
    subst c'
    exact ⟨0, rfl⟩
  | succ n ih =>
    cases hs : step (lprssMacro d) c with
    | none => simp [Path, run, hs] at hp
    | some v =>
      obtain ⟨k1, hk1⟩ := lprss_step_sim hsim hs
      obtain ⟨k2, hk2⟩ := ih (by simpa [Path, run, hs] using hp)
      exact ⟨k1 + k2, join hk1 hk2⟩

/-- **Global Left-Wall Invariance (Direct `F2`)**: Any sequence of `lprssMacro d` core steps on a
tape starting with sentinel block `0 = (-2, -1)` lifts to `bm` on ANY arbitrary left prefix `L`
(at `pos ≤ -3`) and right suffix `R`, keeping EVERY binary tape access strictly at `h ≥ L.length`
(logical `pos ≥ -2`) and leaving `L` 100% untouched! -/
theorem lprss_path_sim_left_wall {d : Nat} {bm : TM} {port : Nat → Nat × Nat} {qExit : Nat}
    (hsim : SimulatesLPrSS d bm port qExit)
    {n : Nat} {c c' : C} (hp : Path (lprssMacro d) n c c') (L R : W) :
    ∃ k, Path bm k (frame L R (encCfg port c)) (frame L R (encCfg port c')) ∧
      RunInBounds bm (L.length : Int) ((L.length + 2 * c.w.length : Nat) : Int) k
        (frame L R (encCfg port c)) (frame L R (encCfg port c')) := by
  obtain ⟨k, hbin⟩ := lprss_path_sim hsim hp
  have hrb := framed_runInBounds hbin L R
  rw [show (encCfg port c).w.length = 2 * c.w.length from encTape_length c.w] at hrb
  exact ⟨k, framed hbin L R, hrb⟩

/-- Full direct core pass + `T(Z)` exit into `qExit` at sentinel cell `0` (physical `pos = -2`),
staying strictly at `h ≥ L.length` (`min_pos ≥ -2`) with arbitrary `L` untouched! -/
theorem lprss_path_sim_exit_left_wall {d : Nat} {bm : TM} {port : Nat → Nat × Nat} {qExit : Nat}
    (hsim : SimulatesLPrSS d bm port qExit)
    (hportT : (port qT).2 = 1)
    {n : Nat} {c : C} {rest : W}
    (hp : Path (lprssMacro d) n c ⟨qT, 0, sZ :: rest⟩) (L R : W) :
    ∃ k, Path bm (k + 1)
        (frame L R (encCfg port c))
        (frame L R ⟨qExit, 0, [0, 0] ++ encTape rest⟩) ∧
      RunInBounds bm (L.length : Int) ((L.length + 2 * c.w.length : Nat) : Int) (k + 1)
        (frame L R (encCfg port c))
        (frame L R ⟨qExit, 0, [0, 0] ++ encTape rest⟩) := by
  obtain ⟨k, hbin⟩ := lprss_path_sim hsim hp
  have hexit : Path bm 1 (encCfg port ⟨qT, 0, sZ :: rest⟩) ⟨qExit, 0, [0, 0] ++ encTape rest⟩ := by
    have hfr := framed hsim.2 [] (encTape rest)
    simpa [encCfg, encTape, encSym, sZ, hportT, frame] using hfr
  have htot := join hbin hexit
  have hrb := framed_runInBounds htot L R
  rw [show (encCfg port c).w.length = 2 * c.w.length from encTape_length c.w] at hrb
  exact ⟨k, framed htot L R, hrb⟩

theorem lprss_step_sim_mirrored {d : Nat} {bm : TM} {port : Nat → Nat × Nat} {qExit : Nat}
    (hsim : SimulatesLPrSSMirrored d bm port qExit)
    {c c' : C} (hs : step (lprssMacro d) c = some c') :
    ∃ k, Path bm k (encCfgMirrored port c) (encCfgMirrored port c') := by
  by_cases hneg : c.h < 0
  · simp [step, hneg] at hs
  cases he : c.w[c.h.toNat]? with
  | none => simp [step, hneg, he] at hs
  | some s =>
    have hlt : c.h.toNat < c.w.length := (List.getElem?_eq_some_iff.mp he).choose
    have hget : c.w[c.h.toNat] = s := (List.getElem?_eq_some_iff.mp he).choose_spec
    simp only [step, hneg, ↓reduceIte, he] at hs
    cases hr : (lprssMacro d)[c.q]? with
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
              have hact : ((lprssMacro d)[c.q]?.bind fun r => r[s]?).join =
                  some ⟨aw, ar, some q'⟩ := by
                simp [hr, ha]
              obtain ⟨k, hpath⟩ := hsim.1 c.q s aw ar q' hact
              refine ⟨k, ?_⟩
              have hfr := framed hpath (encTapeRev (c.w.drop (c.h.toNat + 1))) (encTapeRev (c.w.take c.h.toNat))
              have hsplit0 : c.w = c.w.take c.h.toNat ++ [s] ++ c.w.drop (c.h.toNat + 1) := by
                rw [← hget]; exact list_split_at c.w c.h.toNat hlt
              have hsplit : encTapeRev c.w =
                  encTapeRev (c.w.drop (c.h.toNat + 1)) ++ (encSymRev s ++ encTapeRev (c.w.take c.h.toNat)) := by
                have h := congrArg encTapeRev hsplit0
                simpa [encTapeRev_append, encTapeRev, encTape, encSymRev, List.append_assoc] using h
              have hset : encTapeRev (c.w.set c.h.toNat aw) =
                  encTapeRev (c.w.drop (c.h.toNat + 1)) ++ (encSymRev aw ++ encTapeRev (c.w.take c.h.toNat)) := by
                rw [list_set_split c.w c.h.toNat aw hlt]
                simp [encTapeRev, encTape, encSymRev, List.append_assoc]
              have hlen : (encTapeRev (c.w.drop (c.h.toNat + 1))).length = 2 * (c.w.length - (c.h.toNat + 1)) := by
                rw [encTapeRev_length, List.length_drop]
              have hsetlen : (c.w.set c.h.toNat aw).length = c.w.length := List.length_set
              have hpos1 : ((encTapeRev (c.w.drop (c.h.toNat + 1))).length : Int) + (1 - ((port c.q).2 : Int)) =
                  (2 * (c.w.length : Int) - 1) - (2 * c.h + ((port c.q).2 : Int)) := by
                rw [hlen]; omega
              have hpos2 : ((encTapeRev (c.w.drop (c.h.toNat + 1))).length : Int) +
                  ((if ar then (-2 : Int) else 2) + (1 - ((port q').2 : Int))) =
                  (2 * ((c.w.set c.h.toNat aw).length : Int) - 1) -
                    (2 * (c.h + if ar then 1 else -1) + ((port q').2 : Int)) := by
                rw [hlen, hsetlen]; cases ar <;> simp <;> omega
              simpa [encCfgMirrored, frame, hsplit, hset, hpos1, hpos2] using hfr

theorem lprss_path_sim_mirrored {d : Nat} {bm : TM} {port : Nat → Nat × Nat} {qExit : Nat}
    (hsim : SimulatesLPrSSMirrored d bm port qExit)
    {n : Nat} {c c' : C} (hp : Path (lprssMacro d) n c c') :
    ∃ k, Path bm k (encCfgMirrored port c) (encCfgMirrored port c') := by
  induction n generalizing c with
  | zero =>
    simp [Path, run] at hp
    subst c'
    exact ⟨0, rfl⟩
  | succ n ih =>
    cases hs : step (lprssMacro d) c with
    | none => simp [Path, run, hs] at hp
    | some v =>
      obtain ⟨k1, hk1⟩ := lprss_step_sim_mirrored hsim hs
      obtain ⟨k2, hk2⟩ := ih (by simpa [Path, run, hs] using hp)
      exact ⟨k1 + k2, join hk1 hk2⟩

/-- **Global Left-Wall Invariance (Mirrored `F4`)**: In mirrored coordinates, logical left prefix `L`
(at logical `pos ≤ -3`) sits in the RIGHT frame after mirrored sentinel block `0`. Every binary
step stays strictly at `< R.length + 2 * c.w.length` (logical `pos ≥ -2`), leaving `L` 100% untouched! -/
theorem lprss_path_sim_mirrored_left_wall {d : Nat} {bm : TM} {port : Nat → Nat × Nat} {qExit : Nat}
    (hsim : SimulatesLPrSSMirrored d bm port qExit)
    {n : Nat} {c c' : C} (hp : Path (lprssMacro d) n c c') (R L : W) :
    ∃ k, Path bm k (frame R L (encCfgMirrored port c)) (frame R L (encCfgMirrored port c')) ∧
      RunInBounds bm (R.length : Int) ((R.length + 2 * c.w.length : Nat) : Int) k
        (frame R L (encCfgMirrored port c)) (frame R L (encCfgMirrored port c')) := by
  obtain ⟨k, hbin⟩ := lprss_path_sim_mirrored hsim hp
  have hrb := framed_runInBounds hbin R L
  rw [show (encCfgMirrored port c).w.length = 2 * c.w.length from encTapeRev_length c.w] at hrb
  exact ⟨k, framed hbin R L, hrb⟩

/-- Full mirrored core pass + `T(Z)` exit into `qExit` at mirrored sentinel cell `1`
(logical `pos = -2`), staying strictly at logical `pos ≥ -2` with arbitrary `L` untouched! -/
theorem lprss_path_sim_mirrored_exit_left_wall {d : Nat} {bm : TM} {port : Nat → Nat × Nat} {qExit : Nat}
    (hsim : SimulatesLPrSSMirrored d bm port qExit)
    (hportT : (port qT).2 = 1)
    {n : Nat} {c : C} {rest : W}
    (hp : Path (lprssMacro d) n c ⟨qT, 0, sZ :: rest⟩) (R L : W) :
    ∃ k, Path bm (k + 1)
        (frame R L (encCfgMirrored port c))
        (frame R L ⟨qExit, (2 * rest.length + 1 : Int), encTapeRev rest ++ [0, 0]⟩) ∧
      RunInBounds bm (R.length : Int) ((R.length + 2 * c.w.length : Nat) : Int) (k + 1)
        (frame R L (encCfgMirrored port c))
        (frame R L ⟨qExit, (2 * rest.length + 1 : Int), encTapeRev rest ++ [0, 0]⟩) := by
  obtain ⟨k, hbin⟩ := lprss_path_sim_mirrored hsim hp
  have hexit : Path bm 1 (encCfgMirrored port ⟨qT, 0, sZ :: rest⟩)
      ⟨qExit, (2 * rest.length + 1 : Int), encTapeRev rest ++ [0, 0]⟩ := by
    have hfr := framed hsim.2 (encTapeRev rest) []
    have hlen : (encTapeRev rest).length = 2 * rest.length := encTapeRev_length rest
    have htap : encTapeRev (sZ :: rest) = encTapeRev rest ++ [0, 0] := by
      simp [encTapeRev, encTape, encSym, sZ]
    have hpos1 : ((encTapeRev rest).length : Int) + 0 =
        (2 * ((sZ :: rest).length : Int) - 1) - (2 * 0 + ((port qT).2 : Int)) := by
      rw [hlen, hportT]; simp; omega
    have hpos2 : ((encTapeRev rest).length : Int) + 1 = (2 * rest.length + 1 : Int) := by
      rw [hlen]; omega
    simpa [encCfgMirrored, frame, htap, hpos1, hpos2] using hfr
  have htot := join hbin hexit
  have hrb := framed_runInBounds htot R L
  rw [show (encCfgMirrored port c).w.length = 2 * c.w.length from encTapeRev_length c.w] at hrb
  exact ⟨k, framed htot R L, hrb⟩

/-! ## Part 4: Generic All-`K ≥ 2` `J = 9` Self-Reflection Portal & Framed-Halt Lemmas -/

/-- Direct `J = 9` portal sweep (all `K ≥ 2`): transforms `(10)^K ++ [0, 0]` into
`(01)^{K-1} ++ [0, 0, 1, 0]` (`G^{K-1} Z O` = `(0, d, ..., (K-1)d)` at width `h = K`) in exact
`8 * K - 1` steps, staying strictly at `pos ≥ 0` (never touching sentinel or left counter!). -/
theorem f2_j9_portal {m : TM} {qJ qA qS' : Nat}
    (hpre : Path m 10 ⟨qJ, 0, [1, 0, 1, 0]⟩ ⟨qA, 4, [0, 1, 0, 1]⟩)
    (hslide : Path m 8 ⟨qA, 2, [0, 1, 1, 0]⟩ ⟨qA, 4, [0, 1, 0, 1]⟩)
    (hsuf : Path m 5 ⟨qA, 2, [0, 1, 0, 0]⟩ ⟨qS', -1, [0, 0, 1, 0]⟩)
    (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path m (8 * K - 1)
      (frame pre post ⟨qJ, 0, copies [1, 0] K ++ [0, 0]⟩)
      (frame pre post ⟨qS', (2 * K - 3 : Int), copies [0, 1] (K - 1) ++ [0, 0, 1, 0]⟩) := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 2 := ⟨K - 2, by omega⟩
  have p0 : Path m 10
      (left qJ 0 [1, 0, 1, 0] [1, 0] [0, 0] n)
      (left qA 4 [0, 1, 0, 1] [1, 0] [0, 0] n) :=
    fixedL [1, 0] [0, 0] n hpre
  have p1 : Path m (n * 8)
      (left qA 4 [0, 1, 0, 1] [1, 0] [0, 0] n)
      (right qA 2 [0, 1] [0, 1] [0, 1, 0, 0] n) := by
    simpa [left, right] using
      slideR (m := m) (k := 8) (q := qA) 2 [0, 1] [1, 0] [0, 1] [0, 1] [0, 0] n hslide
  have p2 : Path m 5
      (right qA 2 [0, 1] [0, 1] [0, 1, 0, 0] n)
      (right qS' (-1) [0, 1] [0, 1] [0, 0, 1, 0] n) :=
    fixedR [0, 1] [0, 1] n hsuf
  have hcomb : Path m (10 + n * 8 + 5)
      (left qJ 0 [1, 0, 1, 0] [1, 0] [0, 0] n)
      (right qS' (-1) [0, 1] [0, 1] [0, 0, 1, 0] n) :=
    join (join p0 p1) p2
  have hsteps : 10 + n * 8 + 5 = 8 * (n + 2) - 1 := by omega
  have hsrc : left qJ 0 [1, 0, 1, 0] [1, 0] [0, 0] n =
      ⟨qJ, 0, copies [1, 0] (n + 2) ++ [0, 0]⟩ := by
    simp [left, copies]
  have hdst : right qS' (-1) [0, 1] [0, 1] [0, 0, 1, 0] n =
      ⟨qS', (2 * (n + 2) - 3 : Int), copies [0, 1] (n + 2 - 1) ++ [0, 0, 1, 0]⟩ := by
    have hclen : (copies [0, 1] n).length = 2 * n := by
      rw [copies_length]; simp; omega
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub]
    simp only [right, copies, List.length_cons, List.length_nil, hclen, List.append_assoc]
    congr 1
    omega
  rw [hsteps, hsrc, hdst] at hcomb
  exact framed hcomb pre post

/-- Direct `F2` Visit-1 reflection law (all `K ≥ 2`, exact `8 * K + 3` steps):
flips left counter `0 → 1` at `pos = -3` and sweeps `(10)^K` into `G^{K-1} Z O` at `qS'`. -/
theorem f2_visit1_return {m : TM} {q18 qJ qA qS' : Nat}
    (hcnt : Path m 4 ⟨q18, 1, [0, 0, 0]⟩ ⟨qJ, 3, [1, 0, 0]⟩)
    (hpre : Path m 10 ⟨qJ, 0, [1, 0, 1, 0]⟩ ⟨qA, 4, [0, 1, 0, 1]⟩)
    (hslide : Path m 8 ⟨qA, 2, [0, 1, 1, 0]⟩ ⟨qA, 4, [0, 1, 0, 1]⟩)
    (hsuf : Path m 5 ⟨qA, 2, [0, 1, 0, 0]⟩ ⟨qS', -1, [0, 0, 1, 0]⟩)
    (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path m (8 * K + 3)
      (frame pre post ⟨q18, 1, [0, 0, 0] ++ copies [1, 0] K ++ [0, 0]⟩)
      (frame pre post ⟨qS', (2 * K : Int), [1, 0, 0] ++ copies [0, 1] (K - 1) ++ [0, 0, 1, 0]⟩) := by
  have p1 : Path m 4
      (frame pre post ⟨q18, 1, [0, 0, 0] ++ copies [1, 0] K ++ [0, 0]⟩)
      (frame (pre ++ [1, 0, 0]) post ⟨qJ, 0, copies [1, 0] K ++ [0, 0]⟩) := by
    have hfr := framed hcnt pre (copies [1, 0] K ++ [0, 0] ++ post)
    have h1 : frame pre (copies [1, 0] K ++ [0, 0] ++ post) ⟨q18, 1, [0, 0, 0]⟩ =
        frame pre post ⟨q18, 1, [0, 0, 0] ++ copies [1, 0] K ++ [0, 0]⟩ := by
      simp [frame, List.append_assoc]
    have h2 : frame pre (copies [1, 0] K ++ [0, 0] ++ post) ⟨qJ, 3, [1, 0, 0]⟩ =
        frame (pre ++ [1, 0, 0]) post ⟨qJ, 0, copies [1, 0] K ++ [0, 0]⟩ := by
      simp only [frame, List.length_append, List.length_cons, List.length_nil, List.append_assoc]
      congr 1
    rwa [h1, h2] at hfr
  have p2 := f2_j9_portal hpre hslide hsuf K hK (pre ++ [1, 0, 0]) post
  have hdst : frame (pre ++ [1, 0, 0]) post ⟨qS', (2 * K - 3 : Int), copies [0, 1] (K - 1) ++ [0, 0, 1, 0]⟩ =
      frame pre post ⟨qS', (2 * K : Int), [1, 0, 0] ++ copies [0, 1] (K - 1) ++ [0, 0, 1, 0]⟩ := by
    simp only [frame, List.length_append, List.length_cons, List.length_nil, List.append_assoc]
    congr 1
    omega
  rw [hdst] at p2
  have htot := join p1 p2
  rw [show 4 + (8 * K - 1) = 8 * K + 3 by omega] at htot
  exact htot

/-- Direct `F2` Visit-2 framed halt (all `K ≥ 0`, exact `2` steps in `haltLift m`):
clears counter `1 → 0`, executes physical `0RZ` halt, leaving all `K` ones of `(10)^K` intact. -/
theorem f2_visit2_halt_all_K {m : TM} {q18 : Nat}
    (hhalt : Path (haltLift m) 2 ⟨q18, 1, [1, 0]⟩ ⟨m.length, 1, [0, 0]⟩)
    (K : Nat) (pre post : W) :
    Path (haltLift m) 2
      (frame pre post ⟨q18, 1, [1, 0, 0] ++ copies [1, 0] K⟩)
      (frame pre post ⟨m.length, 1, [0, 0, 0] ++ copies [1, 0] K⟩) := by
  have hfr := framed hhalt pre ([0] ++ copies [1, 0] K ++ post)
  simpa [frame, List.append_assoc] using hfr

/-- Mirrored `J = 9` portal sweep (all `K ≥ 2`): transforms mirrored `(10)^K ++ [0, 0]` =
`[0, 0] ++ (01)^K` into `[0, 1, 0, 0] ++ (10)^{K-1}` (mirrored `G^{K-1} Z O`) in exact
`8 * K - 1` steps, staying strictly on logical `pos ≥ 0` (never touching sentinel or counter!). -/
theorem f4_j9_portal {m : TM} {qJ qA qS' : Nat}
    (hpre : Path m 10 ⟨qJ, 3, [0, 1, 0, 1]⟩ ⟨qA, -1, [1, 0, 1, 0]⟩)
    (hslide : Path m 8 ⟨qA, 1, [0, 1, 1, 0]⟩ ⟨qA, -1, [1, 0, 1, 0]⟩)
    (hsuf : Path m 5 ⟨qA, 1, [0, 0, 1, 0]⟩ ⟨qS', 4, [0, 1, 0, 0]⟩)
    (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path m (8 * K - 1)
      (frame pre post ⟨qJ, (2 * K + 1 : Int), [0, 0] ++ copies [0, 1] K⟩)
      (frame pre post ⟨qS', 4, [0, 1, 0, 0] ++ copies [1, 0] (K - 1)⟩) := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 2 := ⟨K - 2, by omega⟩
  have p0 : Path m 10
      (right qJ 3 [0, 0] [0, 1] [0, 1, 0, 1] n)
      (right qA (-1) [0, 0] [0, 1] [1, 0, 1, 0] n) :=
    fixedR [0, 0] [0, 1] n hpre
  have p1 : Path m (n * 8)
      (right qA (-1) [0, 0] [0, 1] [1, 0, 1, 0] n)
      (left qA 1 [0, 0, 1, 0] [1, 0] [1, 0] n) := by
    have hs := slideL (m := m) (k := 8) (q := qA) (-1) [0, 0] [0, 1] [1, 0] [1, 0] [1, 0] n
      (by simpa using hslide)
    simpa [left, right] using hs
  have p2 : Path m 5
      (left qA 1 [0, 0, 1, 0] [1, 0] [1, 0] n)
      (left qS' 4 [0, 1, 0, 0] [1, 0] [1, 0] n) :=
    fixedL [1, 0] [1, 0] n hsuf
  have hcomb : Path m (10 + n * 8 + 5)
      (right qJ 3 [0, 0] [0, 1] [0, 1, 0, 1] n)
      (left qS' 4 [0, 1, 0, 0] [1, 0] [1, 0] n) :=
    join (join p0 p1) p2
  have hsteps : 10 + n * 8 + 5 = 8 * (n + 2) - 1 := by omega
  have hsrc : right qJ 3 [0, 0] [0, 1] [0, 1, 0, 1] n =
      ⟨qJ, (2 * (n + 2) + 1 : Int), [0, 0] ++ copies [0, 1] (n + 2)⟩ := by
    have hclen : (copies [0, 1] n).length = 2 * n := by
      rw [copies_length]; simp; omega
    have hcs : copies [0, 1] (n + 2) = copies [0, 1] n ++ [0, 1, 0, 1] := by
      rw [copies_snoc, copies_snoc, List.append_assoc]
      rfl
    simp only [right, List.length_cons, List.length_nil, hclen, hcs]
    congr 1
    omega
  have hdst : left qS' 4 [0, 1, 0, 0] [1, 0] [1, 0] n =
      ⟨qS', 4, [0, 1, 0, 0] ++ copies [1, 0] (n + 2 - 1)⟩ := by
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub]
    simp only [left, copies_snoc]
  rw [hsteps, hsrc, hdst] at hcomb
  exact framed hcomb pre post

/-- Mirrored `F4` reflecting visit law (all `K ≥ 2`): composes a `tCnt`-step counter increment
(`4` for V1 `00→01` & V3 `10→11`, `6` for V2 `01→10`) with the `f4_j9_portal` sweep (`8 * K - 1`
steps) for total `8 * K + (tCnt - 1)` steps! -/
theorem f4_visit_return {m : TM} {q18 qJ qA qS' tCnt : Nat} {b0 b1 b0' b1' : Nat}
    (hcnt : Path m tCnt ⟨q18, 1, [0, 0, b0, b1]⟩ ⟨qJ, -1, [0, 0, b0', b1']⟩)
    (hpre : Path m 10 ⟨qJ, 3, [0, 1, 0, 1]⟩ ⟨qA, -1, [1, 0, 1, 0]⟩)
    (hslide : Path m 8 ⟨qA, 1, [0, 1, 1, 0]⟩ ⟨qA, -1, [1, 0, 1, 0]⟩)
    (hsuf : Path m 5 ⟨qA, 1, [0, 0, 1, 0]⟩ ⟨qS', 4, [0, 1, 0, 0]⟩)
    (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path m (tCnt + (8 * K - 1))
      (frame pre post ⟨q18, (2 * K + 3 : Int), [0, 0] ++ copies [0, 1] K ++ [0, 0, b0, b1]⟩)
      (frame pre post ⟨qS', 4, [0, 1, 0, 0] ++ copies [1, 0] (K - 1) ++ [0, 0, b0', b1']⟩) := by
  have hclen : (copies [0, 1] K).length = 2 * K := by
    rw [copies_length]; simp; omega
  have p1 : Path m tCnt
      (frame pre post ⟨q18, (2 * K + 3 : Int), [0, 0] ++ copies [0, 1] K ++ [0, 0, b0, b1]⟩)
      (frame pre ([0, 0, b0', b1'] ++ post) ⟨qJ, (2 * K + 1 : Int), [0, 0] ++ copies [0, 1] K⟩) := by
    have hfr := framed hcnt (pre ++ [0, 0] ++ copies [0, 1] K) post
    have h1 : frame (pre ++ [0, 0] ++ copies [0, 1] K) post ⟨q18, 1, [0, 0, b0, b1]⟩ =
        frame pre post ⟨q18, (2 * K + 3 : Int), [0, 0] ++ copies [0, 1] K ++ [0, 0, b0, b1]⟩ := by
      simp only [frame, List.length_append, List.length_cons, List.length_nil, hclen, List.append_assoc]
      congr 1; omega
    have h2 : frame (pre ++ [0, 0] ++ copies [0, 1] K) post ⟨qJ, -1, [0, 0, b0', b1']⟩ =
        frame pre ([0, 0, b0', b1'] ++ post) ⟨qJ, (2 * K + 1 : Int), [0, 0] ++ copies [0, 1] K⟩ := by
      simp only [frame, List.length_append, List.length_cons, List.length_nil, hclen, List.append_assoc]
      congr 1; omega
    rwa [h1, h2] at hfr
  have p2 := f4_j9_portal hpre hslide hsuf K hK pre ([0, 0, b0', b1'] ++ post)
  have hdst : frame pre ([0, 0, b0', b1'] ++ post) ⟨qS', 4, [0, 1, 0, 0] ++ copies [1, 0] (K - 1)⟩ =
      frame pre post ⟨qS', 4, [0, 1, 0, 0] ++ copies [1, 0] (K - 1) ++ [0, 0, b0', b1']⟩ := by
    simp only [frame, List.append_assoc]
  rw [hdst] at p2
  exact join p1 p2

/-- Mirrored `F4` Visit-4 framed halt (all `K ≥ 0`, exact `3` steps in `haltLift m`):
clears counter `11 → 00`, executes physical `0LZ` halt, leaving all `K` ones of `(01)^K` intact. -/
theorem f4_visit4_halt_all_K {m : TM} {q18 : Nat}
    (hhalt : Path (haltLift m) 3 ⟨q18, 0, [0, 1, 1]⟩ ⟨m.length, 1, [0, 0, 0]⟩)
    (K : Nat) (pre post : W) :
    Path (haltLift m) 3
      (frame pre post ⟨q18, (2 * K + 1 : Int), copies [0, 1] K ++ [0, 0, 1, 1]⟩)
      (frame pre post ⟨m.length, (2 * K + 2 : Int), copies [0, 1] K ++ [0, 0, 0, 0]⟩) := by
  have hclen : (copies [0, 1] K).length = 2 * K := by
    rw [copies_length]; simp; omega
  have hfr := framed hhalt (pre ++ copies [0, 1] K ++ [0]) post
  have h1 : frame (pre ++ copies [0, 1] K ++ [0]) post ⟨q18, 0, [0, 1, 1]⟩ =
      frame pre post ⟨q18, (2 * K + 1 : Int), copies [0, 1] K ++ [0, 0, 1, 1]⟩ := by
    simp only [frame, List.length_append, List.length_cons, List.length_nil, hclen, List.append_assoc]
    congr 1
  have h2 : frame (pre ++ copies [0, 1] K ++ [0]) post ⟨m.length, 1, [0, 0, 0]⟩ =
      frame pre post ⟨m.length, (2 * K + 2 : Int), copies [0, 1] K ++ [0, 0, 0, 0]⟩ := by
    simp only [frame, List.length_append, List.length_cons, List.length_nil, hclen, List.append_assoc]
    congr 1
  rwa [h1, h2] at hfr

/-- Exact macro-encoding bridge for direct `F2` Visit-1 output (`G^{K-1} Z O` = `(0, d, ..., (K-1)d)`
at width `h = K`, framed with counter bit `1` at `pos = -3`). -/
theorem f2_next_pass_encCfg (port : Nat → Nat × Nat) {qS' : Nat} (hpS : port qS = (qS', 1))
    (K : Nat) (hK : 1 ≤ K) (pre post : W) :
    frame pre post ⟨qS', (2 * K : Int), [1, 0, 0] ++ copies [0, 1] (K - 1) ++ [0, 0, 1, 0]⟩ =
      frame (pre ++ [1]) post
        (encCfg port ⟨qS, ((K - 1 : Nat) : Int), [sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]⟩) := by
  have ht : encTape ([sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]) =
      [0, 0] ++ copies [0, 1] (K - 1) ++ [0, 0, 1, 0] := by
    rw [encTape_append, encTape_append, encTape_copies]
    rfl
  simp only [frame, encCfg, hpS, ht]
  simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc]
  congr 1
  omega

/-- Exact macro-encoding bridge for mirrored `F4` Visit-1/2/3 output (`G^{K-1} Z O` =
`(0, d, ..., (K-1)d)` at width `h = K`, framed with mirrored counter `[b0', b1']` on the right). -/
theorem f4_next_pass_encCfgMirrored (port : Nat → Nat × Nat) {qS' : Nat} (hpS : port qS = (qS', 1))
    (b0' b1' : Nat) (K : Nat) (hK : 1 ≤ K) (pre post : W) :
    frame pre post ⟨qS', 4, [0, 1, 0, 0] ++ copies [1, 0] (K - 1) ++ [0, 0, b0', b1']⟩ =
      frame pre ([b0', b1'] ++ post)
        (encCfgMirrored port ⟨qS, ((K - 1 : Nat) : Int), [sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]⟩) := by
  have ht : encTapeRev ([sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]) =
      [0, 1, 0, 0] ++ copies [1, 0] (K - 1) ++ [0, 0] := by
    rw [encTapeRev_append, encTapeRev_append, encTapeRev_copies]
    rfl
  have hlen : ([sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]).length = K + 2 := by
    have hcl : (copies [sG] (K - 1)).length = K - 1 := by
      rw [copies_length]; simp
    simp only [List.length_append, List.length_cons, List.length_nil, hcl]
    omega
  simp only [frame, encCfgMirrored, hpS, ht, hlen]
  simp only [List.append_assoc]
  congr 1
  omega

/-! ## Part 5: Concrete Macro Pass 1 of `d = 2` (`[0, 2]` at `h = 4` → `T(Z)` with `O^19`, `h₁ = 18`) -/

/-- Exact 633-macro-step Pass 1 of `lprssMacro 2` (all 14 LPrSS rounds from `[0, 2]` at `h = 4`,
i.e. `Z O Z O O O`, to `T` at block `0 = Z` with `O^19`, proving exact `h₁ = 18`). -/
theorem pass1_d2_macro :
    Path (lprssMacro 2) 633
      ⟨qS, 1, [0, 2, 0, 2, 2, 2] ++ List.replicate 14 0⟩
      ⟨qT, 0, sZ :: copies [sO] 19⟩ := by
  decide

/-! ## Part 6: Exact Ones-Count (`Σ = K = h_final + 1`) on Halted Tape -/

def countOnes (w : W) : Nat := (w.filter (· == 1)).length

theorem countOnes_append (u v : W) : countOnes (u ++ v) = countOnes u + countOnes v := by
  simp [countOnes, List.filter_append]

theorem countOnes_copies (a : W) (n : Nat) : countOnes (copies a n) = n * countOnes a := by
  induction n with
  | zero => simp [copies, countOnes]
  | succ n ih =>
    rw [copies, countOnes_append, ih, Nat.succ_mul, Nat.add_comm]

/-- Exact ones count at physical halt for all `F2` (`19 + 3d`) champions: `Σ = K = h_final + 1`. -/
theorem countOnes_f2_halt (K : Nat) :
    countOnes ([0, 0, 0] ++ copies [1, 0] K) = K := by
  rw [countOnes_append, countOnes_copies]
  change 0 + K * 1 = K
  omega

/-- Exact ones count at physical halt for all `F4` (`20 + 3d`) champions: `Σ = K = h_final + 1`. -/
theorem countOnes_f4_halt (K : Nat) :
    countOnes (copies [0, 1] K ++ [0, 0, 0, 0]) = K := by
  rw [countOnes_append, countOnes_copies]
  change K * 1 + 0 = K
  omega

end LPrSSMacro
