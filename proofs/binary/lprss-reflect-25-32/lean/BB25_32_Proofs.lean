import MacroReturnKernel
import LPrSSMacro

open MacroReturn LPrSSMacro

/-!
# BB25_32_Proofs — Kernel-Checked Lean 4.36.0 Proofs for All 6 Blank-Tape `1RB`-TNF Champions

Independently formalizes and kernel-verifies all 6 primary LPrSS self-reflection champions
directly against their exact canonical `1RB`-TNF transition strings:
- Family 1 (`19 + 3d`, 2-pass `0 → 1 → Z`, direct): `LPRSS25_F2` (`d=2`), `LPRSS28_F2` (`d=3`),
  `LPRSS31_F2` (`d=4`)
- Family 2 (`20 + 3d`, 4-pass 2-bit counter `00 → 01 → 10 → 11 → Z`, mirrored): `LPRSS26_F4`
  (`d=2`), `LPRSS29_F4` (`d=3`), `LPRSS32_F4` (`d=4`)

Every theorem compiles under Lean 4.36.0 with `-DwarningAsError=true`, ZERO `sorry`,
ZERO `native_decide`, and ZERO custom axioms.

Original Lean 4 formalization © 2026 maxilism (CC BY 4.0).
The underlying `18 + 3d` LPrSS macro-core architecture originates from hzyhhzy's `bb24-27-30`
machines (github.com/hzyhhzy/busy-beaver-results); see SOURCES.md.
-/

namespace BB25_32_Proofs

set_option maxRecDepth 64000

/-! ===========================================================================
    SECTION 1: FAMILY 1 (`19 + 3d`, 2-pass, direct): `LPRSS25_F2`, `LPRSS28_F2`, `LPRSS31_F2`
    =========================================================================== -/

/-! ### Champion 1: `LPRSS25_F2` (`BB(25)`, `d = 2`, 2-pass, direct) -/

def lprss25_f2_str : String :=
  "1RB1LH_0RC1RI_0RD0RU_1LE0RN_1LF1LS_1LG0RJ_1LQ0LH_1LA1LG_0RF0RM_1RK1RF_" ++
  "1RL1RJ_0LH1RS_0LO1RN_1RM1RD_0LQ1LP_0LT0LO_1LC0LR_1RQ1LQ_1LE1LW_0LY0LQ_" ++
  "1RL1RV_1RU1RX_0RB0LS_1RJ0RV_1RW0RZ"

def lprss25_f2 : TM :=
  [[some ⟨1, true, some 1⟩, some ⟨1, false, some 7⟩], [some ⟨0, true, some 2⟩, some ⟨1, true, some 8⟩],
   [some ⟨0, true, some 3⟩, some ⟨0, true, some 20⟩], [some ⟨1, false, some 4⟩, some ⟨0, true, some 13⟩],
   [some ⟨1, false, some 5⟩, some ⟨1, false, some 18⟩], [some ⟨1, false, some 6⟩, some ⟨0, true, some 9⟩],
   [some ⟨1, false, some 16⟩, some ⟨0, false, some 7⟩], [some ⟨1, false, some 0⟩, some ⟨1, false, some 6⟩],
   [some ⟨0, true, some 5⟩, some ⟨0, true, some 12⟩], [some ⟨1, true, some 10⟩, some ⟨1, true, some 5⟩],
   [some ⟨1, true, some 11⟩, some ⟨1, true, some 9⟩], [some ⟨0, false, some 7⟩, some ⟨1, true, some 18⟩],
   [some ⟨0, false, some 14⟩, some ⟨1, true, some 13⟩], [some ⟨1, true, some 12⟩, some ⟨1, true, some 3⟩],
   [some ⟨0, false, some 16⟩, some ⟨1, false, some 15⟩], [some ⟨0, false, some 19⟩, some ⟨0, false, some 14⟩],
   [some ⟨1, false, some 2⟩, some ⟨0, false, some 17⟩], [some ⟨1, true, some 16⟩, some ⟨1, false, some 16⟩],
   [some ⟨1, false, some 4⟩, some ⟨1, false, some 22⟩], [some ⟨0, false, some 24⟩, some ⟨0, false, some 16⟩],
   [some ⟨1, true, some 11⟩, some ⟨1, true, some 21⟩], [some ⟨1, true, some 20⟩, some ⟨1, true, some 23⟩],
   [some ⟨0, true, some 1⟩, some ⟨0, false, some 18⟩], [some ⟨1, true, some 9⟩, some ⟨0, true, some 21⟩],
   [some ⟨1, true, some 22⟩, some ⟨0, true, none⟩]]

abbrev lprss25_f2_halt := haltLift lprss25_f2

def ports25_f2 : Nat → Nat × Nat
  | 0 => (16, 1)  -- S
  | 1 => (7, 1)   -- B
  | 2 => (18, 1)  -- R
  | 3 => (8, 0)   -- K
  | 4 => (13, 0)  -- A
  | 5 => (11, 0)  -- F
  | 6 => (15, 1)  -- T
  | 7 => (9, 0)   -- P_1
  | _ => (21, 0)  -- P_2

theorem lprss25_f2_parsed : parseTM lprss25_f2_str = some lprss25_f2 := by decide

theorem lprss25_f2_well_formed :
    lprss25_f2.length = 25 ∧ wellFormedBinaryTM lprss25_f2 = true ∧
    startsWith1RB lprss25_f2 = true ∧ countHalts lprss25_f2 = 1 ∧
    haltSlots lprss25_f2 = [(24, 1, 0, true)] := by decide

theorem lprss25_f2_sim_core : SimulatesLPrSS 2 lprss25_f2 ports25_f2 19 :=
  checkSimulatesDirect_sound (by decide)

theorem lprss25_f2_left_wall_invariant {n : Nat} {c c' : C}
    (hp : Path (lprssMacro 2) n c c') (L R : W) :
    ∃ k, Path lprss25_f2 k (frame L R (encCfg ports25_f2 c)) (frame L R (encCfg ports25_f2 c')) ∧
      RunInBounds lprss25_f2 (L.length : Int) ((L.length + 2 * c.w.length : Nat) : Int) k
        (frame L R (encCfg ports25_f2 c)) (frame L R (encCfg ports25_f2 c')) :=
  lprss_path_sim_left_wall lprss25_f2_sim_core hp L R

theorem lprss25_f2_pass_exit_left_wall {n : Nat} {c : C} {rest : W}
    (hp : Path (lprssMacro 2) n c ⟨qT, 0, sZ :: rest⟩) (L R : W) :
    ∃ k, Path lprss25_f2 (k + 1)
        (frame L R (encCfg ports25_f2 c))
        (frame L R ⟨19, 0, [0, 0] ++ encTape rest⟩) ∧
      RunInBounds lprss25_f2 (L.length : Int) ((L.length + 2 * c.w.length : Nat) : Int) (k + 1)
        (frame L R (encCfg ports25_f2 c))
        (frame L R ⟨19, 0, [0, 0] ++ encTape rest⟩) :=
  lprss_path_sim_exit_left_wall lprss25_f2_sim_core rfl hp L R

/-- Spotless 91-step blank-tape `0^∞` boot of `LPRSS25_F2` into `(0, 2, 4, 6, 8, 10)` at `h = 8`
with counter `0` at `pos = -3` (`pre = pre' ++ [0]`) and ZERO stray marks! -/
theorem lprss25_f2_boot (pre post : W) :
    Path lprss25_f2 91
      (frame pre post ⟨0, 12, List.replicate 20 0⟩)
      (frame pre post (encCfg ports25_f2 ⟨qS, 5, [sZ, sO, sO, sO, sO, sO, sZ, sO, sO, sO]⟩)) :=
  framed (by decide) pre post

theorem lprss25_f2_j9_portal (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss25_f2 (8 * K - 1)
      (frame pre post ⟨2, 0, copies [1, 0] K ++ [0, 0]⟩)
      (frame pre post ⟨16, (2 * K - 3 : Int), copies [0, 1] (K - 1) ++ [0, 0, 1, 0]⟩) :=
  f2_j9_portal (qA := 13) (by decide) (by decide) (by decide) K hK pre post

/-- All-`K ≥ 2` Visit-1 reflection law on `LPRSS25_F2` (`8 * K + 3` steps): flips counter `0 → 1`
and enters Pass 2 on `G^{K-1} Z O` = `(0, 2, 4, ..., 2(K-1))` at width `h = K`! -/
theorem lprss25_f2_visit1_return (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss25_f2 (8 * K + 3)
      (frame pre post ⟨19, 1, [0, 0, 0] ++ copies [1, 0] K ++ [0, 0]⟩)
      (frame (pre ++ [1]) post
        (encCfg ports25_f2 ⟨qS, ((K - 1 : Nat) : Int), [sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]⟩)) := by
  rw [← f2_next_pass_encCfg ports25_f2 rfl K (by omega) pre post]
  exact f2_visit1_return (qJ := 2) (qA := 13) (by decide) (by decide) (by decide) (by decide) K hK pre post

/-- All-`K ≥ 0` Visit-2 framed halt on `LPRSS25_F2` (exact `2` steps via `haltLift`, physical `0RZ`,
leaving all `K` ones of `(10)^K` intact!). -/
theorem lprss25_f2_visit2_halt (K : Nat) (pre post : W) :
    Path lprss25_f2_halt 2
      (frame pre post ⟨19, 1, [1, 0, 0] ++ copies [1, 0] K⟩)
      (frame pre post ⟨lprss25_f2.length, 1, [0, 0, 0] ++ copies [1, 0] K⟩) :=
  f2_visit2_halt_all_K (by decide) K pre post

/-! ### Champion 2: `LPRSS28_F2` (`BB(28)`, `d = 3`, 2-pass, direct) -/

def lprss28_f2_str : String :=
  "1RB1LH_0RC1RI_0RD0RU_1LE0RN_1LF1LS_1LG0RJ_1LQ0LH_1LA1LG_0RF0RM_1RK1RF_" ++
  "1RL1RJ_0LH1RS_0LO1RN_1RM1RD_0LQ1LP_0LT0LO_1LC0LR_1RQ1LQ_1LE1LW_0Lc0LQ_" ++
  "1RL1RV_1RU1RX_0RB0LS_1RY0RV_1Ra1Rb_1RL1RY_1RJ0RY_1RW0RZ"

def lprss28_f2 : TM :=
  [[some ⟨1, true, some 1⟩, some ⟨1, false, some 7⟩], [some ⟨0, true, some 2⟩, some ⟨1, true, some 8⟩],
   [some ⟨0, true, some 3⟩, some ⟨0, true, some 20⟩], [some ⟨1, false, some 4⟩, some ⟨0, true, some 13⟩],
   [some ⟨1, false, some 5⟩, some ⟨1, false, some 18⟩], [some ⟨1, false, some 6⟩, some ⟨0, true, some 9⟩],
   [some ⟨1, false, some 16⟩, some ⟨0, false, some 7⟩], [some ⟨1, false, some 0⟩, some ⟨1, false, some 6⟩],
   [some ⟨0, true, some 5⟩, some ⟨0, true, some 12⟩], [some ⟨1, true, some 10⟩, some ⟨1, true, some 5⟩],
   [some ⟨1, true, some 11⟩, some ⟨1, true, some 9⟩], [some ⟨0, false, some 7⟩, some ⟨1, true, some 18⟩],
   [some ⟨0, false, some 14⟩, some ⟨1, true, some 13⟩], [some ⟨1, true, some 12⟩, some ⟨1, true, some 3⟩],
   [some ⟨0, false, some 16⟩, some ⟨1, false, some 15⟩], [some ⟨0, false, some 19⟩, some ⟨0, false, some 14⟩],
   [some ⟨1, false, some 2⟩, some ⟨0, false, some 17⟩], [some ⟨1, true, some 16⟩, some ⟨1, false, some 16⟩],
   [some ⟨1, false, some 4⟩, some ⟨1, false, some 22⟩], [some ⟨0, false, some 27⟩, some ⟨0, false, some 16⟩],
   [some ⟨1, true, some 11⟩, some ⟨1, true, some 21⟩], [some ⟨1, true, some 20⟩, some ⟨1, true, some 23⟩],
   [some ⟨0, true, some 1⟩, some ⟨0, false, some 18⟩], [some ⟨1, true, some 24⟩, some ⟨0, true, some 21⟩],
   [some ⟨1, true, some 25⟩, some ⟨1, true, some 26⟩], [some ⟨1, true, some 11⟩, some ⟨1, true, some 24⟩],
   [some ⟨1, true, some 9⟩, some ⟨0, true, some 24⟩], [some ⟨1, true, some 22⟩, some ⟨0, true, none⟩]]

abbrev lprss28_f2_halt := haltLift lprss28_f2

def ports28_f2 : Nat → Nat × Nat
  | 0 => (16, 1)  -- S
  | 1 => (7, 1)   -- B
  | 2 => (18, 1)  -- R
  | 3 => (8, 0)   -- K
  | 4 => (13, 0)  -- A
  | 5 => (11, 0)  -- F
  | 6 => (15, 1)  -- T
  | 7 => (9, 0)   -- P_1
  | 8 => (24, 0)  -- P_2
  | _ => (21, 0)  -- P_3

theorem lprss28_f2_parsed : parseTM lprss28_f2_str = some lprss28_f2 := by decide

theorem lprss28_f2_well_formed :
    lprss28_f2.length = 28 ∧ wellFormedBinaryTM lprss28_f2 = true ∧
    startsWith1RB lprss28_f2 = true ∧ countHalts lprss28_f2 = 1 ∧
    haltSlots lprss28_f2 = [(27, 1, 0, true)] := by decide

theorem lprss28_f2_sim_core : SimulatesLPrSS 3 lprss28_f2 ports28_f2 19 :=
  checkSimulatesDirect_sound (by decide)

theorem lprss28_f2_left_wall_invariant {n : Nat} {c c' : C}
    (hp : Path (lprssMacro 3) n c c') (L R : W) :
    ∃ k, Path lprss28_f2 k (frame L R (encCfg ports28_f2 c)) (frame L R (encCfg ports28_f2 c')) ∧
      RunInBounds lprss28_f2 (L.length : Int) ((L.length + 2 * c.w.length : Nat) : Int) k
        (frame L R (encCfg ports28_f2 c)) (frame L R (encCfg ports28_f2 c')) :=
  lprss_path_sim_left_wall lprss28_f2_sim_core hp L R

theorem lprss28_f2_pass_exit_left_wall {n : Nat} {c : C} {rest : W}
    (hp : Path (lprssMacro 3) n c ⟨qT, 0, sZ :: rest⟩) (L R : W) :
    ∃ k, Path lprss28_f2 (k + 1)
        (frame L R (encCfg ports28_f2 c))
        (frame L R ⟨19, 0, [0, 0] ++ encTape rest⟩) ∧
      RunInBounds lprss28_f2 (L.length : Int) ((L.length + 2 * c.w.length : Nat) : Int) (k + 1)
        (frame L R (encCfg ports28_f2 c))
        (frame L R ⟨19, 0, [0, 0] ++ encTape rest⟩) :=
  lprss_path_sim_exit_left_wall lprss28_f2_sim_core rfl hp L R

theorem lprss28_f2_boot (pre post : W) :
    Path lprss28_f2 91
      (frame pre post ⟨0, 12, List.replicate 20 0⟩)
      (frame pre post (encCfg ports28_f2 ⟨qS, 5, [sZ, sO, sO, sO, sO, sO, sZ, sO, sO, sO]⟩)) :=
  framed (by decide) pre post

theorem lprss28_f2_j9_portal (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss28_f2 (8 * K - 1)
      (frame pre post ⟨2, 0, copies [1, 0] K ++ [0, 0]⟩)
      (frame pre post ⟨16, (2 * K - 3 : Int), copies [0, 1] (K - 1) ++ [0, 0, 1, 0]⟩) :=
  f2_j9_portal (qA := 13) (by decide) (by decide) (by decide) K hK pre post

theorem lprss28_f2_visit1_return (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss28_f2 (8 * K + 3)
      (frame pre post ⟨19, 1, [0, 0, 0] ++ copies [1, 0] K ++ [0, 0]⟩)
      (frame (pre ++ [1]) post
        (encCfg ports28_f2 ⟨qS, ((K - 1 : Nat) : Int), [sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]⟩)) := by
  rw [← f2_next_pass_encCfg ports28_f2 rfl K (by omega) pre post]
  exact f2_visit1_return (qJ := 2) (qA := 13) (by decide) (by decide) (by decide) (by decide) K hK pre post

theorem lprss28_f2_visit2_halt (K : Nat) (pre post : W) :
    Path lprss28_f2_halt 2
      (frame pre post ⟨19, 1, [1, 0, 0] ++ copies [1, 0] K⟩)
      (frame pre post ⟨lprss28_f2.length, 1, [0, 0, 0] ++ copies [1, 0] K⟩) :=
  f2_visit2_halt_all_K (by decide) K pre post

/-! ### Champion 3: `LPRSS31_F2` (`BB(31)`, `d = 4`, 2-pass, direct) -/

def lprss31_f2_str : String :=
  "1RB1LH_0RC1RI_0RD0RU_1LE0RN_1LF1LS_1LG0RJ_1LQ0LH_1LA1LG_0RF0RM_1RK1RF_" ++
  "1RL1RJ_0LH1RS_0LO1RN_1RM1RD_0LQ1LP_0LT0LO_1LC0LR_1RQ1LQ_1LE1LW_0Lf0LQ_" ++
  "1RL1RV_1RU1RX_0RB0LS_1RY0RV_1Ra1Rb_1RL1RY_1Rc0RY_1Rd1Re_1RL1Rc_1RJ0Rc_1RW0RZ"

def lprss31_f2 : TM :=
  [[some ⟨1, true, some 1⟩, some ⟨1, false, some 7⟩], [some ⟨0, true, some 2⟩, some ⟨1, true, some 8⟩],
   [some ⟨0, true, some 3⟩, some ⟨0, true, some 20⟩], [some ⟨1, false, some 4⟩, some ⟨0, true, some 13⟩],
   [some ⟨1, false, some 5⟩, some ⟨1, false, some 18⟩], [some ⟨1, false, some 6⟩, some ⟨0, true, some 9⟩],
   [some ⟨1, false, some 16⟩, some ⟨0, false, some 7⟩], [some ⟨1, false, some 0⟩, some ⟨1, false, some 6⟩],
   [some ⟨0, true, some 5⟩, some ⟨0, true, some 12⟩], [some ⟨1, true, some 10⟩, some ⟨1, true, some 5⟩],
   [some ⟨1, true, some 11⟩, some ⟨1, true, some 9⟩], [some ⟨0, false, some 7⟩, some ⟨1, true, some 18⟩],
   [some ⟨0, false, some 14⟩, some ⟨1, true, some 13⟩], [some ⟨1, true, some 12⟩, some ⟨1, true, some 3⟩],
   [some ⟨0, false, some 16⟩, some ⟨1, false, some 15⟩], [some ⟨0, false, some 19⟩, some ⟨0, false, some 14⟩],
   [some ⟨1, false, some 2⟩, some ⟨0, false, some 17⟩], [some ⟨1, true, some 16⟩, some ⟨1, false, some 16⟩],
   [some ⟨1, false, some 4⟩, some ⟨1, false, some 22⟩], [some ⟨0, false, some 30⟩, some ⟨0, false, some 16⟩],
   [some ⟨1, true, some 11⟩, some ⟨1, true, some 21⟩], [some ⟨1, true, some 20⟩, some ⟨1, true, some 23⟩],
   [some ⟨0, true, some 1⟩, some ⟨0, false, some 18⟩], [some ⟨1, true, some 24⟩, some ⟨0, true, some 21⟩],
   [some ⟨1, true, some 25⟩, some ⟨1, true, some 26⟩], [some ⟨1, true, some 11⟩, some ⟨1, true, some 24⟩],
   [some ⟨1, true, some 27⟩, some ⟨0, true, some 24⟩], [some ⟨1, true, some 28⟩, some ⟨1, true, some 29⟩],
   [some ⟨1, true, some 11⟩, some ⟨1, true, some 27⟩], [some ⟨1, true, some 9⟩, some ⟨0, true, some 27⟩],
   [some ⟨1, true, some 22⟩, some ⟨0, true, none⟩]]

abbrev lprss31_f2_halt := haltLift lprss31_f2

def ports31_f2 : Nat → Nat × Nat
  | 0 => (16, 1)  -- S
  | 1 => (7, 1)   -- B
  | 2 => (18, 1)  -- R
  | 3 => (8, 0)   -- K
  | 4 => (13, 0)  -- A
  | 5 => (11, 0)  -- F
  | 6 => (15, 1)  -- T
  | 7 => (9, 0)   -- P_1
  | 8 => (27, 0)  -- P_2
  | 9 => (24, 0)  -- P_3
  | _ => (21, 0)  -- P_4

theorem lprss31_f2_parsed : parseTM lprss31_f2_str = some lprss31_f2 := by decide

theorem lprss31_f2_well_formed :
    lprss31_f2.length = 31 ∧ wellFormedBinaryTM lprss31_f2 = true ∧
    startsWith1RB lprss31_f2 = true ∧ countHalts lprss31_f2 = 1 ∧
    haltSlots lprss31_f2 = [(30, 1, 0, true)] := by decide

theorem lprss31_f2_sim_core : SimulatesLPrSS 4 lprss31_f2 ports31_f2 19 :=
  checkSimulatesDirect_sound (by decide)

theorem lprss31_f2_left_wall_invariant {n : Nat} {c c' : C}
    (hp : Path (lprssMacro 4) n c c') (L R : W) :
    ∃ k, Path lprss31_f2 k (frame L R (encCfg ports31_f2 c)) (frame L R (encCfg ports31_f2 c')) ∧
      RunInBounds lprss31_f2 (L.length : Int) ((L.length + 2 * c.w.length : Nat) : Int) k
        (frame L R (encCfg ports31_f2 c)) (frame L R (encCfg ports31_f2 c')) :=
  lprss_path_sim_left_wall lprss31_f2_sim_core hp L R

theorem lprss31_f2_pass_exit_left_wall {n : Nat} {c : C} {rest : W}
    (hp : Path (lprssMacro 4) n c ⟨qT, 0, sZ :: rest⟩) (L R : W) :
    ∃ k, Path lprss31_f2 (k + 1)
        (frame L R (encCfg ports31_f2 c))
        (frame L R ⟨19, 0, [0, 0] ++ encTape rest⟩) ∧
      RunInBounds lprss31_f2 (L.length : Int) ((L.length + 2 * c.w.length : Nat) : Int) (k + 1)
        (frame L R (encCfg ports31_f2 c))
        (frame L R ⟨19, 0, [0, 0] ++ encTape rest⟩) :=
  lprss_path_sim_exit_left_wall lprss31_f2_sim_core rfl hp L R

theorem lprss31_f2_boot (pre post : W) :
    Path lprss31_f2 91
      (frame pre post ⟨0, 12, List.replicate 20 0⟩)
      (frame pre post (encCfg ports31_f2 ⟨qS, 5, [sZ, sO, sO, sO, sO, sO, sZ, sO, sO, sO]⟩)) :=
  framed (by decide) pre post

theorem lprss31_f2_j9_portal (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss31_f2 (8 * K - 1)
      (frame pre post ⟨2, 0, copies [1, 0] K ++ [0, 0]⟩)
      (frame pre post ⟨16, (2 * K - 3 : Int), copies [0, 1] (K - 1) ++ [0, 0, 1, 0]⟩) :=
  f2_j9_portal (qA := 13) (by decide) (by decide) (by decide) K hK pre post

theorem lprss31_f2_visit1_return (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss31_f2 (8 * K + 3)
      (frame pre post ⟨19, 1, [0, 0, 0] ++ copies [1, 0] K ++ [0, 0]⟩)
      (frame (pre ++ [1]) post
        (encCfg ports31_f2 ⟨qS, ((K - 1 : Nat) : Int), [sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]⟩)) := by
  rw [← f2_next_pass_encCfg ports31_f2 rfl K (by omega) pre post]
  exact f2_visit1_return (qJ := 2) (qA := 13) (by decide) (by decide) (by decide) (by decide) K hK pre post

theorem lprss31_f2_visit2_halt (K : Nat) (pre post : W) :
    Path lprss31_f2_halt 2
      (frame pre post ⟨19, 1, [1, 0, 0] ++ copies [1, 0] K⟩)
      (frame pre post ⟨lprss31_f2.length, 1, [0, 0, 0] ++ copies [1, 0] K⟩) :=
  f2_visit2_halt_all_K (by decide) K pre post

/-! ===========================================================================
    SECTION 2: FAMILY 2 (`20 + 3d`, 4-pass 2-bit counter, mirrored):
               `LPRSS26_F4`, `LPRSS29_F4`, `LPRSS32_F4`
    =========================================================================== -/

/-! ### Champion 4: `LPRSS26_F4` (`BB(26)`, `d = 2`, 4-pass, mirrored) -/

def lprss26_f4_str : String :=
  "1RB1RF_1LC1RA_0LL1LD_0LE0LT_1RF0LQ_1RG0RA_1RI0RH_1LG1RG_0LJ0LN_1RL0LK_" ++
  "1LT1LJ_0LI1RM_1RL1RX_1LS1LO_1LN1LP_1LQ0LO_1LR1LE_1LS1LQ_0RA1LM_0RU1LK_" ++
  "0RG1RV_0RW0RU_0RY0RG_0LC0RM_1LC0Ra_1LX0LZ"

def lprss26_f4 : TM :=
  [[some ⟨1, true, some 1⟩, some ⟨1, true, some 5⟩], [some ⟨1, false, some 2⟩, some ⟨1, true, some 0⟩],
   [some ⟨0, false, some 11⟩, some ⟨1, false, some 3⟩], [some ⟨0, false, some 4⟩, some ⟨0, false, some 19⟩],
   [some ⟨1, true, some 5⟩, some ⟨0, false, some 16⟩], [some ⟨1, true, some 6⟩, some ⟨0, true, some 0⟩],
   [some ⟨1, true, some 8⟩, some ⟨0, true, some 7⟩], [some ⟨1, false, some 6⟩, some ⟨1, true, some 6⟩],
   [some ⟨0, false, some 9⟩, some ⟨0, false, some 13⟩], [some ⟨1, true, some 11⟩, some ⟨0, false, some 10⟩],
   [some ⟨1, false, some 19⟩, some ⟨1, false, some 9⟩], [some ⟨0, false, some 8⟩, some ⟨1, true, some 12⟩],
   [some ⟨1, true, some 11⟩, some ⟨1, true, some 23⟩], [some ⟨1, false, some 18⟩, some ⟨1, false, some 14⟩],
   [some ⟨1, false, some 13⟩, some ⟨1, false, some 15⟩], [some ⟨1, false, some 16⟩, some ⟨0, false, some 14⟩],
   [some ⟨1, false, some 17⟩, some ⟨1, false, some 4⟩], [some ⟨1, false, some 18⟩, some ⟨1, false, some 16⟩],
   [some ⟨0, true, some 0⟩, some ⟨1, false, some 12⟩], [some ⟨0, true, some 20⟩, some ⟨1, false, some 10⟩],
   [some ⟨0, true, some 6⟩, some ⟨1, true, some 21⟩], [some ⟨0, true, some 22⟩, some ⟨0, true, some 20⟩],
   [some ⟨0, true, some 24⟩, some ⟨0, true, some 6⟩], [some ⟨0, false, some 2⟩, some ⟨0, true, some 12⟩],
   [some ⟨1, false, some 2⟩, some ⟨0, true, some 25⟩], [some ⟨1, false, some 23⟩, some ⟨0, false, none⟩]]

abbrev lprss26_f4_halt := haltLift lprss26_f4

def ports26_f4 : Nat → Nat × Nat
  | 0 => (6, 1)   -- S
  | 1 => (0, 1)   -- B
  | 2 => (12, 1)  -- R
  | 3 => (3, 0)   -- K
  | 4 => (10, 0)  -- A
  | 5 => (18, 0)  -- F
  | 6 => (21, 1)  -- T
  | 7 => (16, 0)  -- P_1
  | _ => (14, 0)  -- P_2

theorem lprss26_f4_parsed : parseTM lprss26_f4_str = some lprss26_f4 := by decide

theorem lprss26_f4_well_formed :
    lprss26_f4.length = 26 ∧ wellFormedBinaryTM lprss26_f4 = true ∧
    startsWith1RB lprss26_f4 = true ∧ countHalts lprss26_f4 = 1 ∧
    haltSlots lprss26_f4 = [(25, 1, 0, false)] := by decide

theorem lprss26_f4_sim_core : SimulatesLPrSSMirrored 2 lprss26_f4 ports26_f4 22 :=
  checkSimulatesMirrored_sound (by decide)

theorem lprss26_f4_left_wall_invariant {n : Nat} {c c' : C}
    (hp : Path (lprssMacro 2) n c c') (R L : W) :
    ∃ k, Path lprss26_f4 k (frame R L (encCfgMirrored ports26_f4 c)) (frame R L (encCfgMirrored ports26_f4 c')) ∧
      RunInBounds lprss26_f4 (R.length : Int) ((R.length + 2 * c.w.length : Nat) : Int) k
        (frame R L (encCfgMirrored ports26_f4 c)) (frame R L (encCfgMirrored ports26_f4 c')) :=
  lprss_path_sim_mirrored_left_wall lprss26_f4_sim_core hp R L

theorem lprss26_f4_pass_exit_left_wall {n : Nat} {c : C} {rest : W}
    (hp : Path (lprssMacro 2) n c ⟨qT, 0, sZ :: rest⟩) (R L : W) :
    ∃ k, Path lprss26_f4 (k + 1)
        (frame R L (encCfgMirrored ports26_f4 c))
        (frame R L ⟨22, (2 * rest.length + 1 : Int), encTapeRev rest ++ [0, 0]⟩) ∧
      RunInBounds lprss26_f4 (R.length : Int) ((R.length + 2 * c.w.length : Nat) : Int) (k + 1)
        (frame R L (encCfgMirrored ports26_f4 c))
        (frame R L ⟨22, (2 * rest.length + 1 : Int), encTapeRev rest ++ [0, 0]⟩) :=
  lprss_path_sim_mirrored_exit_left_wall lprss26_f4_sim_core rfl hp R L

/-- Spotless 53-step blank-tape `0^∞` boot of `LPRSS26_F4` into mirrored `(0, 2)` at `h = 4`
(`Z O Z O O O`) with 2-bit counter `00` untouched in `post` and ZERO stray marks! -/
theorem lprss26_f4_boot (pre post : W) :
    Path lprss26_f4 53
      (frame pre post ⟨0, 7, List.replicate 12 0⟩)
      (frame pre post (encCfgMirrored ports26_f4 ⟨qS, 1, [sZ, sO, sZ, sO, sO, sO]⟩)) :=
  framed (by decide) pre post

theorem lprss26_f4_j9_portal (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss26_f4 (8 * K - 1)
      (frame pre post ⟨8, (2 * K + 1 : Int), [0, 0] ++ copies [0, 1] K⟩)
      (frame pre post ⟨6, 4, [0, 1, 0, 0] ++ copies [1, 0] (K - 1)⟩) :=
  f4_j9_portal (qA := 10) (by decide) (by decide) (by decide) K hK pre post

/-- All-`K ≥ 2` Visit-1 reflection law (`00 → 01`, exact `8 * K + 3` steps) on `LPRSS26_F4`. -/
theorem lprss26_f4_visit1_return (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss26_f4 (8 * K + 3)
      (frame pre post ⟨22, (2 * K + 3 : Int), [0, 0] ++ copies [0, 1] K ++ [0, 0, 0, 0]⟩)
      (frame pre ([1, 0] ++ post)
        (encCfgMirrored ports26_f4 ⟨qS, ((K - 1 : Nat) : Int), [sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]⟩)) := by
  rw [← f4_next_pass_encCfgMirrored ports26_f4 rfl 1 0 K (by omega) pre post]
  have h := f4_visit_return (m := lprss26_f4) (q18 := 22) (qJ := 8) (qA := 10) (qS' := 6)
    (tCnt := 4) (b0 := 0) (b1 := 0) (b0' := 1) (b1' := 0)
    (by decide) (by decide) (by decide) (by decide) K hK pre post
  rwa [show 4 + (8 * K - 1) = 8 * K + 3 by omega] at h

/-- All-`K ≥ 2` Visit-2 reflection law (`01 → 10`, exact `8 * K + 5` steps) on `LPRSS26_F4`. -/
theorem lprss26_f4_visit2_return (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss26_f4 (8 * K + 5)
      (frame pre post ⟨22, (2 * K + 3 : Int), [0, 0] ++ copies [0, 1] K ++ [0, 0, 1, 0]⟩)
      (frame pre ([0, 1] ++ post)
        (encCfgMirrored ports26_f4 ⟨qS, ((K - 1 : Nat) : Int), [sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]⟩)) := by
  rw [← f4_next_pass_encCfgMirrored ports26_f4 rfl 0 1 K (by omega) pre post]
  have h := f4_visit_return (m := lprss26_f4) (q18 := 22) (qJ := 8) (qA := 10) (qS' := 6)
    (tCnt := 6) (b0 := 1) (b1 := 0) (b0' := 0) (b1' := 1)
    (by decide) (by decide) (by decide) (by decide) K hK pre post
  rwa [show 6 + (8 * K - 1) = 8 * K + 5 by omega] at h

/-- All-`K ≥ 2` Visit-3 reflection law (`10 → 11`, exact `8 * K + 3` steps) on `LPRSS26_F4`. -/
theorem lprss26_f4_visit3_return (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss26_f4 (8 * K + 3)
      (frame pre post ⟨22, (2 * K + 3 : Int), [0, 0] ++ copies [0, 1] K ++ [0, 0, 0, 1]⟩)
      (frame pre ([1, 1] ++ post)
        (encCfgMirrored ports26_f4 ⟨qS, ((K - 1 : Nat) : Int), [sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]⟩)) := by
  rw [← f4_next_pass_encCfgMirrored ports26_f4 rfl 1 1 K (by omega) pre post]
  have h := f4_visit_return (m := lprss26_f4) (q18 := 22) (qJ := 8) (qA := 10) (qS' := 6)
    (tCnt := 4) (b0 := 0) (b1 := 1) (b0' := 1) (b1' := 1)
    (by decide) (by decide) (by decide) (by decide) K hK pre post
  rwa [show 4 + (8 * K - 1) = 8 * K + 3 by omega] at h

/-- All-`K ≥ 0` Visit-4 framed halt (`11 → 00`, exact `3` steps via `haltLift`, physical `0LZ`,
leaving all `K` ones of mirrored `(10)^K` intact!) on `LPRSS26_F4`. -/
theorem lprss26_f4_visit4_halt (K : Nat) (pre post : W) :
    Path lprss26_f4_halt 3
      (frame pre post ⟨22, (2 * K + 1 : Int), copies [0, 1] K ++ [0, 0, 1, 1]⟩)
      (frame pre post ⟨lprss26_f4.length, (2 * K + 2 : Int), copies [0, 1] K ++ [0, 0, 0, 0]⟩) :=
  f4_visit4_halt_all_K (by decide) K pre post

/-! ### Champion 5: `LPRSS29_F4` (`BB(29)`, `d = 3`, 4-pass, mirrored) -/

def lprss29_f4_str : String :=
  "1RB1RF_1LC1RA_0LL1LD_0LE0LT_1RF0LY_1RG0RA_1RI0RH_1LG1RG_0LJ0LN_1RL0LK_" ++
  "1LT1LJ_0LI1RM_1RL1RX_1LS1LO_1LN1LP_1LQ0LO_1LR1Lb_1LS1LQ_0RA1LM_0RU1LK_" ++
  "0RG1RV_0RW0RU_0Rc0RG_0LC0RM_1La1LE_1LS1LY_1LY0LQ_1LC0Rd_1LX0LZ"

def lprss29_f4 : TM :=
  [[some ⟨1, true, some 1⟩, some ⟨1, true, some 5⟩], [some ⟨1, false, some 2⟩, some ⟨1, true, some 0⟩],
   [some ⟨0, false, some 11⟩, some ⟨1, false, some 3⟩], [some ⟨0, false, some 4⟩, some ⟨0, false, some 19⟩],
   [some ⟨1, true, some 5⟩, some ⟨0, false, some 24⟩], [some ⟨1, true, some 6⟩, some ⟨0, true, some 0⟩],
   [some ⟨1, true, some 8⟩, some ⟨0, true, some 7⟩], [some ⟨1, false, some 6⟩, some ⟨1, true, some 6⟩],
   [some ⟨0, false, some 9⟩, some ⟨0, false, some 13⟩], [some ⟨1, true, some 11⟩, some ⟨0, false, some 10⟩],
   [some ⟨1, false, some 19⟩, some ⟨1, false, some 9⟩], [some ⟨0, false, some 8⟩, some ⟨1, true, some 12⟩],
   [some ⟨1, true, some 11⟩, some ⟨1, true, some 23⟩], [some ⟨1, false, some 18⟩, some ⟨1, false, some 14⟩],
   [some ⟨1, false, some 13⟩, some ⟨1, false, some 15⟩], [some ⟨1, false, some 16⟩, some ⟨0, false, some 14⟩],
   [some ⟨1, false, some 17⟩, some ⟨1, false, some 26⟩], [some ⟨1, false, some 18⟩, some ⟨1, false, some 16⟩],
   [some ⟨0, true, some 0⟩, some ⟨1, false, some 12⟩], [some ⟨0, true, some 20⟩, some ⟨1, false, some 10⟩],
   [some ⟨0, true, some 6⟩, some ⟨1, true, some 21⟩], [some ⟨0, true, some 22⟩, some ⟨0, true, some 20⟩],
   [some ⟨0, true, some 27⟩, some ⟨0, true, some 6⟩], [some ⟨0, false, some 2⟩, some ⟨0, true, some 12⟩],
   [some ⟨1, false, some 25⟩, some ⟨1, false, some 4⟩], [some ⟨1, false, some 18⟩, some ⟨1, false, some 24⟩],
   [some ⟨1, false, some 24⟩, some ⟨0, false, some 16⟩], [some ⟨1, false, some 2⟩, some ⟨0, true, some 28⟩],
   [some ⟨1, false, some 23⟩, some ⟨0, false, none⟩]]

abbrev lprss29_f4_halt := haltLift lprss29_f4

def ports29_f4 : Nat → Nat × Nat
  | 0 => (6, 1)   -- S
  | 1 => (0, 1)   -- B
  | 2 => (12, 1)  -- R
  | 3 => (3, 0)   -- K
  | 4 => (10, 0)  -- A
  | 5 => (18, 0)  -- F
  | 6 => (21, 1)  -- T
  | 7 => (24, 0)  -- P_1
  | 8 => (16, 0)  -- P_2
  | _ => (14, 0)  -- P_3

theorem lprss29_f4_parsed : parseTM lprss29_f4_str = some lprss29_f4 := by decide

theorem lprss29_f4_well_formed :
    lprss29_f4.length = 29 ∧ wellFormedBinaryTM lprss29_f4 = true ∧
    startsWith1RB lprss29_f4 = true ∧ countHalts lprss29_f4 = 1 ∧
    haltSlots lprss29_f4 = [(28, 1, 0, false)] := by decide

theorem lprss29_f4_sim_core : SimulatesLPrSSMirrored 3 lprss29_f4 ports29_f4 22 :=
  checkSimulatesMirrored_sound (by decide)

theorem lprss29_f4_left_wall_invariant {n : Nat} {c c' : C}
    (hp : Path (lprssMacro 3) n c c') (R L : W) :
    ∃ k, Path lprss29_f4 k (frame R L (encCfgMirrored ports29_f4 c)) (frame R L (encCfgMirrored ports29_f4 c')) ∧
      RunInBounds lprss29_f4 (R.length : Int) ((R.length + 2 * c.w.length : Nat) : Int) k
        (frame R L (encCfgMirrored ports29_f4 c)) (frame R L (encCfgMirrored ports29_f4 c')) :=
  lprss_path_sim_mirrored_left_wall lprss29_f4_sim_core hp R L

theorem lprss29_f4_pass_exit_left_wall {n : Nat} {c : C} {rest : W}
    (hp : Path (lprssMacro 3) n c ⟨qT, 0, sZ :: rest⟩) (R L : W) :
    ∃ k, Path lprss29_f4 (k + 1)
        (frame R L (encCfgMirrored ports29_f4 c))
        (frame R L ⟨22, (2 * rest.length + 1 : Int), encTapeRev rest ++ [0, 0]⟩) ∧
      RunInBounds lprss29_f4 (R.length : Int) ((R.length + 2 * c.w.length : Nat) : Int) (k + 1)
        (frame R L (encCfgMirrored ports29_f4 c))
        (frame R L ⟨22, (2 * rest.length + 1 : Int), encTapeRev rest ++ [0, 0]⟩) :=
  lprss_path_sim_mirrored_exit_left_wall lprss29_f4_sim_core rfl hp R L

theorem lprss29_f4_boot (pre post : W) :
    Path lprss29_f4 53
      (frame pre post ⟨0, 7, List.replicate 12 0⟩)
      (frame pre post (encCfgMirrored ports29_f4 ⟨qS, 1, [sZ, sO, sZ, sO, sO, sO]⟩)) :=
  framed (by decide) pre post

theorem lprss29_f4_j9_portal (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss29_f4 (8 * K - 1)
      (frame pre post ⟨8, (2 * K + 1 : Int), [0, 0] ++ copies [0, 1] K⟩)
      (frame pre post ⟨6, 4, [0, 1, 0, 0] ++ copies [1, 0] (K - 1)⟩) :=
  f4_j9_portal (qA := 10) (by decide) (by decide) (by decide) K hK pre post

theorem lprss29_f4_visit1_return (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss29_f4 (8 * K + 3)
      (frame pre post ⟨22, (2 * K + 3 : Int), [0, 0] ++ copies [0, 1] K ++ [0, 0, 0, 0]⟩)
      (frame pre ([1, 0] ++ post)
        (encCfgMirrored ports29_f4 ⟨qS, ((K - 1 : Nat) : Int), [sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]⟩)) := by
  rw [← f4_next_pass_encCfgMirrored ports29_f4 rfl 1 0 K (by omega) pre post]
  have h := f4_visit_return (m := lprss29_f4) (q18 := 22) (qJ := 8) (qA := 10) (qS' := 6)
    (tCnt := 4) (b0 := 0) (b1 := 0) (b0' := 1) (b1' := 0)
    (by decide) (by decide) (by decide) (by decide) K hK pre post
  rwa [show 4 + (8 * K - 1) = 8 * K + 3 by omega] at h

theorem lprss29_f4_visit2_return (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss29_f4 (8 * K + 5)
      (frame pre post ⟨22, (2 * K + 3 : Int), [0, 0] ++ copies [0, 1] K ++ [0, 0, 1, 0]⟩)
      (frame pre ([0, 1] ++ post)
        (encCfgMirrored ports29_f4 ⟨qS, ((K - 1 : Nat) : Int), [sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]⟩)) := by
  rw [← f4_next_pass_encCfgMirrored ports29_f4 rfl 0 1 K (by omega) pre post]
  have h := f4_visit_return (m := lprss29_f4) (q18 := 22) (qJ := 8) (qA := 10) (qS' := 6)
    (tCnt := 6) (b0 := 1) (b1 := 0) (b0' := 0) (b1' := 1)
    (by decide) (by decide) (by decide) (by decide) K hK pre post
  rwa [show 6 + (8 * K - 1) = 8 * K + 5 by omega] at h

theorem lprss29_f4_visit3_return (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss29_f4 (8 * K + 3)
      (frame pre post ⟨22, (2 * K + 3 : Int), [0, 0] ++ copies [0, 1] K ++ [0, 0, 0, 1]⟩)
      (frame pre ([1, 1] ++ post)
        (encCfgMirrored ports29_f4 ⟨qS, ((K - 1 : Nat) : Int), [sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]⟩)) := by
  rw [← f4_next_pass_encCfgMirrored ports29_f4 rfl 1 1 K (by omega) pre post]
  have h := f4_visit_return (m := lprss29_f4) (q18 := 22) (qJ := 8) (qA := 10) (qS' := 6)
    (tCnt := 4) (b0 := 0) (b1 := 1) (b0' := 1) (b1' := 1)
    (by decide) (by decide) (by decide) (by decide) K hK pre post
  rwa [show 4 + (8 * K - 1) = 8 * K + 3 by omega] at h

theorem lprss29_f4_visit4_halt (K : Nat) (pre post : W) :
    Path lprss29_f4_halt 3
      (frame pre post ⟨22, (2 * K + 1 : Int), copies [0, 1] K ++ [0, 0, 1, 1]⟩)
      (frame pre post ⟨lprss29_f4.length, (2 * K + 2 : Int), copies [0, 1] K ++ [0, 0, 0, 0]⟩) :=
  f4_visit4_halt_all_K (by decide) K pre post

/-! ### Champion 6: `LPRSS32_F4` (`BB(32)`, `d = 4`, 4-pass, mirrored) -/

def lprss32_f4_str : String :=
  "1RB1RF_1LC1RA_0LL1LD_0LE0LT_1RF0LY_1RG0RA_1RI0RH_1LG1RG_0LJ0LN_1RL0LK_" ++
  "1LT1LJ_0LI1RM_1RL1RX_1LS1LO_1LN1LP_1LQ0LO_1LR1Lb_1LS1LQ_0RA1LM_0RU1LK_" ++
  "0RG1RV_0RW0RU_0Rf0RG_0LC0RM_1La1LE_1LS1LY_1Lc0LQ_1Ld1Le_1LS1Lc_1LY0Lc_" ++
  "1LC0Rg_1LX0LZ"

def lprss32_f4 : TM :=
  [[some ⟨1, true, some 1⟩, some ⟨1, true, some 5⟩], [some ⟨1, false, some 2⟩, some ⟨1, true, some 0⟩],
   [some ⟨0, false, some 11⟩, some ⟨1, false, some 3⟩], [some ⟨0, false, some 4⟩, some ⟨0, false, some 19⟩],
   [some ⟨1, true, some 5⟩, some ⟨0, false, some 24⟩], [some ⟨1, true, some 6⟩, some ⟨0, true, some 0⟩],
   [some ⟨1, true, some 8⟩, some ⟨0, true, some 7⟩], [some ⟨1, false, some 6⟩, some ⟨1, true, some 6⟩],
   [some ⟨0, false, some 9⟩, some ⟨0, false, some 13⟩], [some ⟨1, true, some 11⟩, some ⟨0, false, some 10⟩],
   [some ⟨1, false, some 19⟩, some ⟨1, false, some 9⟩], [some ⟨0, false, some 8⟩, some ⟨1, true, some 12⟩],
   [some ⟨1, true, some 11⟩, some ⟨1, true, some 23⟩], [some ⟨1, false, some 18⟩, some ⟨1, false, some 14⟩],
   [some ⟨1, false, some 13⟩, some ⟨1, false, some 15⟩], [some ⟨1, false, some 16⟩, some ⟨0, false, some 14⟩],
   [some ⟨1, false, some 17⟩, some ⟨1, false, some 26⟩], [some ⟨1, false, some 18⟩, some ⟨1, false, some 16⟩],
   [some ⟨0, true, some 0⟩, some ⟨1, false, some 12⟩], [some ⟨0, true, some 20⟩, some ⟨1, false, some 10⟩],
   [some ⟨0, true, some 6⟩, some ⟨1, true, some 21⟩], [some ⟨0, true, some 22⟩, some ⟨0, true, some 20⟩],
   [some ⟨0, true, some 30⟩, some ⟨0, true, some 6⟩], [some ⟨0, false, some 2⟩, some ⟨0, true, some 12⟩],
   [some ⟨1, false, some 25⟩, some ⟨1, false, some 4⟩], [some ⟨1, false, some 18⟩, some ⟨1, false, some 24⟩],
   [some ⟨1, false, some 27⟩, some ⟨0, false, some 16⟩], [some ⟨1, false, some 28⟩, some ⟨1, false, some 29⟩],
   [some ⟨1, false, some 18⟩, some ⟨1, false, some 27⟩], [some ⟨1, false, some 24⟩, some ⟨0, false, some 27⟩],
   [some ⟨1, false, some 2⟩, some ⟨0, true, some 31⟩], [some ⟨1, false, some 23⟩, some ⟨0, false, none⟩]]

abbrev lprss32_f4_halt := haltLift lprss32_f4

def ports32_f4 : Nat → Nat × Nat
  | 0 => (6, 1)   -- S
  | 1 => (0, 1)   -- B
  | 2 => (12, 1)  -- R
  | 3 => (3, 0)   -- K
  | 4 => (10, 0)  -- A
  | 5 => (18, 0)  -- F
  | 6 => (21, 1)  -- T
  | 7 => (24, 0)  -- P_1
  | 8 => (27, 0)  -- P_2
  | 9 => (16, 0)  -- P_3
  | _ => (14, 0)  -- P_4

theorem lprss32_f4_parsed : parseTM lprss32_f4_str = some lprss32_f4 := by decide

theorem lprss32_f4_well_formed :
    lprss32_f4.length = 32 ∧ wellFormedBinaryTM lprss32_f4 = true ∧
    startsWith1RB lprss32_f4 = true ∧ countHalts lprss32_f4 = 1 ∧
    haltSlots lprss32_f4 = [(31, 1, 0, false)] := by decide

theorem lprss32_f4_sim_core : SimulatesLPrSSMirrored 4 lprss32_f4 ports32_f4 22 :=
  checkSimulatesMirrored_sound (by decide)

theorem lprss32_f4_left_wall_invariant {n : Nat} {c c' : C}
    (hp : Path (lprssMacro 4) n c c') (R L : W) :
    ∃ k, Path lprss32_f4 k (frame R L (encCfgMirrored ports32_f4 c)) (frame R L (encCfgMirrored ports32_f4 c')) ∧
      RunInBounds lprss32_f4 (R.length : Int) ((R.length + 2 * c.w.length : Nat) : Int) k
        (frame R L (encCfgMirrored ports32_f4 c)) (frame R L (encCfgMirrored ports32_f4 c')) :=
  lprss_path_sim_mirrored_left_wall lprss32_f4_sim_core hp R L

theorem lprss32_f4_pass_exit_left_wall {n : Nat} {c : C} {rest : W}
    (hp : Path (lprssMacro 4) n c ⟨qT, 0, sZ :: rest⟩) (R L : W) :
    ∃ k, Path lprss32_f4 (k + 1)
        (frame R L (encCfgMirrored ports32_f4 c))
        (frame R L ⟨22, (2 * rest.length + 1 : Int), encTapeRev rest ++ [0, 0]⟩) ∧
      RunInBounds lprss32_f4 (R.length : Int) ((R.length + 2 * c.w.length : Nat) : Int) (k + 1)
        (frame R L (encCfgMirrored ports32_f4 c))
        (frame R L ⟨22, (2 * rest.length + 1 : Int), encTapeRev rest ++ [0, 0]⟩) :=
  lprss_path_sim_mirrored_exit_left_wall lprss32_f4_sim_core rfl hp R L

theorem lprss32_f4_boot (pre post : W) :
    Path lprss32_f4 53
      (frame pre post ⟨0, 7, List.replicate 12 0⟩)
      (frame pre post (encCfgMirrored ports32_f4 ⟨qS, 1, [sZ, sO, sZ, sO, sO, sO]⟩)) :=
  framed (by decide) pre post

theorem lprss32_f4_j9_portal (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss32_f4 (8 * K - 1)
      (frame pre post ⟨8, (2 * K + 1 : Int), [0, 0] ++ copies [0, 1] K⟩)
      (frame pre post ⟨6, 4, [0, 1, 0, 0] ++ copies [1, 0] (K - 1)⟩) :=
  f4_j9_portal (qA := 10) (by decide) (by decide) (by decide) K hK pre post

theorem lprss32_f4_visit1_return (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss32_f4 (8 * K + 3)
      (frame pre post ⟨22, (2 * K + 3 : Int), [0, 0] ++ copies [0, 1] K ++ [0, 0, 0, 0]⟩)
      (frame pre ([1, 0] ++ post)
        (encCfgMirrored ports32_f4 ⟨qS, ((K - 1 : Nat) : Int), [sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]⟩)) := by
  rw [← f4_next_pass_encCfgMirrored ports32_f4 rfl 1 0 K (by omega) pre post]
  have h := f4_visit_return (m := lprss32_f4) (q18 := 22) (qJ := 8) (qA := 10) (qS' := 6)
    (tCnt := 4) (b0 := 0) (b1 := 0) (b0' := 1) (b1' := 0)
    (by decide) (by decide) (by decide) (by decide) K hK pre post
  rwa [show 4 + (8 * K - 1) = 8 * K + 3 by omega] at h

theorem lprss32_f4_visit2_return (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss32_f4 (8 * K + 5)
      (frame pre post ⟨22, (2 * K + 3 : Int), [0, 0] ++ copies [0, 1] K ++ [0, 0, 1, 0]⟩)
      (frame pre ([0, 1] ++ post)
        (encCfgMirrored ports32_f4 ⟨qS, ((K - 1 : Nat) : Int), [sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]⟩)) := by
  rw [← f4_next_pass_encCfgMirrored ports32_f4 rfl 0 1 K (by omega) pre post]
  have h := f4_visit_return (m := lprss32_f4) (q18 := 22) (qJ := 8) (qA := 10) (qS' := 6)
    (tCnt := 6) (b0 := 1) (b1 := 0) (b0' := 0) (b1' := 1)
    (by decide) (by decide) (by decide) (by decide) K hK pre post
  rwa [show 6 + (8 * K - 1) = 8 * K + 5 by omega] at h

theorem lprss32_f4_visit3_return (K : Nat) (hK : 2 ≤ K) (pre post : W) :
    Path lprss32_f4 (8 * K + 3)
      (frame pre post ⟨22, (2 * K + 3 : Int), [0, 0] ++ copies [0, 1] K ++ [0, 0, 0, 1]⟩)
      (frame pre ([1, 1] ++ post)
        (encCfgMirrored ports32_f4 ⟨qS, ((K - 1 : Nat) : Int), [sZ] ++ copies [sG] (K - 1) ++ [sZ, sO]⟩)) := by
  rw [← f4_next_pass_encCfgMirrored ports32_f4 rfl 1 1 K (by omega) pre post]
  have h := f4_visit_return (m := lprss32_f4) (q18 := 22) (qJ := 8) (qA := 10) (qS' := 6)
    (tCnt := 4) (b0 := 0) (b1 := 1) (b0' := 1) (b1' := 1)
    (by decide) (by decide) (by decide) (by decide) K hK pre post
  rwa [show 4 + (8 * K - 1) = 8 * K + 3 by omega] at h

theorem lprss32_f4_visit4_halt (K : Nat) (pre post : W) :
    Path lprss32_f4_halt 3
      (frame pre post ⟨22, (2 * K + 1 : Int), copies [0, 1] K ++ [0, 0, 1, 1]⟩)
      (frame pre post ⟨lprss32_f4.length, (2 * K + 2 : Int), copies [0, 1] K ++ [0, 0, 0, 0]⟩) :=
  f4_visit4_halt_all_K (by decide) K pre post

/-! ===========================================================================
    SECTION 3: CONCRETE END-TO-END PASS 1 ON `LPRSS26_F4`
               Blank Tape `0^∞` → Boot (53t) → Pass 1 (14 rounds, h₁=18) → Visit 1 (155t)
               → Pass 2 Launch (`[0, 2, 4, ..., 36]`, `G^{18} Z O` at `h = 19`, counter `01`)!
    =========================================================================== -/

/-- End-to-end lifted theorem for `LPRSS26_F4` directly from infinite blank tape `0^∞`:
composes `lprss26_f4_boot` (53t) + `lprss26_f4_pass_exit_left_wall` lifting `pass1_d2_macro`
(633 macro steps = all 14 rounds → `h₁ = 18`, counter `00` untouched) + `lprss26_f4_visit1_return 19`
(`155 = 8*19 + 3`t) to launch Pass 2 on exact `[0, 2, 4, ..., 36]` at `h = 19` with counter `01`! -/
theorem lprss26_f4_blank_to_pass2_lifted (pre post : W) :
    ∃ k, Path lprss26_f4 k
      (frame pre post ⟨0, 37, List.replicate 44 0⟩)
      (frame pre ([1, 0] ++ post)
        (encCfgMirrored ports26_f4 ⟨qS, 18, [sZ] ++ copies [sG] 18 ++ [sZ, sO]⟩)) := by
  have hb := lprss26_f4_boot (pre ++ List.replicate 30 0) ([0, 0] ++ post)
  obtain ⟨kp, hp, _⟩ := lprss26_f4_pass_exit_left_wall pass1_d2_macro (pre ++ [0, 0]) ([0, 0] ++ post)
  have hv1 := lprss26_f4_visit1_return 19 (by omega) pre post
  have h1 : frame (pre ++ List.replicate 30 0) ([0, 0] ++ post) ⟨0, 7, List.replicate 12 0⟩ =
      frame pre post ⟨0, 37, List.replicate 44 0⟩ := by
    have hrep : List.replicate 30 0 ++ (List.replicate 12 0 ++ [0, 0]) = List.replicate 44 0 := by decide
    simp only [frame, List.length_append, List.length_replicate, List.append_assoc]
    rw [← List.append_assoc (List.replicate 12 0) [0, 0] post,
        ← List.append_assoc (List.replicate 30 0) (List.replicate 12 0 ++ [0, 0]) post, hrep]
    congr 1
  have h2 : frame (pre ++ List.replicate 30 0) ([0, 0] ++ post)
      (encCfgMirrored ports26_f4 ⟨qS, 1, [sZ, sO, sZ, sO, sO, sO]⟩) =
      frame (pre ++ [0, 0]) ([0, 0] ++ post)
        (encCfgMirrored ports26_f4 ⟨qS, 1, [0, 2, 0, 2, 2, 2] ++ List.replicate 14 0⟩) := by
    have htap : List.replicate 28 0 ++ encTapeRev [sZ, sO, sZ, sO, sO, sO] =
        encTapeRev ([0, 2, 0, 2, 2, 2] ++ List.replicate 14 0) := by decide
    have hpre_split : pre ++ List.replicate 30 0 = (pre ++ [0, 0]) ++ List.replicate 28 0 := by
      have hr : List.replicate 30 0 = [0, 0] ++ List.replicate 28 0 := by decide
      rw [hr, List.append_assoc]
    simp only [frame, encCfgMirrored, ports26_f4]
    rw [hpre_split]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, List.append_assoc]
    rw [← List.append_assoc (List.replicate 28 0) _ _, htap]
    congr 1
  have h3 : frame (pre ++ [0, 0]) ([0, 0] ++ post)
      ⟨22, (2 * (copies [sO] 19).length + 1 : Int), encTapeRev (copies [sO] 19) ++ [0, 0]⟩ =
      frame pre post ⟨22, (2 * 19 + 3 : Int), [0, 0] ++ copies [0, 1] 19 ++ [0, 0, 0, 0]⟩ := by
    have hcl : (copies [sO] 19).length = 19 := by decide
    have htr : encTapeRev (copies [sO] 19) = copies [0, 1] 19 := by decide
    simp only [frame, hcl, htr, List.length_append, List.length_cons, List.length_nil, List.append_assoc]
    congr 1
  rw [h1, h2] at hb
  rw [h3] at hp
  exact ⟨53 + (kp + 1) + (8 * 19 + 3), join (join hb hp) hv1⟩

/-- Exact-step concrete Pass 1 of `LPRSS26_F4` (`1,421` binary steps = all 14 rounds) verified in 5
kernel-checked chunks on the minimal 40-cell window `[-35, 4]` (zero access to counter `00`!). -/
private theorem lprss26_f4_pass1_1421 :
    Path lprss26_f4 1421
      ⟨6, 36, List.replicate 28 0 ++ [0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0]⟩
      ⟨22, 39, copies [0, 1] 19 ++ [0, 0]⟩ := by
  have c1 : Path lprss26_f4 300
      ⟨6, 36, List.replicate 28 0 ++ [0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0]⟩
      ⟨4, 26, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0,
               1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0]⟩ := by decide
  have c2 : Path lprss26_f4 300
      ⟨4, 26, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0,
               1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0]⟩
      ⟨15, 22, [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0,
                0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0]⟩ := by decide
  have c3 : Path lprss26_f4 300
      ⟨15, 22, [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0,
                0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0]⟩
      ⟨19, 18, [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0,
                1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0]⟩ := by decide
  have c4 : Path lprss26_f4 300
      ⟨19, 18, [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0,
                1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0]⟩
      ⟨13, 36, [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1,
                1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0]⟩ := by decide
  have c5 : Path lprss26_f4 221
      ⟨13, 36, [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1,
                1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0]⟩
      ⟨22, 39, copies [0, 1] 19 ++ [0, 0]⟩ := by decide
  exact join (join (join (join c1 c2) c3) c4) c5

/-- Exact `1,629`-binary-step (`53 + 1421 + 155`) end-to-end blank-tape theorem for `LPRSS26_F4`:
starting from `0^∞` (`A@0`), executes Boot (`53t`) + entire Pass 1 (`1,421t`, 14 rounds → exact
`h₁ = 18`) + Visit 1 (`155t = 8*19 + 3`) to launch Pass 2 on exact `[0, 2, 4, ..., 36]`
(`G^{18} Z O` at `h = 19`) with counter `01`! -/
theorem lprss26_f4_blank_to_pass2_exact_1629 (pre post : W) :
    Path lprss26_f4 1629
      (frame pre post ⟨0, 37, List.replicate 44 0⟩)
      (frame pre ([1, 0] ++ post)
        (encCfgMirrored ports26_f4 ⟨qS, 18, [sZ] ++ copies [sG] 18 ++ [sZ, sO]⟩)) := by
  have hb := lprss26_f4_boot (pre ++ List.replicate 30 0) ([0, 0] ++ post)
  have hp := framed lprss26_f4_pass1_1421 (pre ++ [0, 0]) ([0, 0] ++ post)
  have hv1 := lprss26_f4_visit1_return 19 (by omega) pre post
  have h1 : frame (pre ++ List.replicate 30 0) ([0, 0] ++ post) ⟨0, 7, List.replicate 12 0⟩ =
      frame pre post ⟨0, 37, List.replicate 44 0⟩ := by
    have hrep : List.replicate 30 0 ++ (List.replicate 12 0 ++ [0, 0]) = List.replicate 44 0 := by decide
    simp only [frame, List.length_append, List.length_replicate, List.append_assoc]
    rw [← List.append_assoc (List.replicate 12 0) [0, 0] post,
        ← List.append_assoc (List.replicate 30 0) (List.replicate 12 0 ++ [0, 0]) post, hrep]
    congr 1
  have h2 : frame (pre ++ List.replicate 30 0) ([0, 0] ++ post)
      (encCfgMirrored ports26_f4 ⟨qS, 1, [sZ, sO, sZ, sO, sO, sO]⟩) =
      frame (pre ++ [0, 0]) ([0, 0] ++ post)
        ⟨6, 36, List.replicate 28 0 ++ [0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0]⟩ := by
    have htap : encCfgMirrored ports26_f4 ⟨qS, 1, [sZ, sO, sZ, sO, sO, sO]⟩ =
        ⟨6, 8, [0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0]⟩ := by decide
    have hpre_split : pre ++ List.replicate 30 0 = (pre ++ [0, 0]) ++ List.replicate 28 0 := by
      have hr : List.replicate 30 0 = [0, 0] ++ List.replicate 28 0 := by decide
      rw [hr, List.append_assoc]
    rw [htap, hpre_split]
    simp only [frame, List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      List.append_assoc]
    congr 1
  have h3 : frame (pre ++ [0, 0]) ([0, 0] ++ post) ⟨22, 39, copies [0, 1] 19 ++ [0, 0]⟩ =
      frame pre post ⟨22, (2 * 19 + 3 : Int), [0, 0] ++ copies [0, 1] 19 ++ [0, 0, 0, 0]⟩ := by
    simp only [frame, List.length_append, List.length_cons, List.length_nil, List.append_assoc]
    congr 1
  rw [h1, h2] at hb
  rw [h3] at hp
  exact join (join hb hp) hv1

end BB25_32_Proofs

-- ===========================================================================
-- COMPLETE AXIOM AUDIT FOR EVERY MAJOR THEOREM
-- Must contain ONLY standard Lean axioms ⊆ {propext, Classical.choice, Quot.sound}
-- (ZERO sorryAx, ZERO native_decide, ZERO custom axioms!)
-- ===========================================================================

-- Kernel & LPrSSMacro general theorems (25)
#print axioms MacroReturn.framed_runInBounds
#print axioms MacroReturn.frame_left_untouched
#print axioms MacroReturn.frame_right_untouched
#print axioms LPrSSMacro.lprssMacro_rule_count
#print axioms LPrSSMacro.lprssMacro_rule_count_d2
#print axioms LPrSSMacro.lprssMacro_rule_count_d3
#print axioms LPrSSMacro.lprssMacro_rule_count_d4
#print axioms LPrSSMacro.lprssMacro_dir_polarity
#print axioms LPrSSMacro.lprssMacro_left_wall_at_Z
#print axioms LPrSSMacro.lprssMacro_step_preserves_validHeadPos
#print axioms LPrSSMacro.checkSimulatesDirect_sound
#print axioms LPrSSMacro.checkSimulatesMirrored_sound
#print axioms LPrSSMacro.lprss_path_sim_left_wall
#print axioms LPrSSMacro.lprss_path_sim_exit_left_wall
#print axioms LPrSSMacro.lprss_path_sim_mirrored_left_wall
#print axioms LPrSSMacro.lprss_path_sim_mirrored_exit_left_wall
#print axioms LPrSSMacro.f2_j9_portal
#print axioms LPrSSMacro.f2_visit1_return
#print axioms LPrSSMacro.f2_visit2_halt_all_K
#print axioms LPrSSMacro.f4_j9_portal
#print axioms LPrSSMacro.f4_visit_return
#print axioms LPrSSMacro.f4_visit4_halt_all_K
#print axioms LPrSSMacro.pass1_d2_macro
#print axioms LPrSSMacro.countOnes_f2_halt
#print axioms LPrSSMacro.countOnes_f4_halt

-- Champion 1: LPRSS25_F2 (9)
#print axioms BB25_32_Proofs.lprss25_f2_parsed
#print axioms BB25_32_Proofs.lprss25_f2_well_formed
#print axioms BB25_32_Proofs.lprss25_f2_sim_core
#print axioms BB25_32_Proofs.lprss25_f2_left_wall_invariant
#print axioms BB25_32_Proofs.lprss25_f2_pass_exit_left_wall
#print axioms BB25_32_Proofs.lprss25_f2_boot
#print axioms BB25_32_Proofs.lprss25_f2_j9_portal
#print axioms BB25_32_Proofs.lprss25_f2_visit1_return
#print axioms BB25_32_Proofs.lprss25_f2_visit2_halt

-- Champion 2: LPRSS28_F2 (9)
#print axioms BB25_32_Proofs.lprss28_f2_parsed
#print axioms BB25_32_Proofs.lprss28_f2_well_formed
#print axioms BB25_32_Proofs.lprss28_f2_sim_core
#print axioms BB25_32_Proofs.lprss28_f2_left_wall_invariant
#print axioms BB25_32_Proofs.lprss28_f2_pass_exit_left_wall
#print axioms BB25_32_Proofs.lprss28_f2_boot
#print axioms BB25_32_Proofs.lprss28_f2_j9_portal
#print axioms BB25_32_Proofs.lprss28_f2_visit1_return
#print axioms BB25_32_Proofs.lprss28_f2_visit2_halt

-- Champion 3: LPRSS31_F2 (9)
#print axioms BB25_32_Proofs.lprss31_f2_parsed
#print axioms BB25_32_Proofs.lprss31_f2_well_formed
#print axioms BB25_32_Proofs.lprss31_f2_sim_core
#print axioms BB25_32_Proofs.lprss31_f2_left_wall_invariant
#print axioms BB25_32_Proofs.lprss31_f2_pass_exit_left_wall
#print axioms BB25_32_Proofs.lprss31_f2_boot
#print axioms BB25_32_Proofs.lprss31_f2_j9_portal
#print axioms BB25_32_Proofs.lprss31_f2_visit1_return
#print axioms BB25_32_Proofs.lprss31_f2_visit2_halt

-- Champion 4: LPRSS26_F4 (11 + 2 concrete end-to-end Pass 1 theorems)
#print axioms BB25_32_Proofs.lprss26_f4_parsed
#print axioms BB25_32_Proofs.lprss26_f4_well_formed
#print axioms BB25_32_Proofs.lprss26_f4_sim_core
#print axioms BB25_32_Proofs.lprss26_f4_left_wall_invariant
#print axioms BB25_32_Proofs.lprss26_f4_pass_exit_left_wall
#print axioms BB25_32_Proofs.lprss26_f4_boot
#print axioms BB25_32_Proofs.lprss26_f4_j9_portal
#print axioms BB25_32_Proofs.lprss26_f4_visit1_return
#print axioms BB25_32_Proofs.lprss26_f4_visit2_return
#print axioms BB25_32_Proofs.lprss26_f4_visit3_return
#print axioms BB25_32_Proofs.lprss26_f4_visit4_halt
#print axioms BB25_32_Proofs.lprss26_f4_blank_to_pass2_lifted
#print axioms BB25_32_Proofs.lprss26_f4_blank_to_pass2_exact_1629

-- Champion 5: LPRSS29_F4 (11)
#print axioms BB25_32_Proofs.lprss29_f4_parsed
#print axioms BB25_32_Proofs.lprss29_f4_well_formed
#print axioms BB25_32_Proofs.lprss29_f4_sim_core
#print axioms BB25_32_Proofs.lprss29_f4_left_wall_invariant
#print axioms BB25_32_Proofs.lprss29_f4_pass_exit_left_wall
#print axioms BB25_32_Proofs.lprss29_f4_boot
#print axioms BB25_32_Proofs.lprss29_f4_j9_portal
#print axioms BB25_32_Proofs.lprss29_f4_visit1_return
#print axioms BB25_32_Proofs.lprss29_f4_visit2_return
#print axioms BB25_32_Proofs.lprss29_f4_visit3_return
#print axioms BB25_32_Proofs.lprss29_f4_visit4_halt

-- Champion 6: LPRSS32_F4 (11)
#print axioms BB25_32_Proofs.lprss32_f4_parsed
#print axioms BB25_32_Proofs.lprss32_f4_well_formed
#print axioms BB25_32_Proofs.lprss32_f4_sim_core
#print axioms BB25_32_Proofs.lprss32_f4_left_wall_invariant
#print axioms BB25_32_Proofs.lprss32_f4_pass_exit_left_wall
#print axioms BB25_32_Proofs.lprss32_f4_boot
#print axioms BB25_32_Proofs.lprss32_f4_j9_portal
#print axioms BB25_32_Proofs.lprss32_f4_visit1_return
#print axioms BB25_32_Proofs.lprss32_f4_visit2_return
#print axioms BB25_32_Proofs.lprss32_f4_visit3_return
#print axioms BB25_32_Proofs.lprss32_f4_visit4_halt
