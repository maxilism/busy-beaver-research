-- maxilism | CC BY 4.0
-- zero-import Lean 4.36.0 proof (BB24_3_ULPRSS_PhiOmega).
-- Zero external imports, zero sorry, zero axiom, zero native_decide.
set_option maxRecDepth 400000
set_option maxHeartbeats 16000000

namespace BB24_3_ULPRSS_PhiOmega

inductive Dir where
  | L
  | R
  deriving DecidableEq, Repr

abbrev StepFn := Nat → Nat → Option (Nat × Dir × Option Nat)
abbrev SlotPred := Nat → Nat → Bool

structure Config where
  q : Nat
  left : List Nat
  cur : Nat
  right : List Nat
  deriving DecidableEq, Repr

def pushTrim (s : Nat) (xs : List Nat) : List Nat :=
  match s, xs with
  | 0, [] => []
  | _, _ => s :: xs

def moveZip (l : List Nat) (w : Nat) (r : List Nat) (d : Dir) :
    List Nat × Nat × List Nat :=
  match d with
  | Dir.L =>
    match l with
    | [] => ([], 0, pushTrim w r)
    | c :: tl => (tl, c, pushTrim w r)
  | Dir.R =>
    match r with
    | [] => (pushTrim w l, 0, [])
    | c :: tl => (pushTrim w l, c, tl)

def runNAvoid (step : StepFn) (avoid : SlotPred) : Nat → Config → Option Config
  | 0, cfg => some cfg
  | n + 1, cfg =>
    if avoid cfg.q cfg.cur then none
    else
      match step cfg.q cfg.cur with
      | some (w, d, some nq) =>
        let (l', c', r') := moveZip cfg.left w cfg.right d
        runNAvoid step avoid n ⟨nq, l', c', r'⟩
      | _ => none

def stepHaltTape (step : StepFn) (avoid : SlotPred) (cfg : Config) :
    Option (List Nat × Nat × List Nat) :=
  if avoid cfg.q cfg.cur then none
  else
    match step cfg.q cfg.cur with
    | some (w, d, none) => some (moveZip cfg.left w cfg.right d)
    | _ => none

def runNCheckTNF (step : StepFn) (Q : Nat) : Nat → Config → List Nat → Bool
  | 0, _, seen => seen.length == Q
  | n + 1, cfg, seen =>
    if seen.length == Q then true
    else
      match step cfg.q cfg.cur with
      | some (w, d, some nq) =>
        let okNew := if seen.contains nq then true else (nq == seen.length)
        if !okNew then false
        else
          let seen' := if seen.contains nq then seen else seen ++ [nq]
          let (l', c', r') := moveZip cfg.left w cfg.right d
          runNCheckTNF step Q n ⟨nq, l', c', r'⟩ seen'
      | _ => false

def checkTotal3 (step : StepFn) : Nat → Bool
  | 0 => true
  | n + 1 =>
    match step n 0, step n 1, step n 2 with
    | some _, some _, some _ => checkTotal3 step n
    | _, _, _ => false

def countHalts3 (step : StepFn) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let c0 := match step n 0 with | some (_, _, none) => 1 | _ => 0
    let c1 := match step n 1 with | some (_, _, none) => 1 | _ => 0
    let c2 := match step n 2 with | some (_, _, none) => 1 | _ => 0
    c0 + c1 + c2 + countHalts3 step n

def rep (x : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => x :: rep x n

def rep2 (a b : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => a :: b :: rep2 a b n

def rep4 (a b c d : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => a :: b :: c :: d :: rep4 a b c d n

def rep6 (a b c d e f : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => a :: b :: c :: d :: e :: f :: rep6 a b c d e f n

theorem rep_append_cons (x : Nat) (k : Nat) (ys : List Nat) :
    rep x k ++ x :: ys = rep x (k + 1) ++ ys := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change x :: (rep x m ++ x :: ys) = x :: (rep x (m + 1) ++ ys)
    rw [ih]

theorem runNAvoid_add (step : StepFn) (avoid : SlotPred) (a b : Nat) (cfg : Config) :
    runNAvoid step avoid (a + b) cfg = (runNAvoid step avoid a cfg).bind (runNAvoid step avoid b) := by
  induction a generalizing cfg with
  | zero =>
    simp [runNAvoid, Option.bind]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [runNAvoid]
    by_cases h : avoid cfg.q cfg.cur = true
    · simp [h, Option.bind]
    · simp only [h]
      cases hs : step cfg.q cfg.cur with
      | none => simp [Option.bind]
      | some tr =>
        rcases tr with ⟨w, d, nq⟩
        cases nq with
        | none => simp [Option.bind]
        | some nq' =>
          simp only [Option.bind]
          exact ih ⟨nq', (moveZip cfg.left w cfg.right d).1,
                        (moveZip cfg.left w cfg.right d).2.1,
                        (moveZip cfg.left w cfg.right d).2.2⟩

theorem runNAvoid_split (step : StepFn) (avoid : SlotPred) (n a b : Nat) (cfg : Config) (h : n = a + b) :
    runNAvoid step avoid n cfg = (runNAvoid step avoid a cfg).bind (runNAvoid step avoid b) := by
  subst h
  exact runNAvoid_add step avoid a b cfg

-- Window checker on a finite tape cell array (List Nat) for 2-cell ternary core bisimulation
def getCell (tape : List Nat) (i : Nat) : Nat :=
  match tape, i with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getCell xs n

def setCell (tape : List Nat) (i v : Nat) : List Nat :=
  match tape, i with
  | [], _ => []
  | _ :: xs, 0 => v :: xs
  | x :: xs, n + 1 => x :: setCell xs n v

-- outDir: false = left (exit at -1), true = right (exit at tape.length)
def runWinAvoid (step : StepFn) (avoid : SlotPred) :
    Nat → Nat → Nat → List Nat → Bool → Nat → List Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, q, h, tape, outRight, wantQ, wantTape =>
    let c := getCell tape h
    if avoid q c then false
    else
      match step q c with
      | some (w, d, some nq) =>
        let tape' := setCell tape h w
        match d with
        | Dir.L =>
          if h == 0 then (!outRight) && (nq == wantQ) && (tape' == wantTape)
          else runWinAvoid step avoid fuel nq (h - 1) tape' outRight wantQ wantTape
        | Dir.R =>
          if h + 1 == tape'.length then outRight && (nq == wantQ) && (tape' == wantTape)
          else runWinAvoid step avoid fuel nq (h + 1) tape' outRight wantQ wantTape
      | _ => false

def tmStep : StepFn
  | 0, 0 => some (1, Dir.R, some 1)
  | 0, 1 => some (2, Dir.R, some 1)
  | 0, 2 => some (0, Dir.L, some 17)
  | 1, 0 => some (0, Dir.R, some 2)
  | 1, 1 => some (0, Dir.R, some 3)
  | 1, 2 => some (1, Dir.R, some 4)
  | 2, 0 => some (2, Dir.L, some 1)
  | 2, 1 => some (1, Dir.R, some 2)
  | 2, 2 => some (1, Dir.L, some 1)
  | 3, 0 => some (1, Dir.R, some 11)
  | 3, 1 => some (2, Dir.L, some 22)
  | 3, 2 => some (2, Dir.R, some 2)
  | 4, 0 => some (1, Dir.R, some 22)
  | 4, 1 => some (1, Dir.R, some 13)
  | 4, 2 => some (1, Dir.R, some 5)
  | 5, 0 => some (1, Dir.R, some 6)
  | 5, 1 => some (1, Dir.R, some 5)
  | 5, 2 => some (0, Dir.R, some 10)
  | 6, 0 => some (2, Dir.L, some 7)
  | 6, 1 => some (0, Dir.L, some 8)
  | 6, 2 => some (0, Dir.L, some 8)
  | 7, 0 => some (2, Dir.L, some 9)
  | 7, 1 => some (2, Dir.R, some 8)
  | 7, 2 => some (1, Dir.L, some 15)
  | 8, 0 => some (2, Dir.R, some 6)
  | 8, 1 => some (0, Dir.L, some 7)
  | 8, 2 => some (2, Dir.L, some 9)
  | 9, 0 => some (0, Dir.L, some 0)
  | 9, 1 => some (1, Dir.L, some 12)
  | 9, 2 => some (1, Dir.L, some 6)
  | 10, 0 => some (1, Dir.R, some 3)
  | 10, 1 => some (1, Dir.R, some 10)
  | 10, 2 => some (1, Dir.R, some 10)
  | 11, 0 => some (1, Dir.R, some 6)
  | 11, 1 => some (1, Dir.R, some 16)
  | 11, 2 => some (2, Dir.R, some 11)
  | 12, 0 => some (0, Dir.L, some 15)
  | 12, 1 => some (2, Dir.R, some 4)
  | 12, 2 => some (2, Dir.R, some 4)
  | 13, 0 => some (0, Dir.R, some 4)
  | 13, 1 => some (1, Dir.R, some 4)
  | 13, 2 => some (0, Dir.L, some 14)
  | 14, 0 => some (2, Dir.L, some 4)
  | 14, 1 => some (1, Dir.L, some 14)
  | 14, 2 => some (1, Dir.L, some 9)
  | 15, 0 => some (0, Dir.R, some 16)
  | 15, 1 => some (1, Dir.R, some 7)
  | 15, 2 => some (2, Dir.R, some 18)
  | 16, 0 => some (0, Dir.R, some 11)
  | 16, 1 => some (1, Dir.R, some 11)
  | 16, 2 => some (1, Dir.L, some 23)
  | 17, 0 => some (1, Dir.R, some 0)
  | 17, 1 => some (2, Dir.R, some 0)
  | 17, 2 => some (0, Dir.R, some 1)
  | 18, 0 => some (0, Dir.L, some 18)
  | 18, 1 => some (1, Dir.L, some 18)
  | 18, 2 => some (1, Dir.L, some 19)
  | 19, 0 => some (0, Dir.L, some 20)
  | 19, 1 => some (1, Dir.L, some 19)
  | 19, 2 => some (1, Dir.L, some 19)
  | 20, 0 => some (0, Dir.L, some 14)
  | 20, 1 => some (1, Dir.R, some 21)
  | 20, 2 => some (0, Dir.R, none)
  | 21, 0 => some (0, Dir.L, some 22)
  | 21, 1 => some (2, Dir.L, some 16)
  | 21, 2 => some (1, Dir.L, some 18)
  | 22, 0 => some (0, Dir.R, some 20)
  | 22, 1 => some (0, Dir.R, some 13)
  | 22, 2 => some (0, Dir.R, some 20)
  | 23, 0 => some (0, Dir.L, some 23)
  | 23, 1 => some (1, Dir.L, some 23)
  | 23, 2 => some (1, Dir.R, some 20)
  | _, _ => none

def isDead : SlotPred := fun _ _ => false

def isBoot : SlotPred := fun _ _ => false

def isRefl : SlotPred
  | 0, 0 => true
  | 0, 1 => true
  | 0, 2 => true
  | 1, 0 => true
  | 1, 1 => true
  | 1, 2 => true
  | 2, 0 => true
  | 2, 1 => true
  | 2, 2 => true
  | 3, 0 => true
  | 3, 1 => true
  | 3, 2 => true
  | 4, 2 => true
  | 5, 0 => true
  | 5, 1 => true
  | 5, 2 => true
  | 9, 0 => true
  | 10, 0 => true
  | 10, 1 => true
  | 10, 2 => true
  | 17, 0 => true
  | 17, 1 => true
  | 17, 2 => true
  | 20, 2 => true
  | _, _ => false

def isBadCore : SlotPred := fun q s => isDead q s || isBoot q s

def checkAllCoreWins : Bool :=
  runWinAvoid tmStep isBadCore 6 6 1 [1, 0] false 6 [1, 2] &&
  runWinAvoid tmStep isBadCore 6 6 1 [1, 1] false 7 [0, 0] &&
  runWinAvoid tmStep isBadCore 6 6 1 [1, 2] false 7 [0, 0] &&
  runWinAvoid tmStep isBadCore 6 7 1 [1, 0] false 12 [1, 2] &&
  runWinAvoid tmStep isBadCore 12 7 1 [1, 1, 0, 0] false 19 [1, 1, 1, 2] &&
  runWinAvoid tmStep isBadCore 12 7 1 [1, 2, 0, 0] false 19 [1, 1, 1, 2] &&
  runWinAvoid tmStep isBadCore 6 12 1 [0, 0] true 11 [0, 0] &&
  runWinAvoid tmStep isBadCore 6 12 1 [1, 0] false 12 [1, 2] &&
  runWinAvoid tmStep isBadCore 6 12 1 [1, 1] true 4 [1, 2] &&
  runWinAvoid tmStep isBadCore 6 12 1 [1, 2] true 4 [1, 2] &&
  runWinAvoid tmStep isBadCore 6 4 0 [0, 0] true 20 [1, 0] &&
  runWinAvoid tmStep isBadCore 6 4 0 [1, 1] true 4 [1, 1] &&
  runWinAvoid tmStep isBadCore 6 4 0 [1, 0] true 4 [1, 0] &&
  runWinAvoid tmStep isBadCore 6 4 0 [1, 2] false 14 [1, 0] &&
  runWinAvoid tmStep isBadCore 6 14 1 [0, 0] true 20 [1, 0] &&
  runWinAvoid tmStep isBadCore 6 14 1 [1, 1] false 14 [1, 1] &&
  runWinAvoid tmStep isBadCore 6 14 1 [1, 0] false 14 [1, 0] &&
  runWinAvoid tmStep isBadCore 6 14 1 [1, 2] false 12 [1, 1] &&
  runWinAvoid tmStep isBadCore 6 20 0 [0, 0] false 14 [0, 0] &&
  runWinAvoid tmStep isBadCore 6 20 0 [1, 1] true 11 [1, 2] &&
  runWinAvoid tmStep isBadCore 6 20 0 [1, 0] true 4 [0, 0] &&
  runWinAvoid tmStep isBadCore 6 20 0 [1, 2] false 18 [1, 1] &&
  runWinAvoid tmStep isBadCore 6 11 0 [0, 0] false 6 [1, 2] &&
  runWinAvoid tmStep isBadCore 6 11 0 [1, 1] true 11 [1, 1] &&
  runWinAvoid tmStep isBadCore 6 11 0 [1, 0] true 11 [1, 0] &&
  runWinAvoid tmStep isBadCore 6 11 0 [1, 2] false 23 [1, 1] &&
  runWinAvoid tmStep isBadCore 6 23 1 [1, 1] false 23 [1, 1] &&
  runWinAvoid tmStep isBadCore 6 23 1 [1, 0] false 23 [1, 0] &&
  runWinAvoid tmStep isBadCore 6 23 1 [1, 2] true 20 [1, 1] &&
  runWinAvoid tmStep isBadCore 6 18 1 [1, 1] false 18 [1, 1] &&
  runWinAvoid tmStep isBadCore 6 18 1 [1, 0] false 18 [1, 0] &&
  runWinAvoid tmStep isBadCore 6 18 1 [1, 2] false 19 [1, 1] &&
  runWinAvoid tmStep isBadCore 6 19 1 [1, 1] false 19 [1, 1] &&
  runWinAvoid tmStep isBadCore 6 19 1 [1, 2] false 19 [1, 1] &&
  runWinAvoid tmStep isBadCore 6 19 1 [1, 0] true 4 [0, 0]

def blankCfg : Config := ⟨0, [], 0, []⟩

theorem total_table : checkTotal3 tmStep 24 = true := by rfl
theorem unique_halt : countHalts3 tmStep 24 = 1 := by rfl
theorem canonical_1RB : tmStep 0 0 = some (1, Dir.R, some 1) := by rfl
theorem all_35_core_windows_ok : checkAllCoreWins = true := by rfl
theorem strict_tnf_all_24 : runNCheckTNF tmStep 24 160 blankCfg [0] = true := by rfl

def cfg_pass0_end : Config := ⟨0, [], 1, [0, 2, 0, 0, 1, 2]⟩
theorem step_pass0_end : runNAvoid tmStep isDead 22 blankCfg = some cfg_pass0_end := by rfl
theorem reach_pass0_end : runNAvoid tmStep isDead 22 blankCfg = some cfg_pass0_end := step_pass0_end

def cfg_pass1_end : Config := ⟨0, [], 2, [0, 2, 0, 0, 1, 2, 1, 2, 1, 2]⟩
theorem step_pass1_end : runNAvoid tmStep isDead 50 cfg_pass0_end = some cfg_pass1_end := by rfl
theorem reach_pass1_end : runNAvoid tmStep isDead 72 blankCfg = some cfg_pass1_end := by
  rw [runNAvoid_split tmStep isDead 72 22 50 blankCfg (by omega)]
  rw [reach_pass0_end]
  exact step_pass1_end

def cfg_pass2_end : Config := ⟨0, [1], 1, [0, 2, 0, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2]⟩
theorem step_pass2_end : runNAvoid tmStep isDead 558 cfg_pass1_end = some cfg_pass2_end := by rfl
theorem reach_pass2_end : runNAvoid tmStep isDead 630 blankCfg = some cfg_pass2_end := by
  rw [runNAvoid_split tmStep isDead 630 72 558 blankCfg (by omega)]
  rw [reach_pass1_end]
  exact step_pass2_end

def cfg_pass3_launch : Config := ⟨6, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 2, 1], 1, [1, 2]⟩
theorem step_pass3_launch : runNAvoid tmStep isDead 38 cfg_pass2_end = some cfg_pass3_launch := by rfl
theorem reach_pass3_launch : runNAvoid tmStep isDead 668 blankCfg = some cfg_pass3_launch := by
  rw [runNAvoid_split tmStep isDead 668 630 38 blankCfg (by omega)]
  rw [reach_pass2_end]
  exact step_pass3_launch

def roStart (l : List Nat) : Nat → Config
  | 0 => ⟨10, l, 0, []⟩
  | k + 1 => ⟨10, l, 1, 2 :: rep2 1 2 k⟩

theorem ro_sweep (k : Nat) :
    ∀ (l : List Nat),
    runNAvoid tmStep isDead (2 * k) (roStart l k) = some ⟨10, rep2 1 1 k ++ l, 0, []⟩ := by
  induction k with
  | zero =>
    intro l; rfl
  | succ m ih =>
    intro l
    have hs : 2 * (m + 1) = 2 + 2 * m := by omega
    rw [runNAvoid_split tmStep isDead (2 * (m + 1)) 2 (2 * m) (roStart l (m + 1)) hs]
    cases m with
    | zero =>
      change runNAvoid tmStep isDead 0 ⟨10, 1 :: 1 :: l, 0, []⟩ = some ⟨10, 1 :: 1 :: l, 0, []⟩
      rfl
    | succ m' =>
      have h2 : runNAvoid tmStep isDead 2 (roStart l (m' + 2)) = some (roStart (1 :: 1 :: l) (m' + 1)) := by
        rfl
      rw [h2]
      simp only [Option.bind]
      rw [ih (1 :: 1 :: l)]
      have hrep : ∀ n (xs : List Nat), rep2 1 1 n ++ 1 :: 1 :: xs = rep2 1 1 (n + 1) ++ xs := by
        intro n; induction n with
        | zero => intro xs; rfl
        | succ j ihj =>
          intro xs
          change 1 :: 1 :: (rep2 1 1 j ++ 1 :: 1 :: xs) = 1 :: 1 :: (rep2 1 1 (j + 1) ++ xs)
          rw [ihj]
      rw [hrep (m' + 1) l]

-- Helper for appending O # = 1 1 1 2 from R_O at 0 and entering S0:1 at cell 2(K+2)-1!
-- Exact steps: 1 (R_O->APP) + 1 (APP->P:0) + 5 (P:0 writes #=12 -> S0:1) = 7 steps!
theorem ro_append_ohash (l : List Nat) :
    runNAvoid tmStep isDead 7 ⟨10, l, 0, []⟩ = some ⟨6, 1 :: l, 1, [1, 2]⟩ := by
  rfl

-- Helper: gadget from C0 (at -3, writing w in {1,2}) over [0, 2, 0, 0] -> [0, 0, 1, 1] (10 steps) + R_C on [1,2] (2 steps) = 12 steps!
theorem gadget_from_c0 (c1 : Nat) (w : Nat) (hw : w = 1 ∨ w = 2) (k : Nat) :
    runNAvoid tmStep isDead 12
      ⟨1, w :: pushTrim c1 [], 0, 2 :: 0 :: 0 :: 1 :: 2 :: rep2 1 2 k⟩ =
      some (roStart (0 :: 1 :: 1 :: 1 :: 0 :: 0 :: w :: pushTrim c1 []) k) := by
  rcases hw with rfl | rfl <;> (cases k <;> rfl)

-- Universal ALL-K reflection theorem for ALL 6 active counter transitions!
-- Input at end of pass: HE (9) at cell -2 (0), left = [b, c1], right = [2, 0, 0] ++ #^(k+1) = [2, 0, 0, 1, 2] ++ rep2 1 2 k.
-- Output: S0:1 (6) immediately left of final # = [1, 2], with O C O^(k+1) written and counter incremented, ZERO left debris!
theorem reflect_no_carry (c1 b nb : Nat) (hbn : (b = 0 ∧ nb = 1) ∨ (b = 1 ∧ nb = 2)) (k : Nat) :
    runNAvoid tmStep isDead (2 * k + 21)
      ⟨9, pushTrim b (pushTrim c1 []), 0, 2 :: 0 :: 0 :: 1 :: 2 :: rep2 1 2 k⟩ =
      some ⟨6, 1 :: rep2 1 1 k ++ 0 :: 1 :: 1 :: 1 :: 0 :: 0 :: nb :: pushTrim c1 [], 1, [1, 2]⟩ := by
  have hs1 : 2 * k + 21 = 2 + (12 + (2 * k + 7)) := by omega
  rw [runNAvoid_split tmStep isDead (2 * k + 21) 2 (12 + (2 * k + 7)) _ hs1]
  have h2 : runNAvoid tmStep isDead 2 ⟨9, pushTrim b (pushTrim c1 []), 0, 2 :: 0 :: 0 :: 1 :: 2 :: rep2 1 2 k⟩ =
      some ⟨1, nb :: pushTrim c1 [], 0, 2 :: 0 :: 0 :: 1 :: 2 :: rep2 1 2 k⟩ := by
    rcases hbn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (cases c1 <;> rfl)
  rw [h2]; simp only [Option.bind]
  rw [runNAvoid_split tmStep isDead (12 + (2 * k + 7)) 12 (2 * k + 7) _ rfl]
  have hnb : nb = 1 ∨ nb = 2 := by rcases hbn with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  rw [gadget_from_c0 c1 nb hnb k]; simp only [Option.bind]
  rw [runNAvoid_split tmStep isDead (2 * k + 7) (2 * k) 7 _ rfl]
  rw [ro_sweep k]; simp only [Option.bind]
  exact ro_append_ohash _

theorem reflect_carry (c1 nc1 : Nat) (hc : (c1 = 0 ∧ nc1 = 1) ∨ (c1 = 1 ∧ nc1 = 2)) (k : Nat) :
    runNAvoid tmStep isDead (2 * k + 23)
      ⟨9, 2 :: pushTrim c1 [], 0, 2 :: 0 :: 0 :: 1 :: 2 :: rep2 1 2 k⟩ =
      some ⟨6, 1 :: rep2 1 1 k ++ 0 :: 1 :: 1 :: 1 :: 0 :: 0 :: 1 :: nc1 :: [], 1, [1, 2]⟩ := by
  have hs1 : 2 * k + 23 = 4 + (12 + (2 * k + 7)) := by omega
  rw [runNAvoid_split tmStep isDead (2 * k + 23) 4 (12 + (2 * k + 7)) _ hs1]
  have h4 : runNAvoid tmStep isDead 4 ⟨9, 2 :: pushTrim c1 [], 0, 2 :: 0 :: 0 :: 1 :: 2 :: rep2 1 2 k⟩ =
      some ⟨1, 1 :: pushTrim nc1 [], 0, 2 :: 0 :: 0 :: 1 :: 2 :: rep2 1 2 k⟩ := by
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rw [h4]; simp only [Option.bind]
  rw [runNAvoid_split tmStep isDead (12 + (2 * k + 7)) 12 (2 * k + 7) _ rfl]
  rw [gadget_from_c0 nc1 1 (Or.inl rfl) k]; simp only [Option.bind]
  rw [runNAvoid_split tmStep isDead (2 * k + 7) (2 * k) 7 _ rfl]
  rw [ro_sweep k]; simp only [Option.bind]
  have hp : pushTrim nc1 [] = [nc1] := by rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  rw [hp]
  exact ro_append_ohash _

-- Universal CLEAN ZERO-DEBRIS HALT theorem for ALL right tails (ALL K >= 1)!
-- From counter (2, 2) + stray 2 at -1 + [0, 0] ++ tail: halts in 14 steps with ZERO left debris!
theorem clean_halt_all_K (tail : List Nat) :
    (runNAvoid tmStep isDead 13 ⟨9, [2, 2], 0, 2 :: 0 :: 0 :: tail⟩).bind
      (stepHaltTape tmStep isDead) =
      some ([], 0, 0 :: tail) := by
  rfl

#print axioms total_table
#print axioms unique_halt
#print axioms canonical_1RB
#print axioms strict_tnf_all_24
#print axioms all_35_core_windows_ok
#print axioms reach_pass3_launch
#print axioms reflect_no_carry
#print axioms reflect_carry
#print axioms clean_halt_all_K

end BB24_3_ULPRSS_PhiOmega
