/-
  R4Activity.lean
  Complete, constructive, kernel-checked Lean 4.16 proof of synchronized multi-machine
  activity boosts on `P6_G64` (`BB(9, 2)`), with IDENTICAL final `StdCfg` (identical state,
  absolute integer head coordinate, and `Int → Bool` tape, hence identical final ones
  `σ = σ(P6_G64)` — activity/steps `S(9, 2)` ONLY, NOT a productivity `Σ` win!).

  Proved unconditionally for ALL SIX synchronized machines simultaneously:
    1. `P6_G64`   : 1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH---  (n)
    2. `P6_B0`    : B0=1LA                                                           (n + 2*b0)
    3. `P6_232`   : G0=1LC                                                           (n + 2*g0)
    4. `P6_B0_G0` : B0=1LA, G0=1LC                                                   (n + 2*b0 + 2*g0)
    5. `R3_1`     : C1=0LD, D1=0LI, H1=0RF                                           (n + 6*d1)
    6. `R4_1`     : B0=1LA, C1=0LD, D1=0LI, H1=0RF                                   (n + 2*b0 + 6*d1)

  Compiled directly against the pinned `bb9-gt-g64-lean` checkout (`a32b046`) without
  modifying any upstream file.
-/
import BB9.Main

namespace BB9.R4Activity

open BB9

/-! ### 1. Machine Definitions & Table Strings -/

def P6_B0 : TM
  | Q.B, false => some (b1, Dir.L, Q.A)
  | q, b       => P6_G64 q b

def P6_232 : TM
  | Q.G, false => some (b1, Dir.L, Q.C)
  | q, b       => P6_G64 q b

def P6_B0_G0 : TM
  | Q.B, false => some (b1, Dir.L, Q.A)
  | Q.G, false => some (b1, Dir.L, Q.C)
  | q, b       => P6_G64 q b

def R3_1 : TM
  | Q.C, true  => some (b0, Dir.L, Q.D)
  | Q.D, true  => some (b0, Dir.L, Q.I)
  | Q.H, true  => some (b0, Dir.R, Q.F)
  | q, b       => P6_G64 q b

def R4_1 : TM
  | Q.B, false => some (b1, Dir.L, Q.A)
  | Q.C, true  => some (b0, Dir.L, Q.D)
  | Q.D, true  => some (b0, Dir.L, Q.I)
  | Q.H, true  => some (b0, Dir.R, Q.F)
  | q, b       => P6_G64 q b

theorem P6_B0_table : fmtTM P6_B0 =
    "1RC1RA_1LA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH---" := rfl

theorem P6_232_table : fmtTM P6_232 =
    "1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_1LC0RA_1LG0LI_1LH---" := rfl

theorem P6_B0_G0_table : fmtTM P6_B0_G0 =
    "1RC1RA_1LA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_1LC0RA_1LG0LI_1LH---" := rfl

theorem R3_1_table : fmtTM R3_1 =
    "1RC1RA_1RA0RG_0RD0LD_0LE0LI_0LF1LE_1RB1LF_0LD0RA_1LG0RF_1LH---" := rfl

theorem R4_1_table : fmtTM R4_1 =
    "1RC1RA_1LA0RG_0RD0LD_0LE0LI_0LF1LE_1RB1LF_0LD0RA_1LG0RF_1LH---" := rfl

/-! ### 2. Textbook `StdSteps` Helpers & Exact 6-Machine Synchronization Predicate -/

private def dirShift : Dir → Int
  | Dir.R => 1
  | Dir.L => -1

theorem stdSteps_trans {M : TM} {n m : Nat} {a b c : StdCfg}
    (p : StdSteps M n a b) (s : StdSteps M m b c) : StdSteps M (n + m) a c := by
  induction p with
  | refl => simpa using s
  | step z _ ih => rw [Nat.succ_add]; exact .step z (ih s)

theorem stripPrefix {M : TM} {p a b} (pre : StdSteps M p a b) {n c}
    (run : StdSteps M n a c) (halt : stdHalted M c) :
    ∃ r, n = p + r ∧ StdSteps M r b c := by
  induction pre generalizing n with
  | refl => exact ⟨n, by omega, run⟩
  | @step p a d b hs _ ih =>
    cases run with
    | refl => simp [stdHalted, hs] at halt
    | @step n _ d' _ hs' tailRun =>
      have h : d = d' := Option.some.inj (hs.symm.trans hs')
      subst d'
      obtain ⟨r, hr, ht⟩ := ih tailRun
      exact ⟨r, by omega, ht⟩

theorem terminal_unique {M : TM} {a c d n m}
    (h1 : StdSteps M n a c) (t1 : stdHalted M c)
    (h2 : StdSteps M m a d) (t2 : stdHalted M d) : n = m ∧ c = d := by
  obtain ⟨r, hr, tailRun⟩ := stripPrefix h1 h2 t2
  cases tailRun with
  | refl => exact ⟨by omega, rfl⟩
  | step hs _ => simp [stdHalted, hs] at t1

private theorem halted_all_of_I1 {c : Cfg} (hq : c.state = Q.I) (hb : c.cur = b1) (h : Int) :
    stdHalted P6_G64 (toStd h c) ∧
    stdHalted P6_B0 (toStd h c) ∧
    stdHalted P6_232 (toStd h c) ∧
    stdHalted P6_B0_G0 (toStd h c) ∧
    stdHalted R3_1 (toStd h c) ∧
    stdHalted R4_1 (toStd h c) := by
  rcases c with ⟨q, l, cur, r⟩
  dsimp at hq hb; subst hq; subst hb
  exact ⟨by simp [stdHalted, stdStep, toStd, P6_G64, b1],
         by simp [stdHalted, stdStep, toStd, P6_B0, P6_G64, b1],
         by simp [stdHalted, stdStep, toStd, P6_232, P6_G64, b1],
         by simp [stdHalted, stdStep, toStd, P6_B0_G0, P6_G64, b1],
         by simp [stdHalted, stdStep, toStd, R3_1, P6_G64, b1],
         by simp [stdHalted, stdStep, toStd, R4_1, P6_G64, b1]⟩

private theorem step_toStd_exact (tm : TM) (h : Int) (c c' : Cfg) (w : Sym) (d : Dir) (q' : Q)
    (htr : tm c.state c.cur = some (w, d, q'))
    (hs : step tm c = some c') :
    stdStep tm (toStd h c) = some (toStd (h + dirShift d) c') := by
  obtain ⟨h', hh⟩ := step_toStd tm h c c' hs
  suffices hp : h' = h + dirShift d by simpa only [hp] using hh
  unfold stdStep toStd at hh
  simp only [↓reduceIte, htr, Option.some.injEq] at hh
  have z := congrArg StdCfg.head hh
  dsimp only at z
  cases d <;> simp [dirShift] at z ⊢ <;> omega

private theorem winStep_stdStep (tm : TM) (w w' : WinCfg) (hw : winStep tm w = some w')
    (L R : Side) (h : Int) :
    stdStep tm (toStd h ⟨w.state, w.left ++ₛ L, w.cur, w.right ++ₛ R⟩) =
      some (toStd (h + ((w'.left.length : Int) - (w.left.length : Int)))
        ⟨w'.state, w'.left ++ₛ L, w'.cur, w'.right ++ₛ R⟩) := by
  have hs := winStep_sound tm w w' hw L R
  cases htr : tm w.state w.cur with
  | none => simp [winStep, htr] at hw
  | some tr =>
    rcases tr with ⟨v, d, q'⟩
    have h1 := step_toStd_exact tm h _ _ v d q' htr hs
    suffices hp : h + dirShift d = h + ((w'.left.length : Int) - (w.left.length : Int)) by
      simpa only [hp] using h1
    cases d with
    | R =>
      cases hr : w.right with
      | nil => simp [winStep, htr, hr] at hw
      | cons r rs =>
        simp only [winStep, htr, hr, Option.some.injEq] at hw
        subst w'; simp [dirShift]; omega
    | L =>
      cases hl : w.left with
      | nil => simp [winStep, htr, hl] at hw
      | cons l ls =>
        simp only [winStep, htr, hl, Option.some.injEq] at hw
        subst w'; simp [dirShift, hl]; omega

theorem winRun_stdSteps (tm : TM) (n : Nat) (w w' : WinCfg) (hw : winRun tm n w = some w')
    (L R : Side) (h : Int) :
    StdSteps tm n
      (toStd h ⟨w.state, w.left ++ₛ L, w.cur, w.right ++ₛ R⟩)
      (toStd (h + ((w'.left.length : Int) - (w.left.length : Int)))
        ⟨w'.state, w'.left ++ₛ L, w'.cur, w'.right ++ₛ R⟩) := by
  induction n generalizing w h with
  | zero =>
    simp only [winRun, Option.some.injEq] at hw
    subst w'
    have hz : h + ((w.left.length : Int) - (w.left.length : Int)) = h := by omega
    rw [hz]
    exact .refl _
  | succ n ih =>
    unfold winRun at hw
    cases hs : winStep tm w with
    | none => simp [hs] at hw
    | some w1 =>
      simp only [hs] at hw
      have h1 := winStep_stdStep tm w w1 hs L R h
      have h2 := ih w1 hw (h + ((w1.left.length : Int) - (w.left.length : Int)))
      have heq : h + ((w1.left.length : Int) - (w.left.length : Int)) +
          ((w'.left.length : Int) - (w1.left.length : Int)) =
          h + ((w'.left.length : Int) - (w.left.length : Int)) := by omega
      rw [heq] at h2
      exact .step h1 h2

/-- Exact 6-machine synchronized execution from `a` to `b` with common head shift `dh : Int`. -/
def SyncExact (a b : Cfg) (n b0 g0 d1 : Nat) (dh : Int) : Prop :=
  ∀ h : Int,
    StdSteps P6_G64   n                      (toStd h a) (toStd (h + dh) b) ∧
    StdSteps P6_B0    (n + 2 * b0)           (toStd h a) (toStd (h + dh) b) ∧
    StdSteps P6_232   (n + 2 * g0)           (toStd h a) (toStd (h + dh) b) ∧
    StdSteps P6_B0_G0 (n + 2 * b0 + 2 * g0)  (toStd h a) (toStd (h + dh) b) ∧
    StdSteps R3_1     (n + 6 * d1)           (toStd h a) (toStd (h + dh) b) ∧
    StdSteps R4_1     (n + 2 * b0 + 6 * d1)  (toStd h a) (toStd (h + dh) b)

/-- Quantified synchronized execution tracking:
    - `lb_3b0 ≤ 3 * b0`
    - `lb_g0 ≤ g0`
    - `2 * g0 + surplus ≤ 6 * d1 + deficit` -/
def SyncB (lb_3b0 lb_g0 surplus deficit : Nat) (a b : Cfg) : Prop :=
  ∃ n b0 g0 d1 dh,
    lb_3b0 ≤ 3 * b0 ∧ lb_g0 ≤ g0 ∧ 2 * g0 + surplus ≤ 6 * d1 + deficit ∧
    SyncExact a b n b0 g0 d1 dh

abbrev Sync (a b : Cfg) : Prop := SyncB 0 0 0 0 a b

private theorem SyncB.refl (c : Cfg) : Sync c c := by
  refine ⟨0, 0, 0, 0, 0, by omega, by omega, by omega, fun h => ?_⟩
  simp only [Int.add_zero, Nat.mul_zero, Nat.add_zero]
  exact ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩

private theorem SyncB.weaken {b1 g1 s1 m1 b2 g2 s2 m2 : Nat} {a c : Cfg}
    (hb : b2 ≤ b1) (hg : g2 ≤ g1) (hsm : s2 + m1 ≤ s1 + m2)
    (h : SyncB b1 g1 s1 m1 a c) : SyncB b2 g2 s2 m2 a c := by
  obtain ⟨n, b0, g0, dd, dh, h1, h2, h3, hex⟩ := h
  exact ⟨n, b0, g0, dd, dh, by omega, by omega, by omega, hex⟩

private theorem SyncB.toSync {b1 g1 s1 : Nat} {a c : Cfg} (h : SyncB b1 g1 s1 0 a c) : Sync a c :=
  h.weaken (by omega) (by omega) (by omega)

private theorem SyncB.trans {b1 g1 s1 m1 b2 g2 s2 m2 : Nat} {a x c : Cfg}
    (h1 : SyncB b1 g1 s1 m1 a x) (h2 : SyncB b2 g2 s2 m2 x c) :
    SyncB (b1 + b2) (g1 + g2) (s1 + s2) (m1 + m2) a c := by
  obtain ⟨n1, bb1, gg1, dd1, dh1, hb1, hg1, hbal1, hex1⟩ := h1
  obtain ⟨n2, bb2, gg2, dd2, dh2, hb2, hg2, hbal2, hex2⟩ := h2
  refine ⟨n1 + n2, bb1 + bb2, gg1 + gg2, dd1 + dd2, dh1 + dh2, by omega, by omega, by omega, ?_⟩
  intro h
  obtain ⟨p1, q1, r1, s1', t1, u1⟩ := hex1 h
  obtain ⟨p2, q2, r2, s2', t2, u2⟩ := hex2 (h + dh1)
  have hdh : h + dh1 + dh2 = h + (dh1 + dh2) := by omega
  rw [hdh] at p2 q2 r2 s2' t2 u2
  refine ⟨stdSteps_trans p1 p2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show n1 + n2 + 2 * (bb1 + bb2) = (n1 + 2 * bb1) + (n2 + 2 * bb2) by omega]
    exact stdSteps_trans q1 q2
  · rw [show n1 + n2 + 2 * (gg1 + gg2) = (n1 + 2 * gg1) + (n2 + 2 * gg2) by omega]
    exact stdSteps_trans r1 r2
  · rw [show n1 + n2 + 2 * (bb1 + bb2) + 2 * (gg1 + gg2) =
        (n1 + 2 * bb1 + 2 * gg1) + (n2 + 2 * bb2 + 2 * gg2) by omega]
    exact stdSteps_trans s1' s2'
  · rw [show n1 + n2 + 6 * (dd1 + dd2) = (n1 + 6 * dd1) + (n2 + 6 * dd2) by omega]
    exact stdSteps_trans t1 t2
  · rw [show n1 + n2 + 2 * (bb1 + bb2) + 6 * (dd1 + dd2) =
        (n1 + 2 * bb1 + 6 * dd1) + (n2 + 2 * bb2 + 6 * dd2) by omega]
    exact stdSteps_trans u1 u2

private theorem SyncB.of_win (n b0 g0 d1 : Nat) (w w' : WinCfg)
    (hp6  : winRun P6_G64   n                      w = some w')
    (hb0  : winRun P6_B0    (n + 2 * b0)           w = some w')
    (hg0  : winRun P6_232   (n + 2 * g0)           w = some w')
    (hbg  : winRun P6_B0_G0 (n + 2 * b0 + 2 * g0)  w = some w')
    (hr3  : winRun R3_1     (n + 6 * d1)           w = some w')
    (hr4  : winRun R4_1     (n + 2 * b0 + 6 * d1)  w = some w')
    (L R : Side) :
    SyncB (3 * b0) g0 (6 * d1) (2 * g0)
      ⟨w.state, w.left ++ₛ L, w.cur, w.right ++ₛ R⟩
      ⟨w'.state, w'.left ++ₛ L, w'.cur, w'.right ++ₛ R⟩ :=
  ⟨n, b0, g0, d1, (w'.left.length : Int) - (w.left.length : Int),
   Nat.le_refl _, Nat.le_refl _, by omega, fun h =>
    ⟨winRun_stdSteps P6_G64   n                      w w' hp6 L R h,
     winRun_stdSteps P6_B0    (n + 2 * b0)           w w' hb0 L R h,
     winRun_stdSteps P6_232   (n + 2 * g0)           w w' hg0 L R h,
     winRun_stdSteps P6_B0_G0 (n + 2 * b0 + 2 * g0)  w w' hbg L R h,
     winRun_stdSteps R3_1     (n + 6 * d1)           w w' hr3 L R h,
     winRun_stdSteps R4_1     (n + 2 * b0 + 6 * d1)  w w' hr4 L R h⟩⟩

private theorem sync_single_common (a b : Cfg) (w : Sym) (d : Dir) (q' : Q)
    (hp6 : P6_G64 a.state a.cur = some (w, d, q'))
    (hb0 : P6_B0 a.state a.cur = some (w, d, q'))
    (hg0 : P6_232 a.state a.cur = some (w, d, q'))
    (hbg : P6_B0_G0 a.state a.cur = some (w, d, q'))
    (hr3 : R3_1 a.state a.cur = some (w, d, q'))
    (hr4 : R4_1 a.state a.cur = some (w, d, q'))
    (sp6 : step P6_G64 a = some b)
    (sb0 : step P6_B0 a = some b)
    (sg0 : step P6_232 a = some b)
    (sbg : step P6_B0_G0 a = some b)
    (sr3 : step R3_1 a = some b)
    (sr4 : step R4_1 a = some b) :
    Sync a b :=
  ⟨1, 0, 0, 0, dirShift d, by omega, by omega, by omega, fun h =>
    ⟨.step (step_toStd_exact P6_G64   h a b w d q' hp6 sp6) (.refl _),
     .step (step_toStd_exact P6_B0    h a b w d q' hb0 sb0) (.refl _),
     .step (step_toStd_exact P6_232   h a b w d q' hg0 sg0) (.refl _),
     .step (step_toStd_exact P6_B0_G0 h a b w d q' hbg sbg) (.refl _),
     .step (step_toStd_exact R3_1     h a b w d q' hr3 sr3) (.refl _),
     .step (step_toStd_exact R4_1     h a b w d q' hr4 sr4) (.refl _)⟩⟩

/-! ### 3. Synchronized Primitive Core Rules -/

private theorem srep1_scons (b : Sym) (n : Nat) (s : Side) :
    srep [b] n (b ▸ₛ s) = b ▸ₛ srep [b] n s := by
  simpa using align_srep b [] n s

private theorem s_crA (n : Nat) (l r : Side) :
    Sync (cfgR Q.A l (srep [b1] n r)) (cfgR Q.A (srep [b1] n l) r) := by
  induction n generalizing l with
  | zero => exact SyncB.refl _
  | succ n ih =>
    simp only [srep_succ, sapp_cons, sapp_nil]
    have h1 : Sync (cfgR Q.A l (b1 ▸ₛ srep [b1] n r)) (cfgR Q.A (b1 ▸ₛ l) (srep [b1] n r)) :=
      sync_single_common _ _ b1 Dir.R Q.A rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have h2 := ih (b1 ▸ₛ l)
    rw [srep1_scons] at h2
    exact (h1.trans h2).toSync

private theorem s_crE (n : Nat) (l r : Side) :
    Sync (cfgL Q.E (srep [b1] n l) r) (cfgL Q.E l (srep [b1] n r)) := by
  induction n generalizing r with
  | zero => exact SyncB.refl _
  | succ n ih =>
    simp only [srep_succ, sapp_cons, sapp_nil]
    have h1 : Sync (cfgL Q.E (b1 ▸ₛ srep [b1] n l) r) (cfgL Q.E (srep [b1] n l) (b1 ▸ₛ r)) :=
      sync_single_common _ _ b1 Dir.L Q.E rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have h2 := ih (b1 ▸ₛ r)
    rw [srep1_scons] at h2
    exact (h1.trans h2).toSync

private theorem s_crF (n : Nat) (l r : Side) :
    Sync (cfgL Q.F (srep [b1] n l) r) (cfgL Q.F l (srep [b1] n r)) := by
  induction n generalizing r with
  | zero => exact SyncB.refl _
  | succ n ih =>
    simp only [srep_succ, sapp_cons, sapp_nil]
    have h1 : Sync (cfgL Q.F (b1 ▸ₛ srep [b1] n l) r) (cfgL Q.F (srep [b1] n l) (b1 ▸ₛ r)) :=
      sync_single_common _ _ b1 Dir.L Q.F rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have h2 := ih (b1 ▸ₛ r)
    rw [srep1_scons] at h2
    exact (h1.trans h2).toSync

private theorem s_win_E0_left (L R : Side) :
    SyncB 3 0 0 0
      (cfgR Q.E (b0 ▸ₛ L) (b0 ▸ₛ R))
      (cfgR Q.A (b1 ▸ₛ b1 ▸ₛ L) R) := by
  cases hr : R 0 with
  | false =>
    have hw := SyncB.of_win 3 1 0 0
      ⟨Q.E, [b0], b0, [b0]⟩ ⟨Q.A, [b1, b1], b0, []⟩
      rfl rfl rfl rfl rfl rfl L (stail R)
    have hR : b0 ▸ₛ stail R = R := by
      have := scons_stail R; rw [hr] at this; exact this
    simpa [cfgR, sapp, hR, hr] using hw.weaken (by omega) (by omega) (by omega)
  | true =>
    have hw := SyncB.of_win 3 1 0 0
      ⟨Q.E, [b0], b0, [b1]⟩ ⟨Q.A, [b1, b1], b1, []⟩
      rfl rfl rfl rfl rfl rfl L (stail R)
    have hR : b1 ▸ₛ stail R = R := by
      have := scons_stail R; rw [hr] at this; exact this
    simpa [cfgR, sapp, hR, hr] using hw.weaken (by omega) (by omega) (by omega)

private theorem s_win_A001_right (L R : Side) :
    SyncB 0 0 6 0
      (cfgR Q.A L (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ R))
      (cfgL Q.E (b1 ▸ₛ L) (b0 ▸ₛ b0 ▸ₛ R)) := by
  have hw := SyncB.of_win 4 0 0 1
    ⟨Q.A, [], b0, [b0, b1]⟩ ⟨Q.E, [], b1, [b0, b0]⟩
    rfl rfl rfl rfl rfl rfl L R
  simpa [cfgR, cfgL, sapp] using hw

private theorem s_win_A000_right (L R : Side) :
    Sync
      (cfgR Q.A L (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))
      (cfgL Q.F (b1 ▸ₛ L) (b0 ▸ₛ b0 ▸ₛ R)) := by
  have hw := SyncB.of_win 4 0 0 0
    ⟨Q.A, [], b0, [b0, b0]⟩ ⟨Q.F, [], b1, [b0, b0]⟩
    rfl rfl rfl rfl rfl rfl L R
  simpa [cfgR, cfgL, sapp] using hw

private theorem s_win_F011_left (L R : Side) :
    Sync
      (cfgL Q.F (b0 ▸ₛ L) (b1 ▸ₛ b1 ▸ₛ R))
      (cfgR Q.A (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) R) := by
  have h1 : Sync ⟨Q.F, L, b0, b1 ▸ₛ b1 ▸ₛ R⟩ ⟨Q.B, b1 ▸ₛ L, b1, b1 ▸ₛ R⟩ :=
    sync_single_common _ _ b1 Dir.R Q.B rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h2 : Sync ⟨Q.B, b1 ▸ₛ L, b1, b1 ▸ₛ R⟩ ⟨Q.G, b0 ▸ₛ b1 ▸ₛ L, b1, R⟩ :=
    sync_single_common _ _ b0 Dir.R Q.G rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h3 : Sync ⟨Q.G, b0 ▸ₛ b1 ▸ₛ L, b1, R⟩ (cfgR Q.A (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) R) :=
    sync_single_common _ _ b0 Dir.R Q.A rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact (h1.trans (h2.trans h3)).toSync

private theorem s_E0_F1 (l r : Side) :
    Sync (cfgL Q.E (b0 ▸ₛ b1 ▸ₛ l) r) (cfgL Q.F l (b1 ▸ₛ b0 ▸ₛ r)) := by
  have h1 : Sync ⟨Q.E, b1 ▸ₛ l, b0, r⟩ ⟨Q.F, l, b1, b0 ▸ₛ r⟩ :=
    sync_single_common _ _ b0 Dir.L Q.F rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h2 : Sync ⟨Q.F, l, b1, b0 ▸ₛ r⟩ (cfgL Q.F l (b1 ▸ₛ b0 ▸ₛ r)) :=
    sync_single_common _ _ b1 Dir.L Q.F rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact (h1.trans h2).toSync

private theorem s_F1_step (l r : Side) :
    Sync ⟨Q.F, l, b1, r⟩ (cfgL Q.F l (b1 ▸ₛ r)) :=
  sync_single_common _ _ b1 Dir.L Q.F rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ### 4. Synchronized Macro Core Rules (`MC`..`D_gen_iter`) -/

private theorem s_MC (p : Nat) (r : Side) :
    SyncB 3 0 6 0
      (cfgR Q.E const0 (b0 ▸ₛ srep [b1] p (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r)))
      (cfgR Q.E const0 (b0 ▸ₛ srep [b1] (3 + p) (b0 ▸ₛ b0 ▸ₛ r))) := by
  have h1 : SyncB 3 0 0 0
      (cfgR Q.E const0 (b0 ▸ₛ srep [b1] p (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r)))
      (cfgR Q.A (b1 ▸ₛ b1 ▸ₛ const0) (srep [b1] p (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r))) := by
    conv => arg 5; rw [const0_unfold]
    exact s_win_E0_left const0 _
  have h2 := s_crA p (b1 ▸ₛ b1 ▸ₛ const0) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r)
  have h3 := s_win_A001_right (srep [b1] p (b1 ▸ₛ b1 ▸ₛ const0)) r
  have h4 := s_crE (3 + p) const0 (b0 ▸ₛ b0 ▸ₛ r)
  have heq_l : b1 ▸ₛ srep [b1] p (b1 ▸ₛ b1 ▸ₛ const0) = srep [b1] (3 + p) const0 := by
    rw [srep1_scons b1 p (b1 ▸ₛ const0), srep1_scons b1 p const0, srep_add [b1] 3 p const0]; rfl
  rw [heq_l] at h3
  have hfin : cfgL Q.E const0 (srep [b1] (3 + p) (b0 ▸ₛ b0 ▸ₛ r)) =
              cfgR Q.E const0 (b0 ▸ₛ srep [b1] (3 + p) (b0 ▸ₛ b0 ▸ₛ r)) := by
    conv => lhs; rw [const0_unfold]
    rfl
  rw [hfin] at h4
  exact (h1.trans (h2.trans (h3.trans h4))).weaken (by omega) (by omega) (by omega)

private theorem s_MCS (q p : Nat) (r : Side) :
    SyncB (3 * q) 0 (6 * q) 0
      (cfgR Q.E const0 (b0 ▸ₛ srep [b1] p (b0 ▸ₛ b0 ▸ₛ srep [b1] q r)))
      (cfgR Q.E const0 (b0 ▸ₛ srep [b1] (3 * q + p) (b0 ▸ₛ b0 ▸ₛ r))) := by
  induction q generalizing p with
  | zero => simpa using SyncB.refl _
  | succ q ih =>
    simp only [srep_succ, sapp_cons, sapp_nil]
    have h1 := s_MC p (srep [b1] q r)
    have h2 := ih (3 + p)
    rw [show 3 * q + (3 + p) = 3 * (q + 1) + p by omega] at h2
    exact (h1.trans h2).weaken (by omega) (by omega) (by omega)

private theorem s_START (p : Nat) (r : Side) :
    SyncB 3 0 0 0
      (cfgR Q.E const0 (b0 ▸ₛ srep [b1] p (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r)))
      (cfgL Q.F (b0 ▸ₛ const0) (srep [b1] (3 + p) (b0 ▸ₛ b0 ▸ₛ r))) := by
  have h1 : SyncB 3 0 0 0
      (cfgR Q.E const0 (b0 ▸ₛ srep [b1] p (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r)))
      (cfgR Q.A (b1 ▸ₛ b1 ▸ₛ const0) (srep [b1] p (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r))) := by
    conv => arg 5; rw [const0_unfold]
    exact s_win_E0_left const0 _
  have h2 := s_crA p (b1 ▸ₛ b1 ▸ₛ const0) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r)
  have h3 := s_win_A000_right (srep [b1] p (b1 ▸ₛ b1 ▸ₛ const0)) r
  have heq_l : b1 ▸ₛ srep [b1] p (b1 ▸ₛ b1 ▸ₛ const0) = srep [b1] (3 + p) const0 := by
    rw [srep1_scons b1 p (b1 ▸ₛ const0), srep1_scons b1 p const0, srep_add [b1] 3 p const0]; rfl
  rw [heq_l] at h3
  have h4 := s_crF (3 + p) const0 (b0 ▸ₛ b0 ▸ₛ r)
  have hfin : cfgL Q.F const0 (srep [b1] (3 + p) (b0 ▸ₛ b0 ▸ₛ r)) =
              cfgL Q.F (b0 ▸ₛ const0) (srep [b1] (3 + p) (b0 ▸ₛ b0 ▸ₛ r)) := by
    conv => lhs; rw [const0_unfold]
  rw [hfin] at h4
  exact (h1.trans (h2.trans (h3.trans h4))).weaken (by omega) (by omega) (by omega)

private theorem s_FW (l : Side) (n : Nat) (r : Side) :
    Sync
      (cfgL Q.F (b0 ▸ₛ l) (srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r)))
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ r))) := by
  have hsplit : srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r) =
      b1 ▸ₛ b1 ▸ₛ srep [b1] n (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r) := by
    rw [show n + 2 = 2 + n by omega, srep_add]; rfl
  rw [hsplit]
  have h1 := s_win_F011_left l (srep [b1] n (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r))
  have h2 := s_crA n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r)
  have h3 := s_win_A000_right (srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ l)) r
  have h4 := s_crF (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ r)
  exact (h1.trans (h2.trans (h3.trans h4))).toSync

private theorem s_FWS (j : Nat) (l : Side) (n : Nat) (r : Side) :
    Sync
      (cfgL Q.F (b0 ▸ₛ l) (srep [b1] (j + (n + 1)) (srep [b0] (j + 2) r)))
      (cfgL Q.F (b0 ▸ₛ srep [b0, b1] j l) (srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ r))) := by
  induction j generalizing n r with
  | zero => simp; exact SyncB.refl _
  | succ j ih =>
    rw [show (j + 1) + (n + 1) = j + (n + 1 + 1) by omega]
    have hz : srep [b0] (j + 1 + 2) r = srep [b0] (j + 2) (b0 ▸ₛ r) := by
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, srep_succ_right]; rfl
    rw [hz]
    have h1 := ih (n + 1) (b0 ▸ₛ r)
    have h2 := s_FW (srep [b0, b1] j l) n r
    have hl : b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1] j l = b0 ▸ₛ srep [b0, b1] (j + 1) l := rfl
    rw [hl] at h2
    exact (h1.trans h2).toSync

private theorem s_TURN (l : Side) (n : Nat) (r : Side) :
    SyncB 3 0 12 0
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ r)))
      (cfgL Q.F l (b1 ▸ₛ b0 ▸ₛ srep [b1] (5 + n) (b0 ▸ₛ b0 ▸ₛ r))) := by
  have hsplit : srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ r) =
      b1 ▸ₛ b1 ▸ₛ srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ r) := by
    rw [show n + 2 = 2 + n by omega, srep_add]; rfl
  rw [hsplit]
  have h1 := s_win_F011_left (b0 ▸ₛ b1 ▸ₛ l) (srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ r))
  have h2 := s_crA n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ r)
  have h3 := s_win_A001_right (srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l)) (b1 ▸ₛ r)
  have h4 := s_crE (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r)
  have h5 := s_win_E0_left (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r))
  have h6 := s_crA (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r)
  have h7 := s_win_A001_right (srep [b1] (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l)) r
  have heq_l : b1 ▸ₛ srep [b1] (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) =
               srep [b1] (5 + n) (b0 ▸ₛ b1 ▸ₛ l) := by
    rw [srep1_scons b1 (n + 1) (b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l),
        srep1_scons b1 (n + 1) (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l),
        srep1_scons b1 (n + 1) (b0 ▸ₛ b1 ▸ₛ l),
        show 5 + n = 4 + (n + 1) by omega, srep_add [b1] 4 (n + 1)]; rfl
  rw [heq_l] at h7
  have h8 := s_crE (5 + n) (b0 ▸ₛ b1 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ r)
  have h9 := s_E0_F1 l (srep [b1] (5 + n) (b0 ▸ₛ b0 ▸ₛ r))
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans h9)))))))).weaken
    (by omega) (by omega) (by omega)

private theorem s_BW (l T : Side) :
    SyncB 0 1 0 2
      (cfgL Q.F (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (b1 ▸ₛ b0 ▸ₛ T))
      (cfgL Q.F l (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ T)) := by
  have h7 := SyncB.of_win 7 0 1 0
    ⟨Q.F, [b1, b0, b1], b0, [b1, b0]⟩ ⟨Q.F, [], b1, [b0, b1, b1, b0, b0]⟩
    rfl rfl rfl rfl rfl rfl l T
  have h1 := s_F1_step l (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ T)
  exact ((by simpa [cfgL, sapp] using h7 : SyncB 0 1 0 2 _ _).trans h1).weaken
    (by omega) (by omega) (by omega)

private theorem s_BWS (i : Nat) (l T : Side) :
    SyncB 0 i 0 (2 * i)
      (cfgL Q.F (srep [b0, b1, b0, b1] i l) (b1 ▸ₛ b0 ▸ₛ T))
      (cfgL Q.F l (b1 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] i T)) := by
  induction i generalizing T with
  | zero => simpa using SyncB.refl _
  | succ i ih =>
    simp only [srep_succ, sapp_cons, sapp_nil]
    have h1 := s_BW (srep [b0, b1, b0, b1] i l) T
    have h2 := ih (b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ T)
    have hsr : srep [b1, b1, b0, b0] i (b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ T) =
               b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] i T := by
      have := (srep_succ_right [b1, b1, b0, b0] i T).symm
      simpa [srep_succ, sapp_cons, sapp_nil] using this
    rw [hsr] at h2
    exact (h1.trans h2).weaken (by omega) (by omega) (by omega)

private theorem s_FINB (T : Side) :
    SyncB 0 1 0 2
      (cfgL Q.F const0 (b1 ▸ₛ b0 ▸ₛ T))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ T)) := by
  have h5 := SyncB.of_win 5 0 1 0
    ⟨Q.F, [b0, b0], b0, [b1, b0]⟩ ⟨Q.E, [b0], b0, [b1, b0, b0]⟩
    rfl rfl rfl rfl rfl rfl const0 T
  have hL1 : ([b0, b0] ++ₛ const0) = const0 := by
    simp only [sapp_cons, sapp_nil]; rw [← const0_unfold, ← const0_unfold]
  have hL2 : ([b0] ++ₛ const0) = const0 := by
    simp only [sapp_cons, sapp_nil]; rw [← const0_unfold]
  have h0 : cfgL Q.F const0 (b1 ▸ₛ b0 ▸ₛ T) =
      ⟨Q.F, [b0, b0] ++ₛ const0, b0, [b1, b0] ++ₛ T⟩ := by rw [hL1]; rfl
  have h1 : cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ T) =
      ⟨Q.E, [b0] ++ₛ const0, b0, [b1, b0, b0] ++ₛ T⟩ := by rw [hL2]; rfl
  rw [h0, h1]
  exact h5

private theorem s_R1ITER (tail : Side) (a : Nat) (ds : List Nat) (b : Nat) :
    SyncB (6 * a) 0 (12 * a) 0 (KcWith tail ds a b) (KcWith tail ds 0 (b + 3 * a)) := by
  unfold KcWith
  have h := s_MCS (2 * a) (2 * b + 1) (b0 ▸ₛ b0 ▸ₛ rgtWith tail ds)
  rw [show 3 * (2 * a) + (2 * b + 1) = 2 * (b + 3 * a) + 1 by omega] at h
  exact h.weaken (by omega) (by omega) (by omega)

private theorem s_R23_gen (k b : Nat) (Z : Side) (hk : k ≤ b) :
    SyncB 6 0 10 (2 * k)
      (cfgR Q.E const0 (b0 ▸ₛ srep [b1] (2 * b + 1)
        (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b0] (2 * k) (b1 ▸ₛ b1 ▸ₛ Z))))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] k
        (srep [b1] (2 * (b + 3 - k)) (b0 ▸ₛ b0 ▸ₛ Z)))) := by
  have h1 := s_START (2 * b + 1) (b0 ▸ₛ srep [b0] (2 * k) (b1 ▸ₛ b1 ▸ₛ Z))
  have heq1 : 3 + (2 * b + 1) = (2 * k + 1) + ((2 * b + 2 - 2 * k) + 1) := by omega
  have hz3 : b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b0] (2 * k) (b1 ▸ₛ b1 ▸ₛ Z) =
             srep [b0] ((2 * k + 1) + 2) (b1 ▸ₛ b1 ▸ₛ Z) := by
    rw [show (2 * k + 1) + 2 = 3 + 2 * k by omega, srep_add]; rfl
  rw [heq1, hz3] at h1
  have h2 := s_FWS (2 * k + 1) const0 (2 * b + 2 - 2 * k) (b1 ▸ₛ b1 ▸ₛ Z)
  have heq2 : (2 * b + 2 - 2 * k) + 1 = (2 * b + 1 - 2 * k) + 2 := by omega
  have hl2 : b0 ▸ₛ srep [b0, b1] (2 * k + 1) const0 =
             b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1] (2 * k) const0 := by
    rw [show 2 * k + 1 = 1 + 2 * k by omega, srep_add]; rfl
  rw [heq2, hl2] at h2
  rw [heq2] at h1
  have h3 := s_TURN (srep [b0, b1] (2 * k) const0) (2 * b + 1 - 2 * k) Z
  rw [srep_double [b0, b1] k const0] at h2 h3
  simp only [List.cons_append, List.nil_append] at h2 h3
  have h4 := s_BWS k const0 (srep [b1] (5 + (2 * b + 1 - 2 * k)) (b0 ▸ₛ b0 ▸ₛ Z))
  have h5 := s_FINB (srep [b1, b1, b0, b0] k (srep [b1] (5 + (2 * b + 1 - 2 * k)) (b0 ▸ₛ b0 ▸ₛ Z)))
  have heq5 : 5 + (2 * b + 1 - 2 * k) = 2 * (b + 3 - k) := by omega
  rw [heq5] at h3 h4 h5
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).weaken (by omega) (by omega) (by omega)

private theorem s_R2 (tail : Side) (y : Nat) (t : List Nat) (b : Nat) :
    SyncB 6 0 10 0 (KcWith tail ((y + 1) :: t) 0 b) (KcWith tail (y :: t) (b + 3) 0) := by
  have h := s_R23_gen 0 b (srep [b1] (2 * y) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t)) (Nat.zero_le b)
  unfold KcWith
  simp only [Nat.mul_zero, srep_zero, Nat.sub_zero, rgtWith] at h ⊢
  have hy : srep [b1] (2 * (y + 1)) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t) =
            b1 ▸ₛ b1 ▸ₛ srep [b1] (2 * y) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t) := by
    rw [show 2 * (y + 1) = 2 + 2 * y by omega, srep_add]; rfl
  rw [hy]
  exact h

private theorem s_R3 (tail : Side) (k y : Nat) (t : List Nat) (b : Nat) (hk : k + 1 ≤ b) :
    SyncB 6 0 8 (2 * k)
      (KcWith tail (List.replicate (k + 1) 0 ++ (y + 1) :: t) 0 b)
      (KcWith tail (List.replicate k 1 ++ (b + 2 - k) :: y :: t) 1 0) := by
  unfold KcWith
  rw [rgtWith_zeros, rgtWith_ones]
  simp only [Nat.mul_zero, srep_zero, rgtWith]
  have hy : srep [b1] (2 * (y + 1)) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t) =
            b1 ▸ₛ b1 ▸ₛ srep [b1] (2 * y) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t) := by
    rw [show 2 * (y + 1) = 2 + 2 * y by omega, srep_add]; rfl
  rw [hy]
  have h := s_R23_gen (k + 1) b (srep [b1] (2 * y) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t)) hk
  rw [show b + 3 - (k + 1) = b + 2 - k by omega] at h
  have h11 : srep [b1, b1, b0, b0] (k + 1)
      (srep [b1] (2 * (b + 2 - k)) (b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * y) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t))) =
      b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] k
      (srep [b1] (2 * (b + 2 - k)) (b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * y) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t))) := rfl
  rw [h11] at h
  exact h.weaken (by omega) (by omega) (by omega)

private theorem s_TURN4 (l : Side) (n : Nat) :
    SyncB 3 0 6 0
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ l) (srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0)))
      (cfgL Q.F (b0 ▸ₛ l) (srep [b1] (5 + n) const0)) := by
  have hsplit : srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0) =
      b1 ▸ₛ b1 ▸ₛ srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0) := by
    rw [show n + 2 = 2 + n by omega, srep_add]; rfl
  rw [hsplit]
  have h1 := s_win_F011_left (b0 ▸ₛ l) (srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0))
  have h2 := s_crA n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0)
  have h3 := s_win_A001_right (srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ l)) const0
  have h4 := s_crE (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ const0)
  have h5 := s_win_E0_left (b1 ▸ₛ b0 ▸ₛ l) (srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ const0))
  have h6 := s_crA (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ const0)
  have h7 : Sync
      (cfgR Q.A (srep [b1] (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ l)) (b0 ▸ₛ b0 ▸ₛ const0))
      (cfgL Q.F (b1 ▸ₛ srep [b1] (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ l)) const0) := by
    have hw := s_win_A000_right (srep [b1] (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ l)) const0
    have hc1 : b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ const0 = b0 ▸ₛ b0 ▸ₛ const0 :=
      congrArg (scons b0) (congrArg (scons b0) const0_unfold.symm)
    have hc2 : b0 ▸ₛ b0 ▸ₛ const0 = const0 := by
      rw [congrArg (scons b0) const0_unfold.symm, ← const0_unfold]
    conv at hw => arg 1; rw [hc1]
    conv at hw => arg 2; rw [hc2]
    exact hw
  have heq_l : b1 ▸ₛ srep [b1] (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ l) =
               srep [b1] (5 + n) (b0 ▸ₛ l) := by
    rw [srep1_scons b1 (n + 1) (b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ l),
        srep1_scons b1 (n + 1) (b1 ▸ₛ b0 ▸ₛ l),
        srep1_scons b1 (n + 1) (b0 ▸ₛ l),
        show 5 + n = 4 + (n + 1) by omega, srep_add [b1] 4 (n + 1)]; rfl
  rw [heq_l] at h7
  have h8 := s_crF (5 + n) (b0 ▸ₛ l) const0
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))).weaken
    (by omega) (by omega) (by omega)

private theorem s_FWZ (l : Side) (n : Nat) :
    Sync
      (cfgL Q.F (b0 ▸ₛ l) (srep [b1] (n + 2) const0))
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (srep [b1] (n + 1) const0)) := by
  have h := s_FW l n const0
  have hc1 : b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ const0 = const0 := by
    rw [← const0_unfold, ← const0_unfold, ← const0_unfold]
  have hc2 : b0 ▸ₛ b0 ▸ₛ const0 = const0 := by
    rw [← const0_unfold, ← const0_unfold]
  rw [hc1, hc2] at h
  exact h

private theorem s_FWZS (j : Nat) (l : Side) (n : Nat) :
    Sync
      (cfgL Q.F (b0 ▸ₛ l) (srep [b1] (j + (n + 1)) const0))
      (cfgL Q.F (b0 ▸ₛ srep [b0, b1] j l) (srep [b1] (n + 1) const0)) := by
  induction j generalizing n with
  | zero => simp; exact SyncB.refl _
  | succ j ih =>
    rw [show (j + 1) + (n + 1) = j + (n + 1 + 1) by omega]
    have h1 := ih (n + 1)
    have h2 := s_FWZ (srep [b0, b1] j l) n
    have hl : b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1] j l = b0 ▸ₛ srep [b0, b1] (j + 1) l := rfl
    rw [hl] at h2
    exact (h1.trans h2).toSync

private theorem s_END2 (l : Side) :
    SyncB 0 1 0 2
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (b1 ▸ₛ const0))
      (cfgL Q.F l (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0)) := by
  have h6 := SyncB.of_win 6 0 1 0
    ⟨Q.F, [b0, b1], b0, [b1, b0, b0, b0]⟩ ⟨Q.F, [], b1, [b0, b1, b0, b0, b0, b0]⟩
    rfl rfl rfl rfl rfl rfl l const0
  have hc : ([b1, b0, b0, b0] ++ₛ const0) = b1 ▸ₛ const0 := by
    simp only [sapp_cons, sapp_nil]; rw [← const0_unfold, ← const0_unfold, ← const0_unfold]
  have hc2 : ([b0, b1, b0, b0, b0, b0] ++ₛ const0) = b0 ▸ₛ b1 ▸ₛ const0 := by
    simp only [sapp_cons, sapp_nil]
    rw [← const0_unfold, ← const0_unfold, ← const0_unfold, ← const0_unfold]
  rw [hc, hc2] at h6
  have h1 := s_F1_step l (b0 ▸ₛ b1 ▸ₛ const0)
  exact ((by simpa [cfgL, sapp] using h6 : SyncB 0 1 0 2 _ _).trans h1).weaken
    (by omega) (by omega) (by omega)

private theorem s_FIN (L T : Side) :
    Sync
      (cfgL Q.F (b1 ▸ₛ b0 ▸ₛ L) (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ T))
      (cfgR Q.C (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) (b1 ▸ₛ T)) := by
  have h5 := SyncB.of_win 5 0 0 0
    ⟨Q.F, [b0], b1, [b1, b0, b1]⟩ ⟨Q.C, [b1, b0, b0, b1], b1, []⟩
    rfl rfl rfl rfl rfl rfl L T
  simpa [cfgL, cfgR, sapp] using h5

private theorem s_R4x (k b : Nat) (hk : k ≤ b) :
    SyncB 6 0 0 (2 * b)
      (Kc (List.replicate k 0) 0 b)
      (Ecfg k (srep [b1, b1, b0, b0] (b + 1 - k) (b1 ▸ₛ const0))) := by
  unfold Kc KcWith
  have hr : rgtWith (b1 ▸ₛ const0) (List.replicate k 0) = srep [b0] (2 * k) (b1 ▸ₛ const0) := by
    have := rgtWith_zeros (b1 ▸ₛ const0) k []
    simpa [rgtWith] using this
  rw [hr]
  simp only [Nat.mul_zero, srep_zero]
  have h1 := s_START (2 * b + 1) (b0 ▸ₛ srep [b0] (2 * k) (b1 ▸ₛ const0))
  have heq1 : 3 + (2 * b + 1) = (2 * k + 1) + ((2 * b + 2 - 2 * k) + 1) := by omega
  have hz3 : b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b0] (2 * k) (b1 ▸ₛ const0) =
             srep [b0] ((2 * k + 1) + 2) (b1 ▸ₛ const0) := by
    rw [show (2 * k + 1) + 2 = 3 + 2 * k by omega, srep_add]; rfl
  rw [heq1, hz3] at h1
  have h2 := s_FWS (2 * k + 1) const0 (2 * b + 2 - 2 * k) (b1 ▸ₛ const0)
  have heq2 : (2 * b + 2 - 2 * k) + 1 = (2 * b + 1 - 2 * k) + 2 := by omega
  have hl2 : b0 ▸ₛ srep [b0, b1] (2 * k + 1) const0 =
             b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1] (2 * k) const0 := by
    rw [show 2 * k + 1 = 1 + 2 * k by omega, srep_add]; rfl
  rw [heq2, hl2] at h2
  rw [heq2] at h1
  have h3 := s_TURN4 (b1 ▸ₛ srep [b0, b1] (2 * k) const0) (2 * b + 1 - 2 * k)
  have heq3 : 5 + (2 * b + 1 - 2 * k) = (4 + (2 * b + 1 - 2 * k)) + 1 := by omega
  rw [heq3] at h3
  have h4 := s_FWZS (4 + (2 * b + 1 - 2 * k)) (b1 ▸ₛ srep [b0, b1] (2 * k) const0) 0
  have hl4 : b0 ▸ₛ srep [b0, b1] (4 + (2 * b + 1 - 2 * k)) (b1 ▸ₛ srep [b0, b1] (2 * k) const0) =
      b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1] (3 + (2 * b + 1 - 2 * k)) (b1 ▸ₛ srep [b0, b1] (2 * k) const0) := by
    rw [show 4 + (2 * b + 1 - 2 * k) = 1 + (3 + (2 * b + 1 - 2 * k)) by omega, srep_add]; rfl
  rw [hl4] at h4
  simp only [Nat.zero_add, srep_succ, srep_zero, sapp_cons, sapp_nil] at h4
  have h5 := s_END2 (srep [b0, b1] (3 + (2 * b + 1 - 2 * k)) (b1 ▸ₛ srep [b0, b1] (2 * k) const0))
  have heq5 : 3 + (2 * b + 1 - 2 * k) = 2 * (b + 2 - k) := by omega
  rw [heq5, srep_double [b0, b1] (b + 2 - k)] at h5
  have h6 := s_BWS (b + 2 - k) (b1 ▸ₛ srep [b0, b1] (2 * k) const0) (b1 ▸ₛ const0)
  rw [srep_double [b0, b1] k const0] at h6
  simp only [List.cons_append, List.nil_append] at h6
  rw [align_srep_const0 [b1, b0, b1] k] at h6
  have heq6 : b + 2 - k = (b + 1 - k) + 1 := by omega
  conv at h6 => arg 6; rw [heq6]
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h6
  have h6_out : srep [b1, b1, b0, b0] ((b + 1 - k) + 1) (b1 ▸ₛ const0) =
      b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] (b + 1 - k) (b1 ▸ₛ const0) := rfl
  rw [h6_out] at h6
  have h5' : SyncB 0 1 0 2
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1, b0, b1] (b + 2 - k) (b1 ▸ₛ srep [b0, b1] (2 * k) const0)) (b1 ▸ₛ const0))
      (cfgL Q.F (srep [b0, b1, b0, b1] (b + 2 - k) (b1 ▸ₛ srep [b0, b1] (2 * k) const0)) (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0)) := by
    simpa [List.cons_append, List.nil_append] using h5
  rw [srep_double [b0, b1] k const0] at h5'
  simp only [List.cons_append, List.nil_append] at h5'
  rw [align_srep_const0 [b1, b0, b1] k] at h5'
  simp only [List.cons_append, List.nil_append] at h5'
  have h4' : Sync
      (cfgL Q.F (b0 ▸ₛ b1 ▸ₛ srep [b0, b1] (2 * k) const0) (srep [b1] ((4 + (2 * b + 1 - 2 * k)) + 1) const0))
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1, b0, b1] (b + 2 - k) (b1 ▸ₛ b0 ▸ₛ srep [b1, b0, b1, b0] k const0)) (b1 ▸ₛ const0)) := by
    have hl_eq : srep [b0, b1] (3 + (2 * b + 1 - 2 * k)) (b1 ▸ₛ srep [b0, b1] (2 * k) const0) =
        srep [b0, b1, b0, b1] (b + 2 - k) (b1 ▸ₛ b0 ▸ₛ srep [b1, b0, b1, b0] k const0) := by
      rw [heq5, srep_double [b0, b1] (b + 2 - k), srep_double [b0, b1] k const0]
      simp only [List.cons_append, List.nil_append]
      rw [align_srep_const0 [b1, b0, b1] k]
      rfl
    have hr_eq : srep [b1] ((4 + (2 * b + 1 - 2 * k)) + 1) const0 =
        b1 ▸ₛ srep [b1] (4 + (2 * b + 1 - 2 * k)) const0 := rfl
    rw [hr_eq, ← hl_eq]
    exact h4
  have h7 := s_FIN (srep [b1, b0, b1, b0] k const0)
                   (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] (b + 1 - k) (b1 ▸ₛ const0))
  exact (h1.trans (h2.trans (h3.trans (h4'.trans (h5'.trans (h6.trans h7)))))).weaken
    (by omega) (by omega) (by omega)

/-! ### 5. Synchronized Machine-Level List Clearing (`CH`, `CDP`, `clear_round_list`, `D_gen_iter`) -/

private def cdpB0 (m v B : Nat) : Nat :=
  if v = 0 then 0 else 2 * iter v (U m) B

private def cdpSurp (m v B : Nat) : Nat :=
  if v = 0 then 0 else 3 * iter v (U m) B + (if 2 ≤ v then 3 * (m + 1) else 0)

private theorem s_CH (tail : Side) (v : Nat) (Us : List Nat) (B : Nat) :
    SyncB (cdpB0 0 v B) 0 (cdpSurp 0 v B) 0
      (KcWith tail (v :: Us) 0 B) (KcWith tail (0 :: Us) 0 (iter v (U 0) B)) := by
  induction v generalizing B with
  | zero => simpa [cdpB0, cdpSurp] using SyncB.refl _
  | succ v ih =>
    have h1 := s_R2 tail v Us B
    have h2 := s_R1ITER tail (B + 3) (v :: Us) 0
    rw [show 0 + 3 * (B + 3) = U 0 B by rw [U_zero]; omega] at h2
    have h3 := ih (U 0 B)
    rw [← iter_succ'] at h3
    have hcomb := h1.trans (h2.trans h3)
    cases v with
    | zero =>
      have h01 : ¬ ((0 + 1 : Nat) = 0) := by omega
      have h21 : ¬ (2 ≤ (0 + 1 : Nat)) := by omega
      simp only [cdpB0, cdpSurp, iter, h01, h21, ↓reduceIte] at hcomb ⊢
      have hU : U 0 B = 3 * B + 9 := U_zero B
      exact hcomb.weaken (by omega) (by omega) (by omega)
    | succ v' =>
      have hne1 : ¬ (v' + 1 = 0) := by omega
      have hne2 : ¬ (v' + 1 + 1 = 0) := by omega
      have hge2 : 2 ≤ v' + 1 + 1 := by omega
      have hU : U 0 B = 3 * B + 9 := U_zero B
      have hit : iter (v' + 1) (U 0) (U 0 B) = iter (v' + 1 + 1) (U 0) B := (iter_succ' (v' + 1) (U 0) B).symm
      simp only [cdpB0, cdpSurp, hne1, hne2, hge2, hit, ↓reduceIte] at hcomb ⊢
      exact hcomb.weaken (by omega) (by omega) (by omega)

private def s_CDPst (tail : Side) (m : Nat) : Prop :=
  ∀ v Us B, m ≤ B →
    SyncB (cdpB0 m v B) 0 (cdpSurp m v B) 0
      (KcWith tail (List.replicate m 0 ++ v :: Us) 0 B)
      (KcWith tail (List.replicate (m + 1) 0 ++ Us) 0 (iter v (U m) B))

private theorem s_CLW_gen (tail : Side) (i : Nat) (hc : ∀ m, m ≤ i → s_CDPst tail m) :
    ∀ q m v Us B, m + q = i →
      SyncB (cdpB0 i v (W i B)) 0 (cdpSurp i v (W i B)) 0
        (KcWith tail (List.replicate m 0 ++ List.replicate q 1 ++ v :: Us) 0 (W m B))
        (KcWith tail (List.replicate (i + 1) 0 ++ Us) 0 (iter v (U i) (W i B))) := by
  intro q
  induction q with
  | zero =>
    intro m v Us B hmq
    have hmi : m = i := by omega
    subst hmi
    simp only [List.replicate_zero, List.append_nil]
    exact hc m (Nat.le_refl _) v Us (W m B) (by have := W_ge m B; omega)
  | succ q ih =>
    intro m v Us B hmq
    simp only [List.replicate_succ, List.append_assoc, List.cons_append]
    have h1 := hc m (by omega) 1 (List.replicate q 1 ++ v :: Us) (W m B)
      (by have := W_ge m B; omega)
    simp only [iter] at h1
    rw [← W_succ] at h1
    have h2 := ih (m + 1) v Us B (by omega)
    simp only [List.append_assoc] at h2
    exact (h1.trans h2).weaken (by omega) (by omega) (by omega)

private theorem s_CDP_all (tail : Side) (i : Nat) : ∀ m, m ≤ i → s_CDPst tail m := by
  induction i with
  | zero =>
    intro m hm v Us B _
    have hm0 : m = 0 := by omega
    subst hm0
    exact s_CH tail v Us B
  | succ i ih =>
    intro m hm
    by_cases hle : m ≤ i
    · exact ih m hle
    · have hmi : m = i + 1 := by omega
      subst hmi
      intro v
      induction v with
      | zero =>
        intro Us B _
        simp only [iter, cdpB0, cdpSurp]
        rw [replicate_snoc]
        exact SyncB.refl _
      | succ w ihw =>
        intro Us B hB
        have h1 := s_R3 tail i w Us B hB
        have h2 := s_R1ITER tail 1 (List.replicate i 1 ++ (B + 2 - i) :: w :: Us) 0
        have h3 := s_CLW_gen tail i ih i 0 (B + 2 - i) (w :: Us) 3 (by omega)
        simp only [List.replicate_zero, List.nil_append, W_zero] at h3
        rw [show 0 + 3 * 1 = 3 by omega] at h2
        rw [← U_succ] at h3
        have h4 := ihw Us (U (i + 1) B) (by have := U_ge (i + 1) B; omega)
        rw [← iter_succ'] at h4
        have hcomb := h1.trans (h2.trans (h3.trans h4))
        have hge2 : 2 ≤ B + 2 - i := by omega
        have hnz : ¬ (B + 2 - i = 0) := by omega
        have hU_ge : B + 1 ≤ U (i + 1) B := U_ge (i + 1) B
        have hU_eq : iter (B + 2 - i) (U i) (W i 3) = U (i + 1) B := (U_succ i B).symm
        cases w with
        | zero =>
          have h01 : ¬ ((0 + 1 : Nat) = 0) := by omega
          have h21 : ¬ (2 ≤ (0 + 1 : Nat)) := by omega
          simp only [cdpB0, cdpSurp, hge2, hnz, hU_eq, h01, h21, ↓reduceIte, iter] at hcomb ⊢
          exact hcomb.weaken (by omega) (by omega) (by omega)
        | succ w' =>
          have hw1 : ¬ (w' + 1 = 0) := by omega
          have hw2 : ¬ (w' + 1 + 1 = 0) := by omega
          have hwge2 : 2 ≤ w' + 1 + 1 := by omega
          have hit : iter (w' + 1) (U (i + 1)) (U (i + 1) B) = iter (w' + 1 + 1) (U (i + 1)) B :=
            (iter_succ' (w' + 1) (U (i + 1)) B).symm
          simp only [cdpB0, cdpSurp, hge2, hnz, hU_eq, hw1, hw2, hwge2, hit, ↓reduceIte] at hcomb ⊢
          exact hcomb.weaken (by omega) (by omega) (by omega)

private theorem s_CDP (tail : Side) (m : Nat) : s_CDPst tail m :=
  s_CDP_all tail m m (Nat.le_refl _)

private theorem s_clear_pos_prefix (tail : Side) (ps : List Nat) (hpos : ∀ d ∈ ps, 1 ≤ d)
    (m : Nat) (Us : List Nat) (B : Nat) (hB : m ≤ B) :
    ∃ B', B + ps.length ≤ B' ∧
      SyncB (if ps = [] then 0 else 2 * B') 0 (if ps = [] then 0 else 3 * B') 0
        (KcWith tail (List.replicate m 0 ++ ps ++ Us) 0 B)
        (KcWith tail (List.replicate (m + ps.length) 0 ++ Us) 0 B') := by
  induction ps generalizing m B with
  | nil =>
    refine ⟨B, by simp, ?_⟩
    simpa using SyncB.refl _
  | cons d ds ih =>
    have hd : 1 ≤ d := hpos d (by simp)
    have hdnz : ¬ (d = 0) := by omega
    cases ds with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.append_assoc, List.length_singleton]
      have h1 := s_CDP tail m d Us B hB
      let B1 := iter d (U m) B
      have hB1 : B + d ≤ B1 := iter_U_ge m d B
      refine ⟨B1, by omega, ?_⟩
      simp only [cdpB0, cdpSurp, hdnz, ↓reduceIte] at h1
      simpa using h1.weaken (by omega) (by omega) (by omega)
    | cons d' ds' =>
      have hds : ∀ x ∈ d' :: ds', 1 ≤ x := fun x hx => hpos x (by simp [hx])
      simp only [List.cons_append, List.append_assoc]
      have h1 := s_CDP tail m d (d' :: ds' ++ Us) B hB
      let B1 := iter d (U m) B
      have hB1 : B + d ≤ B1 := iter_U_ge m d B
      obtain ⟨B', hB', h2⟩ := ih hds (m + 1) B1 (by omega)
      refine ⟨B', by simp only [List.length_cons] at hB' ⊢; omega, ?_⟩
      rw [show m + (d :: d' :: ds').length = m + 1 + (d' :: ds').length by simp; omega]
      simp only [List.append_assoc] at h1 h2 ⊢
      have hcomb := h1.trans h2
      simp only [cdpB0, cdpSurp, hdnz, List.cons_ne_nil, ↓reduceIte] at hcomb ⊢
      exact hcomb.weaken (by omega) (by omega) (by omega)

private theorem s_clear_round_list (ps : List Nat) (hps_ne : 1 ≤ ps.length)
    (hpos : ∀ d ∈ ps, 1 ≤ d) (q : Nat) (hq : 1 ≤ q) (a0 : Nat) (ha0 : 1 ≤ a0) :
    let k := ps.length + 1 + q
    ∃ B_end M,
      arrow (k - 1) 3 5 ≤ B_end ∧
      k + 5 ≤ B_end ∧
      2 * B_end + 9 = 5 * 3 ^ (M + 1) ∧
      SyncB (2 * B_end) 0 (3 * B_end) 0
        (Kc (ps ++ 0 :: List.replicate q 1) a0 0)
        (Kc (List.replicate k 0) 0 B_end) := by
  intro k
  have h1 := s_R1ITER (b1 ▸ₛ const0) a0 (ps ++ 0 :: List.replicate q 1) 0
  have h1' : SyncB (6 * a0) 0 (12 * a0) 0
      (Kc (ps ++ 0 :: List.replicate q 1) a0 0)
      (Kc (List.replicate 0 0 ++ ps ++ (0 :: List.replicate q 1)) 0 (3 * a0)) := by
    simpa [Kc] using h1
  obtain ⟨B1, hB1, h2⟩ := s_clear_pos_prefix (b1 ▸ₛ const0) ps hpos 0 (0 :: List.replicate q 1) (3 * a0) (by omega)
  simp only [Nat.zero_add] at h2
  rw [replicate_snoc 0 ps.length (List.replicate q 1)] at h2
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hrep1 : List.replicate (q' + 1) 1 = List.replicate q' 1 ++ [1] := by
    have := replicate_snoc 1 q' []
    simpa using this.symm
  rw [hrep1] at h1'
  rw [hrep1, ← List.append_assoc] at h2
  have hones_pos : ∀ d ∈ List.replicate q' 1, 1 ≤ d := by
    intro d hd; rw [(List.mem_replicate.mp hd).2]; exact Nat.le_refl 1
  obtain ⟨B_mid, hB_mid, h3⟩ := s_clear_pos_prefix (b1 ▸ₛ const0) (List.replicate q' 1) hones_pos
    (ps.length + 1) [1] B1 (by omega)
  simp only [List.length_replicate] at hB_mid h3
  let j := ps.length + 1 + q'
  have hj_eq : j = k - 1 := by dsimp [j, k]; omega
  have hj_ge : 2 ≤ j := by dsimp [j]; omega
  have hBmid_ge : j + 2 ≤ B_mid := by dsimp [j]; omega
  have h4 := s_CDP (b1 ▸ₛ const0) j 1 [] B_mid (by omega)
  have h10 : ¬ ((1 : Nat) = 0) := by omega
  have h21 : ¬ (2 ≤ (1 : Nat)) := by omega
  simp only [iter, List.append_nil, cdpB0, cdpSurp, h10, h21, ↓reduceIte] at h4
  let B_end := U j B_mid
  obtain ⟨M, _, h3adic⟩ := U_pos_3adic j (by omega) B_mid (by omega)
  have hlow1 : arrow j 3 (B_mid + 3 - j) ≤ B_end := U_lower j B_mid
  have hlow5 : arrow j 3 5 ≤ B_end :=
    Nat.le_trans (arrow_mono (a := 3) (k := j) (by omega) (by omega)) hlow1
  have hlow_k : k + 5 ≤ B_end := by
    have h33 := arrow_33 j
    have h35 := arrow_mono (a := 3) (k := j) (x := 3) (y := 5) (by omega) (by omega)
    dsimp [j, k] at h33 h35 hlow5 ⊢
    omega
  refine ⟨B_end, M, ?_, hlow_k, h3adic, ?_⟩
  · rw [← hj_eq]; exact hlow5
  · rw [show k = j + 1 by dsimp [j, k]; omega, hrep1]
    exact (h1'.trans (h2.trans (h3.trans h4))).weaken (by omega) (by omega) (by omega)

private theorem s_D_gen (u : Nat) (Z : Side) :
    Sync
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] u (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (3 * u + 6) (b0 ▸ₛ b0 ▸ₛ Z))) := by
  have h1 := s_MCS u 1 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  have h2 := s_START (3 * u + 1) (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  have h3 := s_FW const0 (3 * u + 2) (b1 ▸ₛ b1 ▸ₛ Z)
  have h4 := s_TURN const0 (3 * u + 1) Z
  have h5 := s_FINB (srep [b1] (5 + (3 * u + 1)) (b0 ▸ₛ b0 ▸ₛ Z))
  rw [show 3 + (3 * u + 1) = (3 * u + 2) + 2 by omega] at h2
  rw [show (3 * u + 2) + 1 = (3 * u + 1) + 2 by omega] at h3
  rw [show 5 + (3 * u + 1) = 3 * u + 6 by omega] at h4 h5
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).weaken (by omega) (by omega) (by omega)

private theorem s_D_gen_iter (t u : Nat) (Z : Side) :
    Sync
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] u (b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * t) Z)))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (iter t (fun x => 3 * x + 6) u) (b0 ▸ₛ b0 ▸ₛ Z))) := by
  induction t generalizing u with
  | zero => exact SyncB.refl _
  | succ t ih =>
    have hsp : srep [b1] (2 * (t + 1)) Z = b1 ▸ₛ b1 ▸ₛ srep [b1] (2 * t) Z := by
      rw [show 2 * (t + 1) = 2 + 2 * t by omega, srep_add]; rfl
    rw [hsp]
    have h1 := s_D_gen u (srep [b1] (2 * t) Z)
    have h2 := ih (3 * u + 6)
    rw [← iter_succ'] at h2
    exact (h1.trans h2).toSync

/-! ### 6. Synchronized Gadget Rules (`entry_lemma`..`round_step_mod2`) -/

private theorem s_win_ENT_INIT (L R : Side) :
    SyncB 0 1 6 2
      ⟨Q.C, [b1, b0, b0, b1, b1, b0, b1] ++ₛ L, b1, [b1, b0, b0] ++ₛ R⟩
      ⟨Q.D, [b1, b1] ++ₛ L, b0, [b0, b1, b1, b1, b0, b0, b0, b0] ++ₛ R⟩ :=
  SyncB.of_win 19 0 1 1
    ⟨Q.C, [b1, b0, b0, b1, b1, b0, b1], b1, [b1, b0, b0]⟩
    ⟨Q.D, [b1, b1], b0, [b0, b1, b1, b1, b0, b0, b0, b0]⟩
    rfl rfl rfl rfl rfl rfl L R

private theorem s_win_Z_ENTRY (L R : Side) :
    SyncB 0 1 0 2
      ⟨Q.D, [b1, b1, b0, b1, b0, b1] ++ₛ L, b0, R⟩
      ⟨Q.D, [b1, b1] ++ₛ L, b0, [b0, b1, b1, b0] ++ₛ R⟩ :=
  SyncB.of_win 8 0 1 0
    ⟨Q.D, [b1, b1, b0, b1, b0, b1], b0, []⟩
    ⟨Q.D, [b1, b1], b0, [b0, b1, b1, b0]⟩
    rfl rfl rfl rfl rfl rfl L R

private theorem s_Z_ENTRY_iter (r : Nat) (L R : Side) :
    SyncB 0 r 0 (2 * r)
      ⟨Q.D, [b1, b1] ++ₛ srep [b0, b1, b0, b1] r L, b0, R⟩
      ⟨Q.D, [b1, b1] ++ₛ L, b0, srep [b0, b1, b1, b0] r R⟩ := by
  induction r generalizing R with
  | zero => simpa using SyncB.refl _
  | succ r ih =>
    simp only [srep_succ]
    have h1 : SyncB 0 1 0 2
        ⟨Q.D, [b1, b1] ++ₛ ([b0, b1, b0, b1] ++ₛ srep [b0, b1, b0, b1] r L), b0, R⟩
        ⟨Q.D, [b1, b1] ++ₛ srep [b0, b1, b0, b1] r L, b0, [b0, b1, b1, b0] ++ₛ R⟩ := by
      simpa [sapp_append] using s_win_Z_ENTRY (srep [b0, b1, b0, b1] r L) R
    have h2 := ih ([b0, b1, b1, b0] ++ₛ R)
    rw [← srep_succ_right [b0, b1, b1, b0] r R] at h2
    exact (h1.trans h2).weaken (by omega) (by omega) (by omega)

set_option maxRecDepth 200000 in
private theorem s_win_ENT_FIN (R : Side) :
    SyncB 12 1 24 2
      ⟨Q.D, [b1, b1] ++ₛ const0, b0, [b0, b1, b1, b0, b0, b1, b1, b0, b0] ++ₛ R⟩
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 13 (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))) := by
  have h := SyncB.of_win 149 4 1 4
    ⟨Q.D, [b1, b1] ++ List.replicate 12 b0, b0, [b0, b1, b1, b0, b0, b1, b1, b0, b0]⟩
    ⟨Q.E, [b0, b0, b0], b0, [b1, b0, b0] ++ List.replicate 13 b1 ++ [b0, b0, b0, b0]⟩
    rfl rfl rfl rfl rfl rfl const0 R
  have hL1 : ([b1, b1] ++ List.replicate 12 b0) ++ₛ const0 = [b1, b1] ++ₛ const0 := by
    rw [sapp_append, ← const0_eq_sapp_replicate 12]
  have hL2 : [b0, b0, b0] ++ₛ const0 = const0 := by
    simp only [sapp_cons, sapp_nil]; rw [← const0_unfold, ← const0_unfold, ← const0_unfold]
  have hR2 : ([b1, b0, b0] ++ List.replicate 13 b1 ++ [b0, b0, b0, b0]) ++ₛ R =
             b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 13 (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) := by
    rw [sapp_append, sapp_append, ← srep_singleton_eq_replicate b1 13]; rfl
  rw [hL1, hL2, hR2] at h
  exact h

private theorem s_entry_lemma (m : Nat) (R : Side) :
    SyncB 0 0 0 (2 * m) (Ecfg (m + 3) R) (Scfg m R) := by
  unfold Ecfg Scfg
  have hL : b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b1, b0, b1, b0] (m + 3) const0 =
            [b1, b0, b0, b1, b1, b0, b1] ++ₛ srep [b0, b1, b0, b1] (m + 2) const0 := by
    rw [srep_succ]
    simp only [sapp_cons, sapp_nil]
    have ha := align_srep_const0 [b1, b0, b1] (m + 2)
    simp only [List.cons_append, List.nil_append] at ha
    rw [← ha]
  have h0 : cfgR Q.C (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b1, b0, b1, b0] (m + 3) const0)
                     (b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) =
            ⟨Q.C, [b1, b0, b0, b1, b1, b0, b1] ++ₛ srep [b0, b1, b0, b1] (m + 2) const0,
             b1, [b1, b0, b0] ++ₛ R⟩ := by rw [hL]; rfl
  rw [h0]
  have h1 := s_win_ENT_INIT (srep [b0, b1, b0, b1] (m + 2) const0) R
  have h2 := s_Z_ENTRY_iter (m + 2) const0 ([b0, b1, b1, b1, b0, b0, b0, b0] ++ₛ R)
  have hR_align : srep [b0, b1, b1, b0] (m + 2) ([b0, b1, b1, b1, b0, b0, b0, b0] ++ₛ R) =
      [b0, b1, b1, b0, b0, b1, b1, b0, b0] ++ₛ
        srep [b1, b1, b0, b0] m (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) := by
    have ha := align_srep b0 [b1, b1, b0] (m + 2)
      (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)
    simp only [List.cons_append, List.nil_append] at ha
    simpa [sapp_cons, sapp_nil, srep_succ] using ha
  rw [hR_align] at h2
  have h3 := s_win_ENT_FIN (srep [b1, b1, b0, b0] m (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))
  exact (h1.trans (h2.trans h3)).weaken (by omega) (by omega) (by omega)

private theorem s_EAT_1 (L : Side) (n : Nat) (R : Side) :
    SyncB 3 0 6 0
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) (srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ R)))
      (cfgL Q.F (b0 ▸ₛ b1 ▸ₛ L) (srep [b1] (n + 5) (b0 ▸ₛ b0 ▸ₛ R))) := by
  have hsplit : srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ R) =
      b1 ▸ₛ b1 ▸ₛ srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ R) := by
    rw [show n + 2 = 2 + n by omega, srep_add]; rfl
  rw [hsplit]
  have h1 := s_win_F011_left (b0 ▸ₛ b1 ▸ₛ L) (srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ R))
  have h2 := s_crA n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ R)
  have h3 := s_win_A001_right (srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L)) (b0 ▸ₛ R)
  have h4 := s_crE (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)
  have h5 := s_win_E0_left (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) (srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))
  have h6 := s_crA (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)
  have h7 := s_win_A000_right (srep [b1] (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L)) R
  have heq_l : b1 ▸ₛ srep [b1] (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) =
               srep [b1] (n + 5) (b0 ▸ₛ b1 ▸ₛ L) := by
    rw [srep1_scons b1 (n + 1) (b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L),
        srep1_scons b1 (n + 1) (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L),
        srep1_scons b1 (n + 1) (b0 ▸ₛ b1 ▸ₛ L),
        show n + 5 = 4 + (n + 1) by omega, srep_add [b1] 4 (n + 1)]; rfl
  rw [heq_l] at h7
  have h8 := s_crF (n + 5) (b0 ▸ₛ b1 ▸ₛ L) (b0 ▸ₛ b0 ▸ₛ R)
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))).weaken
    (by omega) (by omega) (by omega)

private theorem s_TURN_ODD_core (L : Side) (n : Nat) (Z : Side) :
    Sync
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ L)
        (srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)))
      (cfgL Q.F (b1 ▸ₛ L)
        (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (n + 5) (b0 ▸ₛ b0 ▸ₛ Z))) := by
  have h1 := s_EAT_1 L n (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  have h2 := s_FWS 3 (b1 ▸ₛ L) (n + 1) (b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 + (n + 1 + 1) = n + 5 by omega] at h2
  have hz5 : srep [b0] (3 + 2) (b1 ▸ₛ b1 ▸ₛ Z) =
             b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z := rfl
  rw [hz5] at h2
  have h3 := s_TURN (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ L) n Z
  have h4 := s_BW (b1 ▸ₛ L) (srep [b1] (5 + n) (b0 ▸ₛ b0 ▸ₛ Z))
  rw [show 5 + n = n + 5 by omega] at h3 h4
  have hl2 : b0 ▸ₛ srep [b0, b1] 3 (b1 ▸ₛ L) =
             b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ L := rfl
  rw [hl2] at h2
  exact (h1.trans (h2.trans (h3.trans h4))).weaken (by omega) (by omega) (by omega)

private theorem s_TURN_ODD_to_Ecfg (m n : Nat) (Z : Side) :
    Sync
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1] (2 * m) const0)
        (srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)))
      (Ecfg m (srep [b1] (n + 5) (b0 ▸ₛ b0 ▸ₛ Z))) := by
  have h1 := s_TURN_ODD_core (srep [b0, b1] (2 * m) const0) n Z
  have hL : srep [b0, b1] (2 * m) const0 = b0 ▸ₛ srep [b1, b0, b1, b0] m const0 := by
    rw [srep_double [b0, b1] m const0]
    simp only [List.cons_append, List.nil_append]
    rw [align_srep_const0 [b1, b0, b1] m]; rfl
  conv at h1 => arg 2; rw [hL]
  have h2 := s_FIN (srep [b1, b0, b1, b0] m const0)
                   (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (n + 5) (b0 ▸ₛ b0 ▸ₛ Z))
  exact (h1.trans h2).toSync

private theorem s_B1_E0_21 (Z' : Side) :
    ∃ U0, Sync
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 13 (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z')))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * U0) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ Z'))) := by
  have h1 := s_MCS 13 1 (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z')
  rw [show 3 * 13 + 1 = 40 by omega] at h1
  have h2 := s_START 40 (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z')
  rw [show 3 + 40 = 3 + (39 + 1) by omega] at h2
  have h3 := s_FWS 3 const0 39 (b1 ▸ₛ b1 ▸ₛ Z')
  have hz3 : srep [b0] (3 + 2) (b1 ▸ₛ b1 ▸ₛ Z') =
             b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z' := rfl
  have hl3 : b0 ▸ₛ srep [b0, b1] 3 const0 =
             b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0 := rfl
  rw [hz3, hl3] at h3
  conv at h3 => arg 2; rw [show 39 + 1 = 38 + 2 by omega]
  have h4 := s_TURN (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0) 38 Z'
  have hl4 : b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0 = srep [b0, b1, b0, b1] 1 const0 := rfl
  rw [show 5 + 38 = 43 by omega] at h4
  conv at h4 => arg 6; rw [hl4]
  have h5 := s_BWS 1 const0 (srep [b1] 43 (b0 ▸ₛ b0 ▸ₛ Z'))
  have h6 := s_FINB (srep [b1, b1, b0, b0] 1 (srep [b1] 43 (b0 ▸ₛ b0 ▸ₛ Z')))
  have h43 : srep [b1] 43 (b0 ▸ₛ b0 ▸ₛ Z') = srep [b1] (2 * 21) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ Z') := by
    rw [show (43 : Nat) = 2 * 21 + 1 by omega, srep_succ_right]
    simp only [sapp_cons, sapp_nil]
  conv at h6 => arg 6; rw [h43]
  have h6_gen : ∀ T : Side,
      cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] 1 T) =
      cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 2 (b0 ▸ₛ b0 ▸ₛ T)) := fun _ => rfl
  conv at h6 => arg 6; rw [h6_gen]
  have h7 := s_D_gen_iter 21 2 (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ Z')
  obtain ⟨U0, hU0⟩ := iter_D_even 21 1
  rw [show 2 * 1 = 2 by omega] at hU0
  rw [hU0] at h7
  exact ⟨U0, (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).weaken
    (by omega) (by omega) (by omega)⟩

set_option maxRecDepth 200000 in
private theorem s_win_TR_EXIT (R : Side) :
    Sync
      (Ecfg 0 (b1 ▸ₛ b1 ▸ₛ R))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 8 (b0 ▸ₛ b0 ▸ₛ R))) := by
  have h := SyncB.of_win 86 2 1 3
    ⟨Q.C, [b1, b0, b0, b1] ++ List.replicate 6 b0, b1, [b1, b0, b0, b1, b1]⟩
    ⟨Q.E, [b0, b0], b0, [b1, b0, b0] ++ List.replicate 8 b1 ++ [b0, b0]⟩
    rfl rfl rfl rfl rfl rfl const0 R
  have hL1 : ([b1, b0, b0, b1] ++ List.replicate 6 b0) ++ₛ const0 =
             b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0 := by
    rw [sapp_append, ← const0_eq_sapp_replicate 6]; rfl
  have hL2 : [b0, b0] ++ₛ const0 = const0 := by
    simp only [sapp_cons, sapp_nil]; rw [← const0_unfold, ← const0_unfold]
  have hR2 : ([b1, b0, b0] ++ List.replicate 8 b1 ++ [b0, b0]) ++ₛ R =
             b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 8 (b0 ▸ₛ b0 ▸ₛ R) := by
    rw [sapp_append, sapp_append, ← srep_singleton_eq_replicate b1 8]; rfl
  rw [hL1, hL2, hR2] at h
  exact h.weaken (by omega) (by omega) (by omega)

private theorem s_L3_trans (U : Nat) (Z : Side) :
    Sync
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * U)
        (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 8
        (b0 ▸ₛ b0 ▸ₛ srep [b1] (6 * U + 4) (b0 ▸ₛ b0 ▸ₛ Z)))) := by
  have h1 := s_MCS (2 * U) 1 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 * (2 * U) + 1 = 6 * U + 1 by omega] at h1
  have h2 := s_START (6 * U + 1) (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 + (6 * U + 1) = (6 * U + 2) + 2 by omega] at h2
  have h3 := s_FW const0 (6 * U + 2) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show (6 * U + 2) + 1 = (6 * U + 1) + 2 by omega] at h3
  have h4 := s_TURN_ODD_to_Ecfg 0 (6 * U + 1) Z
  simp only [Nat.mul_zero, srep_zero] at h4
  have hsp : srep [b1] ((6 * U + 1) + 5) (b0 ▸ₛ b0 ▸ₛ Z) =
             b1 ▸ₛ b1 ▸ₛ srep [b1] (6 * U + 4) (b0 ▸ₛ b0 ▸ₛ Z) := by
    rw [show (6 * U + 1) + 5 = 2 + (6 * U + 4) by omega, srep_add]; rfl
  rw [hsp] at h4
  have h5 := s_win_TR_EXIT (srep [b1] (6 * U + 4) (b0 ▸ₛ b0 ▸ₛ Z))
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).toSync

private theorem s_win_FIN_11_HALT (T : Side) :
    Sync
      (cfgL Q.F (b1 ▸ₛ b1 ▸ₛ const0) (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ T))
      ⟨Q.I, b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0, b1, b0 ▸ₛ b0 ▸ₛ T⟩ := by
  have h := SyncB.of_win 9 0 0 0
    ⟨Q.F, [b1, b0], b1, [b1, b0, b1]⟩
    ⟨Q.I, [b0, b0, b1], b1, [b0, b0]⟩
    rfl rfl rfl rfl rfl rfl const0 T
  have hL : ([b1, b0] ++ₛ const0) = b1 ▸ₛ const0 := by
    simp only [sapp_cons, sapp_nil]; rw [← const0_unfold]
  rw [hL] at h
  simpa [cfgL, sapp] using h

private theorem s_L3_halt (U : Nat) (Z : Side) :
    ∃ c, c.state = Q.I ∧ c.cur = b1 ∧
      (∀ M, SideHasOnes Z M → SideHasOnes c.right M) ∧
      Sync
        (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * U)
          (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)))
        c := by
  have h1 := s_MCS (2 * U) 1 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 * (2 * U) + 1 = 6 * U + 1 by omega] at h1
  have h2 := s_START (6 * U + 1) (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 + (6 * U + 1) = (6 * U + 2) + 2 by omega] at h2
  have h3 := s_FW const0 (6 * U + 2) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show (6 * U + 2) + 1 = (6 * U + 1) + 2 by omega] at h3
  have h4 := s_EAT_1 const0 (6 * U + 1) (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show (6 * U + 1) + 5 = (6 * U + 4) + 2 by omega] at h4
  have h5 := s_FW (b1 ▸ₛ const0) (6 * U + 4) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show (6 * U + 4) + 1 = (6 * U + 3) + 2 by omega] at h5
  have h6 := s_TURN_ODD_core (b1 ▸ₛ const0) (6 * U + 3) Z
  have h7 := s_win_FIN_11_HALT (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] ((6 * U + 3) + 5) (b0 ▸ₛ b0 ▸ₛ Z))
  refine ⟨⟨Q.I, b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0, b1,
           b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] ((6 * U + 3) + 5) (b0 ▸ₛ b0 ▸ₛ Z)⟩,
          rfl, rfl, ?_,
          (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).toSync⟩
  intro M hZ
  have h1s : SideHasOnes (srep [b1] ((6 * U + 3) + 5) (b0 ▸ₛ b0 ▸ₛ Z)) M := by
    rw [srep_singleton_eq_replicate]
    exact (hZ.scons b0 |>.scons b0).sapp _
  exact h1s.scons b0 |>.scons b0 |>.scons b1 |>.scons b0 |>.scons b0

private theorem s_halt_at_S0 (Z : Side) :
    ∃ c, c.state = Q.I ∧ c.cur = b1 ∧
      (∀ M, SideHasOnes Z M → SideHasOnes c.right M) ∧
      Sync (Scfg 0 (b1 ▸ₛ b1 ▸ₛ Z)) c := by
  unfold Scfg
  simp only [srep_zero]
  obtain ⟨U0, h1⟩ := s_B1_E0_21 (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  obtain ⟨c, hq, hb, hones, h2⟩ := s_L3_halt U0 Z
  exact ⟨c, hq, hb, hones, (h1.trans h2).toSync⟩

private theorem s_M5_from_V_m1 (V : Nat) (hV : 1 ≤ V) (R : Side) :
    ∃ B, 1 + 3 ≤ B ∧
      SyncB 0 0 (3 * B) 0
        (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 8
          (b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * V) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))))
        (KcWith (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) (List.replicate 1 0) 0 B) := by
  let tail := b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R
  have h3 := s_R1ITER tail 4 [V] 0
  have h4 := s_CH tail V [] (0 + 3 * 4)
  let B := iter V (U 0) (0 + 3 * 4)
  have hB : 1 + 3 ≤ B := by have := iter_U_ge 0 V 12; dsimp [B]; omega
  have hVnz : ¬ (V = 0) := by omega
  simp only [cdpB0, cdpSurp, hVnz, ↓reduceIte] at h4
  exact ⟨B, hB, (h3.trans h4).weaken (by omega) (by omega) (by omega)⟩

private theorem s_M5_from_V_ge2 (V m'' : Nat) (R : Side) :
    ∃ B, (m'' + 2) + 3 ≤ B ∧
      SyncB 0 0 (3 * B) 0
        (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 8
          (b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * V) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ
            srep [b1, b1, b0, b0] m'' (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)))))
        (KcWith (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) (List.replicate (m'' + 2) 0) 0 B) := by
  let tail1 := b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R
  let tail0 := b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R
  have h0 : cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 8
      (b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * V) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ
        srep [b1, b1, b0, b0] m'' tail1))) =
      KcWith tail1 (V :: 0 :: List.replicate m'' 1) 4 0 := by
    unfold KcWith
    have ho := rgtWith_ones tail1 m'' []
    simp only [List.append_nil, rgtWith] at ho
    simp only [rgtWith, Nat.mul_zero, srep_zero, ho]
    rw [show (0 : Nat) + 1 = 1 by omega, show 2 * 4 = 8 by omega]
    simp only [srep_succ, srep_zero, sapp_cons, sapp_nil]
  rw [h0]
  have h3 := s_R1ITER tail1 4 (V :: 0 :: List.replicate m'' 1) 0
  have h4 := s_CH tail1 V (0 :: List.replicate m'' 1) (0 + 3 * 4)
  let b1v := iter V (U 0) (0 + 3 * 4)
  have hb1 : 12 ≤ b1v := by have := iter_U_ge 0 V 12; dsimp [b1v]; omega
  have h4' : KcWith tail1 (0 :: 0 :: List.replicate m'' 1) 0 b1v =
      KcWith tail1 (List.replicate 2 0 ++ List.replicate m'' 1) 0 b1v := by simp
  rw [h4'] at h4
  have hones_pos : ∀ d ∈ List.replicate m'' 1, 1 ≤ d := by
    intro d hd; rw [(List.mem_replicate.mp hd).2]; exact Nat.le_refl 1
  obtain ⟨b2v, hb2, h5⟩ := s_clear_pos_prefix tail1 (List.replicate m'' 1) hones_pos 2 [] b1v (by omega)
  simp only [List.length_replicate, List.append_nil] at hb2 h5
  have h5' : KcWith tail1 (List.replicate (2 + m'') 0) 0 b2v =
      cfgR Q.E const0 (b0 ▸ₛ srep [b1] (2 * b2v + 1)
        (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b0] (2 * (m'' + 2)) (b1 ▸ₛ b1 ▸ₛ tail0))) := by
    unfold KcWith
    have hz := rgtWith_zeros tail1 (2 + m'') []
    simp only [List.append_nil, rgtWith] at hz
    rw [hz, show 2 + m'' = m'' + 2 by omega]
    simp only [Nat.mul_zero, srep_zero]; rfl
  rw [h5'] at h5
  have h6 := s_R23_gen (m'' + 2) b2v tail0 (by omega)
  have h6' : cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] (m'' + 2)
        (srep [b1] (2 * (b2v + 3 - (m'' + 2))) (b0 ▸ₛ b0 ▸ₛ tail0))) =
      KcWith tail0 (List.replicate (m'' + 1) 1 ++ [b2v + 3 - (m'' + 2)]) 1 0 := by
    unfold KcWith
    rw [rgtWith_ones]
    simp only [rgtWith, Nat.mul_zero, Nat.zero_add, srep_succ, srep_zero, sapp_cons, sapp_nil]
  rw [h6'] at h6
  let ds_new := List.replicate (m'' + 1) 1 ++ [b2v + 3 - (m'' + 2)]
  have h7 := s_R1ITER tail0 1 ds_new 0
  have h7' : KcWith tail0 ds_new 0 (0 + 3 * 1) =
      KcWith tail0 (List.replicate 0 0 ++ ds_new) 0 3 := by simp
  rw [h7'] at h7
  have hpos_new : ∀ d ∈ ds_new, 1 ≤ d := by
    intro d hd
    simp only [ds_new, List.mem_append, List.mem_replicate, List.mem_singleton] at hd
    rcases hd with ⟨_, rfl⟩ | rfl <;> omega
  obtain ⟨B_end, hBend, h8⟩ := s_clear_pos_prefix tail0 ds_new hpos_new 0 [] 3 (by omega)
  have hlen_new : ds_new.length = m'' + 2 := by simp [ds_new]
  have hne_new : ds_new ≠ [] := by intro h; simp [h] at hlen_new
  rw [hlen_new] at hBend h8
  simp only [Nat.zero_add, List.append_nil, hne_new, ↓reduceIte] at h8
  have hcomb := h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))
  by_cases hm0 : m'' = 0
  · subst hm0
    exact ⟨B_end, by omega, hcomb.weaken (by omega) (by omega) (by omega)⟩
  · have hrep_ne : List.replicate m'' 1 ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    simp only [hrep_ne, ↓reduceIte] at hcomb
    exact ⟨B_end, by omega, hcomb.weaken (by omega) (by omega) (by omega)⟩

private theorem s_M5_clear (m : Nat) (hm : 1 ≤ m) (R : Side) :
    ∃ B, m + 3 ≤ B ∧
      SyncB 0 0 (3 * B) 0 (Scfg m R)
        (KcWith (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) (List.replicate m 0) 0 B) := by
  cases m with
  | zero => omega
  | succ m' =>
    cases m' with
    | zero =>
      unfold Scfg
      simp only [srep_succ, srep_zero, sapp_cons, sapp_nil]
      obtain ⟨U0, h1⟩ := s_B1_E0_21 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)
      have h2 := s_L3_trans U0 (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)
      rw [show 6 * U0 + 4 = 2 * (3 * U0 + 2) by omega] at h2
      obtain ⟨B, hB, h3⟩ := s_M5_from_V_m1 (3 * U0 + 2) (by omega) R
      exact ⟨B, hB, (h1.trans (h2.trans h3)).weaken (by omega) (by omega) (by omega)⟩
    | succ m'' =>
      unfold Scfg
      have hrep : srep [b1, b1, b0, b0] (m'' + 2) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) =
          b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ
            srep [b1, b1, b0, b0] m'' (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) := rfl
      rw [hrep]
      obtain ⟨U0, h1⟩ := s_B1_E0_21 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ
        srep [b1, b1, b0, b0] m'' (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))
      have h2 := s_L3_trans U0 (b0 ▸ₛ b0 ▸ₛ
        srep [b1, b1, b0, b0] m'' (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))
      rw [show 6 * U0 + 4 = 2 * (3 * U0 + 2) by omega] at h2
      obtain ⟨B, hB, h3⟩ := s_M5_from_V_ge2 (3 * U0 + 2) m'' R
      exact ⟨B, hB, (h1.trans (h2.trans h3)).weaken (by omega) (by omega) (by omega)⟩

private theorem s_M5_to_Ecfg (m B : Nat) (hB : m ≤ B) (Z : Side) :
    Sync
      (KcWith (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z) (List.replicate m 0) 0 B)
      (Ecfg m (srep [b1] (2 * (B + 3 - m)) (b0 ▸ₛ b0 ▸ₛ Z))) := by
  unfold KcWith
  have hz := rgtWith_zeros (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z) m []
  simp only [List.append_nil, rgtWith] at hz
  rw [hz]
  simp only [Nat.mul_zero, srep_zero]
  have h1 := s_START (2 * B + 1) (b0 ▸ₛ srep [b0] (2 * m) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z))
  have heq1 : 3 + (2 * B + 1) = (2 * m + 1) + ((2 * B + 2 - 2 * m) + 1) := by omega
  have hz3 : b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b0] (2 * m) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z) =
             srep [b0] ((2 * m + 1) + 2) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z) := by
    rw [show (2 * m + 1) + 2 = 3 + 2 * m by omega, srep_add]; rfl
  rw [heq1, hz3] at h1
  have h2 := s_FWS (2 * m + 1) const0 (2 * B + 2 - 2 * m) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  have heq2 : (2 * B + 2 - 2 * m) + 1 = (2 * B + 1 - 2 * m) + 2 := by omega
  have hl2 : b0 ▸ₛ srep [b0, b1] (2 * m + 1) const0 =
             b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1] (2 * m) const0 := by
    rw [show 2 * m + 1 = 1 + 2 * m by omega, srep_add]; rfl
  rw [heq2, hl2] at h2
  rw [heq2] at h1
  have h3 := s_TURN_ODD_to_Ecfg m (2 * B + 1 - 2 * m) Z
  rw [show (2 * B + 1 - 2 * m) + 5 = 2 * (B + 3 - m) by omega] at h3
  exact (h1.trans (h2.trans h3)).toSync

private theorem s_step_down (m : Nat) (hm : 3 ≤ m) (Z : Side) :
    ∃ D_new, 2 ≤ D_new ∧
      Sync (Scfg m (b1 ▸ₛ b1 ▸ₛ Z))
        (Scfg (m - 3) (srep [b1] (2 * D_new) (b0 ▸ₛ b0 ▸ₛ Z))) := by
  obtain ⟨B, hB, h1⟩ := s_M5_clear m (by omega) (b1 ▸ₛ b1 ▸ₛ Z)
  have h2 := s_M5_to_Ecfg m B (by omega) Z
  have h3 := s_entry_lemma (m - 3) (srep [b1] (2 * (B + 3 - m)) (b0 ▸ₛ b0 ▸ₛ Z))
  rw [show (m - 3) + 3 = m by omega] at h3
  exact ⟨B + 3 - m, by omega, (h1.trans (h2.trans h3)).weaken (by omega) (by omega) (by omega)⟩

set_option maxRecDepth 400000 in
private theorem s_win_EXIT_M1 (R : Side) :
    Sync
      (Ecfg 1 (b1 ▸ₛ b1 ▸ₛ R))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 14 (b0 ▸ₛ b0 ▸ₛ R))) := by
  let w0 : WinCfg := ⟨Q.C, [b1, b0, b0, b1, b1, b0, b1] ++ List.replicate 16 b0, b1, [b1, b0, b0, b1, b1]⟩
  let w2 : WinCfg := ⟨Q.E, [b0, b0, b0, b0, b0], b0, [b1, b0, b0, b1, b1, b0, b0] ++ List.replicate 14 b1 ++ [b0, b0]⟩
  have h := SyncB.of_win 276 5 3 6 w0 w2 rfl rfl rfl rfl rfl rfl const0 R
  have hL1 : ([b1, b0, b0, b1, b1, b0, b1] ++ List.replicate 16 b0) ++ₛ const0 =
             b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b1, b0, b1, b0] 1 const0 := by
    rw [sapp_append, ← const0_eq_sapp_replicate 16]
    simp only [srep_succ, srep_zero, sapp_cons, sapp_nil]
    rw [← const0_unfold]
  have hL2 : [b0, b0, b0, b0, b0] ++ₛ const0 = const0 := by
    simp only [sapp_cons, sapp_nil]
    rw [← const0_unfold, ← const0_unfold, ← const0_unfold, ← const0_unfold, ← const0_unfold]
  have hR2 : ([b1, b0, b0, b1, b1, b0, b0] ++ List.replicate 14 b1 ++ [b0, b0]) ++ₛ R =
             b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 14 (b0 ▸ₛ b0 ▸ₛ R) := by
    rw [sapp_append, sapp_append, ← srep_singleton_eq_replicate b1 14]; rfl
  change SyncB 15 3 36 6
    ⟨Q.C, ([b1, b0, b0, b1, b1, b0, b1] ++ List.replicate 16 b0) ++ₛ const0, b1, [b1, b0, b0, b1, b1] ++ₛ R⟩
    ⟨Q.E, [b0, b0, b0, b0, b0] ++ₛ const0, b0, ([b1, b0, b0, b1, b1, b0, b0] ++ List.replicate 14 b1 ++ [b0, b0]) ++ₛ R⟩ at h
  rw [hL1, hL2, hR2] at h
  exact h.weaken (by omega) (by omega) (by omega)

private theorem s_exit_m1 (rest : List Nat) :
    ∃ D_new, 2 ≤ D_new ∧
      Sync (Scfg 1 (b1 ▸ₛ b1 ▸ₛ rgt rest)) (Kc (7 :: D_new :: rest) 1 0) := by
  obtain ⟨B, hB, h1⟩ := s_M5_clear 1 (by omega) (b1 ▸ₛ b1 ▸ₛ rgt rest)
  have h2 := s_M5_to_Ecfg 1 B (by omega) (rgt rest)
  have hsp : srep [b1] (2 * (B + 3 - 1)) (b0 ▸ₛ b0 ▸ₛ rgt rest) =
             b1 ▸ₛ b1 ▸ₛ srep [b1] (2 * (B + 1)) (b0 ▸ₛ b0 ▸ₛ rgt rest) := by
    rw [show 2 * (B + 3 - 1) = 2 + 2 * (B + 1) by omega, srep_add]; rfl
  rw [hsp] at h2
  have h3 := s_win_EXIT_M1 (srep [b1] (2 * (B + 1)) (b0 ▸ₛ b0 ▸ₛ rgt rest))
  refine ⟨B + 1, by omega, (h1.trans (h2.trans h3)).toSync⟩

set_option maxRecDepth 300000 in
private theorem s_win_EXIT_M2_A (R : Side) :
    Sync
      (Ecfg 2 R)
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 13 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))) := by
  have h := SyncB.of_win 176 4 3 5
    ⟨Q.C, [b1, b0, b0, b1, b1, b0, b1, b0, b1, b0, b1] ++ List.replicate 12 b0, b1, [b1, b0, b0]⟩
    ⟨Q.E, [b0, b0, b0], b0, [b1, b0, b0] ++ List.replicate 13 b1 ++ [b0, b0, b1, b0, b0, b0, b0]⟩
    rfl rfl rfl rfl rfl rfl const0 R
  have hL1 : ([b1, b0, b0, b1, b1, b0, b1, b0, b1, b0, b1] ++ List.replicate 12 b0) ++ₛ const0 =
             b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b1, b0, b1, b0] 2 const0 := by
    rw [sapp_append, ← const0_eq_sapp_replicate 12]
    simp only [srep_succ, srep_zero, sapp_cons, sapp_nil]
    rw [← const0_unfold]
  have hL2 : [b0, b0, b0] ++ₛ const0 = const0 := by
    simp only [sapp_cons, sapp_nil]; rw [← const0_unfold, ← const0_unfold, ← const0_unfold]
  have hR2 : ([b1, b0, b0] ++ List.replicate 13 b1 ++ [b0, b0, b1, b0, b0, b0, b0]) ++ₛ R =
             b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 13 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) := by
    rw [sapp_append, sapp_append, ← srep_singleton_eq_replicate b1 13]; rfl
  rw [hL1, hL2, hR2] at h
  exact h.weaken (by omega) (by omega) (by omega)

private theorem s_win_EXIT_M2_B (R : Side) :
    Sync
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 13 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ R)))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 8 (b0 ▸ₛ b0 ▸ₛ srep [b1] 43 (b0 ▸ₛ b0 ▸ₛ R)))) := by
  have h1 := s_MCS 13 1 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ R)
  rw [show 3 * 13 + 1 = 40 by omega] at h1
  have h2 := s_START 40 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ R)
  rw [show 3 + 40 = 41 + 2 by omega] at h2
  have h3 := s_FW const0 41 (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ R)
  rw [show 41 + 1 = 40 + 2 by omega] at h3
  have h4 := s_TURN_ODD_to_Ecfg 0 40 R
  simp only [Nat.mul_zero, srep_zero] at h4
  have hsp : srep [b1] (40 + 5) (b0 ▸ₛ b0 ▸ₛ R) = b1 ▸ₛ b1 ▸ₛ srep [b1] 43 (b0 ▸ₛ b0 ▸ₛ R) := by
    rw [show (40 : Nat) + 5 = 2 + 43 by omega, srep_add]
    simp only [srep_succ, srep_zero, sapp_cons, sapp_nil]
  rw [hsp] at h4
  have h5 := s_win_TR_EXIT (srep [b1] 43 (b0 ▸ₛ b0 ▸ₛ R))
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).toSync

private theorem s_win_EXIT_M2_FIN (R : Side) :
    Sync
      (cfgR Q.C (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0) (b1 ▸ₛ b1 ▸ₛ R))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)) := by
  have h := SyncB.of_win 14 0 0 1
    ⟨Q.C, [b1, b0, b0, b1], b1, [b1]⟩
    ⟨Q.E, [], b0, [b1, b1, b1, b0, b0]⟩
    rfl rfl rfl rfl rfl rfl const0 R
  simpa [cfgR, sapp] using h.toSync

private theorem s_L4_2d_exit (W' : Nat) (Z : Side) :
    Sync
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * W')
        (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (18 * W' + 26) (b0 ▸ₛ b0 ▸ₛ Z))) := by
  have h1 := s_MCS (2 * W') 1 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 * (2 * W') + 1 = 6 * W' + 1 by omega] at h1
  have h2 := s_START (6 * W' + 1) (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 + (6 * W' + 1) = (6 * W' + 2) + 2 by omega] at h2
  have h3 := s_FW const0 (6 * W' + 2) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show (6 * W' + 2) + 1 = (6 * W' + 1) + 2 by omega] at h3
  have h4 := s_EAT_1 const0 (6 * W' + 1) (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show (6 * W' + 1) + 5 = (6 * W' + 4) + 2 by omega] at h4
  have h5 := s_FW (b1 ▸ₛ const0) (6 * W' + 4) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show (6 * W' + 4) + 1 = (6 * W' + 3) + 2 by omega] at h5
  have h6' := s_TURN (b1 ▸ₛ const0) (6 * W' + 3) (b1 ▸ₛ b1 ▸ₛ Z)
  have hsp6 : srep [b1] (5 + (6 * W' + 3)) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z) =
              b1 ▸ₛ b1 ▸ₛ srep [b1] (6 * W' + 6) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z) := by
    rw [show 5 + (6 * W' + 3) = 2 + (6 * W' + 6) by omega, srep_add]; rfl
  rw [hsp6] at h6'
  have hc0 : b1 ▸ₛ const0 = b1 ▸ₛ b0 ▸ₛ const0 := by conv => lhs; rw [const0_unfold]
  conv at h6' => arg 6; rw [hc0]
  have h7 := s_FIN const0 (b1 ▸ₛ srep [b1] (6 * W' + 6) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z))
  have h8 := s_win_EXIT_M2_FIN (srep [b1] (6 * W' + 6) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z))
  have h9 := s_MCS (6 * W' + 6) 3 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 * (6 * W' + 6) + 3 = 18 * W' + 21 by omega] at h9
  have h10 := s_START (18 * W' + 21) (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 + (18 * W' + 21) = (18 * W' + 22) + 2 by omega] at h10
  have h11 := s_FW const0 (18 * W' + 22) (b1 ▸ₛ b1 ▸ₛ Z)
  rw [show (18 * W' + 22) + 1 = (18 * W' + 21) + 2 by omega] at h11
  have h12 := s_TURN const0 (18 * W' + 21) Z
  rw [show 5 + (18 * W' + 21) = 18 * W' + 26 by omega] at h12
  have h13 := s_FINB (srep [b1] (18 * W' + 26) (b0 ▸ₛ b0 ▸ₛ Z))
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6'.trans (h7.trans
    (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans h13)))))))))))).weaken
    (by omega) (by omega) (by omega)

private theorem s_exit_m2 (rest : List Nat) :
    ∃ a_new D_new, 1 ≤ a_new ∧ 2 ≤ D_new ∧
      Sync (Scfg 2 (b1 ▸ₛ b1 ▸ₛ rgt rest)) (Kc (D_new :: rest) a_new 0) := by
  obtain ⟨B, hB, h1⟩ := s_M5_clear 2 (by omega) (b1 ▸ₛ b1 ▸ₛ rgt rest)
  have h2 := s_M5_to_Ecfg 2 B (by omega) (rgt rest)
  have hsp : srep [b1] (2 * (B + 3 - 2)) (b0 ▸ₛ b0 ▸ₛ rgt rest) =
             b1 ▸ₛ b1 ▸ₛ srep [b1] (2 * B) (b0 ▸ₛ b0 ▸ₛ rgt rest) := by
    rw [show 2 * (B + 3 - 2) = 2 + 2 * B by omega, srep_add]; rfl
  rw [hsp] at h2
  have h3 := s_win_EXIT_M2_A (b1 ▸ₛ b1 ▸ₛ srep [b1] (2 * B) (b0 ▸ₛ b0 ▸ₛ rgt rest))
  have h4 := s_win_EXIT_M2_B (srep [b1] (2 * B) (b0 ▸ₛ b0 ▸ₛ rgt rest))
  have h43 : srep [b1] 43 (b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * B) (b0 ▸ₛ b0 ▸ₛ rgt rest)) =
             srep [b1] (2 * 21) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * B) (b0 ▸ₛ b0 ▸ₛ rgt rest)) := by
    rw [show (43 : Nat) = 2 * 21 + 1 by omega, srep_succ_right]
    simp only [sapp_cons, sapp_nil]
  conv at h4 => arg 2; rw [h43]
  have h5 := s_D_gen_iter 21 8 (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * B) (b0 ▸ₛ b0 ▸ₛ rgt rest))
  obtain ⟨W', hW'⟩ := iter_D_even 21 4
  rw [show 2 * 4 = 8 by omega] at hW'
  rw [hW'] at h5
  have hspB : srep [b1] (2 * B) (b0 ▸ₛ b0 ▸ₛ rgt rest) =
              b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ srep [b1] (2 * (B - 2)) (b0 ▸ₛ b0 ▸ₛ rgt rest) := by
    rw [show 2 * B = 4 + 2 * (B - 2) by omega, srep_add]
    simp only [srep_succ, srep_zero, sapp_cons, sapp_nil]
  conv at h5 => arg 2; rw [hspB]
  have h6 := s_L4_2d_exit W' (srep [b1] (2 * (B - 2)) (b0 ▸ₛ b0 ▸ₛ rgt rest))
  rw [show 18 * W' + 26 = 2 * (9 * W' + 13) by omega] at h6
  exact ⟨9 * W' + 13, B - 2, by omega, by omega,
         (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))).toSync⟩

private theorem s_step_down_iter (t rem : Nat) (d_head : Nat) (hd : 2 ≤ d_head) (tail_list : List Nat) :
    ∃ d_new ps_add,
      2 ≤ d_new ∧
      ps_add.length = t ∧
      (∀ x ∈ ps_add, 1 ≤ x) ∧
      Sync (Scfg (3 * t + rem) (rgt (d_head :: tail_list)))
           (Scfg rem (rgt (d_new :: (ps_add ++ tail_list)))) := by
  induction t generalizing d_head tail_list with
  | zero =>
    refine ⟨d_head, [], hd, rfl, fun _ h => by simp at h, ?_⟩
    simpa using SyncB.refl _
  | succ t ih =>
    have hsplit : rgt (d_head :: tail_list) = b1 ▸ₛ b1 ▸ₛ rgt ((d_head - 1) :: tail_list) := by
      simp only [rgt, rgtWith]
      rw [show 2 * d_head = 2 + 2 * (d_head - 1) by omega, srep_add]; rfl
    rw [hsplit]
    obtain ⟨D1, hD1, h1⟩ := s_step_down (3 * (t + 1) + rem) (by omega) (rgt ((d_head - 1) :: tail_list))
    rw [show 3 * (t + 1) + rem - 3 = 3 * t + rem by omega] at h1
    have h1' : Scfg (3 * t + rem) (srep [b1] (2 * D1) (b0 ▸ₛ b0 ▸ₛ rgt ((d_head - 1) :: tail_list))) =
               Scfg (3 * t + rem) (rgt (D1 :: (d_head - 1) :: tail_list)) := rfl
    rw [h1'] at h1
    obtain ⟨d_new, ps_add, hd_new, hlen, hpos, h2⟩ := ih D1 hD1 ((d_head - 1) :: tail_list)
    refine ⟨d_new, ps_add ++ [d_head - 1], hd_new, by simp [hlen], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hxa | rfl
      · exact hpos x hxa
      · omega
    · simpa [List.append_assoc] using (h1.trans h2).toSync

private theorem s_round_halt_mod0 (k N : Nat) (hk : 3 ≤ k) (hmod : k % 3 = 0) (hN : 2 ≤ N) :
    ∃ c, c.state = Q.I ∧ c.cur = b1 ∧
      SideHasOnes c.right (N - 1) ∧
      SyncB 0 0 0 (2 * k) (Ecfg k (srep [b1, b1, b0, b0] N (b1 ▸ₛ const0))) c := by
  rw [← rgt_replicate_ones]
  have h1 := s_entry_lemma (k - 3) (rgt (List.replicate N 1))
  rw [show (k - 3) + 3 = k by omega] at h1
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  simp only [List.replicate_succ] at h1 ⊢
  by_cases hk3 : k = 3
  · subst hk3
    simp only [Nat.sub_self] at h1
    have hsp : rgt (1 :: List.replicate N' 1) = b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ rgt (List.replicate N' 1) := rfl
    rw [hsp] at h1
    obtain ⟨c, hq, hb, hones, h2⟩ := s_halt_at_S0 (b0 ▸ₛ b0 ▸ₛ rgt (List.replicate N' 1))
    have hZ : SideHasOnes (b0 ▸ₛ b0 ▸ₛ rgt (List.replicate N' 1)) N' := by
      rw [rgt_replicate_ones]
      exact (SideHasOnes.srep_1100 N' (b1 ▸ₛ const0)).scons b0 |>.scons b0
    exact ⟨c, hq, hb, hones N' hZ, (h1.trans h2).weaken (by omega) (by omega) (by omega)⟩
  · have hsp : rgt (1 :: List.replicate N' 1) = b1 ▸ₛ b1 ▸ₛ rgt (0 :: List.replicate N' 1) := rfl
    rw [hsp] at h1
    obtain ⟨D1, hD1, h2⟩ := s_step_down (k - 3) (by omega) (rgt (0 :: List.replicate N' 1))
    have h2' : Scfg (k - 3 - 3) (srep [b1] (2 * D1) (b0 ▸ₛ b0 ▸ₛ rgt (0 :: List.replicate N' 1))) =
               Scfg (k - 6) (rgt (D1 :: 0 :: List.replicate N' 1)) := by
      rw [show k - 3 - 3 = k - 6 by omega]; rfl
    rw [h2'] at h2
    let t := (k - 6) / 3
    have ht : 3 * t + 0 = k - 6 := by dsimp [t]; omega
    rw [← ht] at h2
    obtain ⟨d_new, ps_add, hd_new, _, _, h3⟩ := s_step_down_iter t 0 D1 hD1 (0 :: List.replicate N' 1)
    have hsp3 : rgt (d_new :: (ps_add ++ 0 :: List.replicate N' 1)) =
        b1 ▸ₛ b1 ▸ₛ rgt ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1)) := by
      simp only [rgt, rgtWith]
      rw [show 2 * d_new = 2 + 2 * (d_new - 1) by omega, srep_add]; rfl
    rw [hsp3] at h3
    obtain ⟨c, hq, hb, hones, h4⟩ := s_halt_at_S0 (rgt ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1)))
    have htail_ones : ∀ (xs : List Nat) (s : Side) (M : Nat),
        SideHasOnes s M → SideHasOnes (rgtWith s xs) M := by
      intro xs s M hs
      induction xs with
      | nil => exact hs
      | cons d ds ih =>
        simp only [rgtWith]
        rw [srep_singleton_eq_replicate]
        exact (ih.scons b0 |>.scons b0).sapp _
    have hZ : SideHasOnes (rgt ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1))) N' := by
      have hconcat : rgt ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1)) =
          rgtWith (rgt (List.replicate N' 1)) ((d_new - 1) :: (ps_add ++ [0])) := by
        have hgen : ∀ (as bs : List Nat), rgt (as ++ bs) = rgtWith (rgt bs) as := by
          intro as bs
          induction as with
          | nil => rfl
          | cons a as ih => simp only [List.cons_append, rgt, rgtWith, ih]
        have hlist : ((d_new - 1) :: (ps_add ++ [0])) ++ List.replicate N' 1 =
            (d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1) := by simp [List.append_assoc]
        rw [← hlist]
        exact hgen ((d_new - 1) :: (ps_add ++ [0])) (List.replicate N' 1)
      rw [hconcat]
      apply htail_ones
      rw [rgt_replicate_ones]
      exact SideHasOnes.srep_1100 N' (b1 ▸ₛ const0)
    exact ⟨c, hq, hb, hones N' hZ,
           (h1.trans (h2.trans (h3.trans h4))).weaken (by omega) (by omega) (by omega)⟩

private theorem s_round_step_mod1 (k N : Nat) (hk : 4 ≤ k) (hmod : k % 3 = 1) (hN : 2 ≤ N) :
    ∃ ps : List Nat,
      1 ≤ ps.length ∧
      (∀ d ∈ ps, 1 ≤ d) ∧
      3 * (ps.length + 1 + (N - 1)) + 2 * k = 3 * (N + k - 1) + 5 ∧
      SyncB 0 0 0 (2 * k)
        (Ecfg k (srep [b1, b1, b0, b0] N (b1 ▸ₛ const0)))
        (Kc (ps ++ 0 :: List.replicate (N - 1) 1) 1 0) := by
  rw [← rgt_replicate_ones]
  have h1 := s_entry_lemma (k - 3) (rgt (List.replicate N 1))
  rw [show (k - 3) + 3 = k by omega] at h1
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel, List.replicate_succ] at h1 ⊢
  by_cases hk4 : k = 4
  · subst hk4
    simp only [show 4 - 3 = 1 by omega] at h1
    have hsp : rgt (1 :: List.replicate N' 1) = b1 ▸ₛ b1 ▸ₛ rgt (0 :: List.replicate N' 1) := rfl
    rw [hsp] at h1
    obtain ⟨D_new, hD, h2⟩ := s_exit_m1 (0 :: List.replicate N' 1)
    refine ⟨[7, D_new], by simp, ?_, by simp; omega, (h1.trans h2).weaken (by omega) (by omega) (by omega)⟩
    intro d hd; simp at hd; rcases hd with rfl | rfl <;> omega
  · have hsp : rgt (1 :: List.replicate N' 1) = b1 ▸ₛ b1 ▸ₛ rgt (0 :: List.replicate N' 1) := rfl
    rw [hsp] at h1
    obtain ⟨D1, hD1, h2⟩ := s_step_down (k - 3) (by omega) (rgt (0 :: List.replicate N' 1))
    have h2' : Scfg (k - 3 - 3) (srep [b1] (2 * D1) (b0 ▸ₛ b0 ▸ₛ rgt (0 :: List.replicate N' 1))) =
               Scfg (k - 6) (rgt (D1 :: 0 :: List.replicate N' 1)) := by
      rw [show k - 3 - 3 = k - 6 by omega]; rfl
    rw [h2'] at h2
    let t := (k - 7) / 3
    have ht : 3 * t + 1 = k - 6 := by dsimp [t]; omega
    rw [← ht] at h2
    obtain ⟨d_new, ps_add, hd_new, hlen, hpos, h3⟩ := s_step_down_iter t 1 D1 hD1 (0 :: List.replicate N' 1)
    have hsp3 : rgt (d_new :: (ps_add ++ 0 :: List.replicate N' 1)) =
        b1 ▸ₛ b1 ▸ₛ rgt ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1)) := by
      simp only [rgt, rgtWith]
      rw [show 2 * d_new = 2 + 2 * (d_new - 1) by omega, srep_add]; rfl
    rw [hsp3] at h3
    obtain ⟨D_exit, hDex, h4⟩ := s_exit_m1 ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1))
    let ps := 7 :: D_exit :: (d_new - 1) :: ps_add
    refine ⟨ps, by simp [ps], ?_, ?_, ?_⟩
    · intro d hd
      simp only [ps, List.mem_cons] at hd
      rcases hd with rfl | rfl | rfl | hmem
      · omega
      · omega
      · omega
      · exact hpos d hmem
    · simp only [ps, List.length_cons, hlen]; omega
    · simpa [ps, List.cons_append] using (h1.trans (h2.trans (h3.trans h4))).weaken (by omega) (by omega) (by omega)

private theorem s_round_step_mod2 (k N : Nat) (hk : 5 ≤ k) (hmod : k % 3 = 2) (hN : 2 ≤ N) :
    ∃ (a_new : Nat) (ps : List Nat),
      1 ≤ a_new ∧
      1 ≤ ps.length ∧
      (∀ d ∈ ps, 1 ≤ d) ∧
      3 * (ps.length + 1 + (N - 1)) + 2 * k = 3 * (N + k - 1) + 1 ∧
      SyncB 0 0 0 (2 * k)
        (Ecfg k (srep [b1, b1, b0, b0] N (b1 ▸ₛ const0)))
        (Kc (ps ++ 0 :: List.replicate (N - 1) 1) a_new 0) := by
  rw [← rgt_replicate_ones]
  have h1 := s_entry_lemma (k - 3) (rgt (List.replicate N 1))
  rw [show (k - 3) + 3 = k by omega] at h1
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel, List.replicate_succ] at h1 ⊢
  by_cases hk5 : k = 5
  · subst hk5
    simp only [show 5 - 3 = 2 by omega] at h1
    have hsp : rgt (1 :: List.replicate N' 1) = b1 ▸ₛ b1 ▸ₛ rgt (0 :: List.replicate N' 1) := rfl
    rw [hsp] at h1
    obtain ⟨a_new, D_new, ha, hD, h2⟩ := s_exit_m2 (0 :: List.replicate N' 1)
    refine ⟨a_new, [D_new], ha, by simp, ?_, by simp; omega, (h1.trans h2).weaken (by omega) (by omega) (by omega)⟩
    intro d hd; simp at hd; omega
  · have hsp : rgt (1 :: List.replicate N' 1) = b1 ▸ₛ b1 ▸ₛ rgt (0 :: List.replicate N' 1) := rfl
    rw [hsp] at h1
    obtain ⟨D1, hD1, h2⟩ := s_step_down (k - 3) (by omega) (rgt (0 :: List.replicate N' 1))
    have h2' : Scfg (k - 3 - 3) (srep [b1] (2 * D1) (b0 ▸ₛ b0 ▸ₛ rgt (0 :: List.replicate N' 1))) =
               Scfg (k - 6) (rgt (D1 :: 0 :: List.replicate N' 1)) := by
      rw [show k - 3 - 3 = k - 6 by omega]; rfl
    rw [h2'] at h2
    let t := (k - 8) / 3
    have ht : 3 * t + 2 = k - 6 := by dsimp [t]; omega
    rw [← ht] at h2
    obtain ⟨d_new, ps_add, hd_new, hlen, hpos, h3⟩ := s_step_down_iter t 2 D1 hD1 (0 :: List.replicate N' 1)
    have hsp3 : rgt (d_new :: (ps_add ++ 0 :: List.replicate N' 1)) =
        b1 ▸ₛ b1 ▸ₛ rgt ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1)) := by
      simp only [rgt, rgtWith]
      rw [show 2 * d_new = 2 + 2 * (d_new - 1) by omega, srep_add]; rfl
    rw [hsp3] at h3
    obtain ⟨a_new, D_exit, ha, hDex, h4⟩ := s_exit_m2 ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1))
    let ps := D_exit :: (d_new - 1) :: ps_add
    refine ⟨a_new, ps, ha, by simp [ps], ?_, ?_, ?_⟩
    · intro d hd
      simp only [ps, List.mem_cons] at hd
      rcases hd with rfl | rfl | hmem
      · omega
      · omega
      · exact hpos d hmem
    · simp only [ps, List.length_cons, hlen]; omega
    · simpa [ps, List.cons_append] using (h1.trans (h2.trans (h3.trans h4))).weaken (by omega) (by omega) (by omega)

/-! ### 7. Blank Startup (535 / 549 / 557 / 571 / 571 / 585), Full Round Loop, & Final Theorems -/

set_option maxRecDepth 600000 in
theorem blank_to_K4_sync :
    SyncB 21 11 14 0 blankCfg (Kc [0, 1, 1, 1] 4 0) := by
  let w0 : WinCfg := ⟨Q.A, List.replicate 20 b0, b0, List.replicate 20 b0⟩
  let w4 : WinCfg := ⟨Q.E, [b0, b0, b0], b0,
      [b1, b0, b0, b1, b1, b1, b1, b1, b1, b1, b1, b0, b0, b0, b0,
       b1, b1, b0, b0, b1, b1, b0, b0, b1, b1, b0, b0, b1] ++ List.replicate 9 b0⟩
  have h := SyncB.of_win 535 7 11 6 w0 w4 rfl rfl rfl rfl rfl rfl const0 const0
  change SyncB 21 11 36 22
    ⟨Q.A, List.replicate 20 b0 ++ₛ const0, b0, List.replicate 20 b0 ++ₛ const0⟩
    ⟨Q.E, [b0, b0, b0] ++ₛ const0, b0,
      ([b1, b0, b0, b1, b1, b1, b1, b1, b1, b1, b1, b0, b0, b0, b0,
        b1, b1, b0, b0, b1, b1, b0, b0, b1, b1, b0, b0, b1] ++ List.replicate 9 b0) ++ₛ const0⟩ at h
  have hL0 : List.replicate 20 b0 ++ₛ const0 = const0 := (const0_eq_sapp_replicate 20).symm
  have hL1 : [b0, b0, b0] ++ₛ const0 = const0 := by
    simp only [sapp_cons, sapp_nil]; rw [← const0_unfold, ← const0_unfold, ← const0_unfold]
  have hR1 : ([b1, b0, b0, b1, b1, b1, b1, b1, b1, b1, b1, b0, b0, b0, b0,
      b1, b1, b0, b0, b1, b1, b0, b0, b1, b1, b0, b0, b1] ++ List.replicate 9 b0) ++ₛ const0 =
      b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 8 (b0 ▸ₛ b0 ▸ₛ rgt [0, 1, 1, 1]) := by
    rw [sapp_append, ← const0_eq_sapp_replicate 9]; rfl
  rw [hL0, hL1, hR1] at h
  exact h.weaken (by omega) (by omega) (by omega)

-- Growth & 3-adic helpers (reproducing private arithmetic lemmas from `BB9.Main`)
private theorem arrow_j_3_5_ge_9 (j : Nat) (hj : 1 ≤ j) :
    9 * arrow j 3 3 ≤ arrow j 3 5 := by
  have h4 : 3 * arrow j 3 3 ≤ arrow j 3 4 := arrow_succ3 hj 3
  have h5 : 3 * arrow j 3 4 ≤ arrow j 3 5 := arrow_succ3 hj 4
  omega

private theorem arrow_j_3_5_ge_pow3 (j : Nat) (hj : 2 ≤ j) :
    3 ^ (j + 9) ≤ arrow j 3 5 := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have h1 : arrow (j' + 1) 3 5 = arrow j' 3 (arrow (j' + 1) 3 4) := arrow_succ_succ j' 3 4
  have h2 : 3 ^ (arrow (j' + 1) 3 4) ≤ arrow j' 3 (arrow (j' + 1) 3 4) := arrow_3_ge_pow3 (by omega)
  have h3 : (j' + 1) + 9 ≤ arrow (j' + 1) 3 3 := arrow_33 (j' + 1)
  have h4 : arrow (j' + 1) 3 3 ≤ arrow (j' + 1) 3 4 :=
    arrow_mono (a := 3) (k := j' + 1) (by omega) (by omega)
  have h5 : 3 ^ ((j' + 1) + 9) ≤ 3 ^ (arrow (j' + 1) 3 4) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_trans h3 h4)
  rw [h1]
  exact Nat.le_trans h5 h2

private theorem lin_pow3_succ (k : Nat) : 2 * (k + 2) + 10 ≤ 3 ^ (k + 3) := by
  induction k with
  | zero => decide
  | succ k ih => rw [show (k + 1) + 3 = (k + 3) + 1 by omega, Nat.pow_succ]; omega

private theorem s_round1_clear_aux (b1v b2v B1 : Nat)
    (hb1 : b1v = U 1 12) (hb2 : b2v = U 2 b1v) (hB1 : B1 = U 3 b2v) :
    ∃ M1,
      arrow 3 3 3 < M1 ∧
      M1 + 10 ≤ B1 ∧
      2 * B1 + 9 = 5 * 3 ^ (M1 + 1) ∧
      SyncB (2 * B1) 0 B1 0 (Kc [0, 1, 1, 1] 4 0)
        (Ecfg 4 (srep [b1, b1, b0, b0] (B1 + 1 - 4) (b1 ▸ₛ const0))) := by
  have h1 := s_R1ITER (b1 ▸ₛ const0) 4 [0, 1, 1, 1] 0
  rw [show 0 + 3 * 4 = 12 by omega] at h1
  have h2 := s_CDP (b1 ▸ₛ const0) 1 1 [1, 1] 12 (by omega)
  simp only [iter] at h2
  rw [← hb1] at h2
  have hb1_ge : 13 ≤ b1v := by rw [hb1]; have := U_ge 1 12; omega
  have h3 := s_CDP (b1 ▸ₛ const0) 2 1 [1] b1v (by omega)
  simp only [iter] at h3
  rw [← hb2] at h3
  have hb2_ge : 5 ≤ b2v := by
    rw [hb2]
    have hlow := U_lower 2 b1v
    have h33 := arrow_33 2
    have hm := arrow_mono (a := 3) (k := 2) (x := 3) (y := b1v + 3 - 2) (by omega) (by omega)
    omega
  have h4 := s_CDP (b1 ▸ₛ const0) 3 1 [] b2v (by omega)
  have h10 : ¬ ((1 : Nat) = 0) := by omega
  have h21 : ¬ (2 ≤ (1 : Nat)) := by omega
  simp only [iter, List.append_nil, cdpB0, cdpSurp, h10, h21, ↓reduceIte] at h4
  rw [← hB1] at h4
  obtain ⟨M1, _, h3adic⟩ := U_pos_3adic 3 (by omega) b2v (by omega)
  rw [← hB1] at h3adic
  have hB1_a5 : arrow 3 3 5 ≤ B1 := by
    rw [hB1]
    have hlow := U_lower 3 b2v
    have hm := arrow_mono (a := 3) (k := 3) (x := 5) (y := b2v + 3 - 3) (by omega) (by omega)
    exact Nat.le_trans hm hlow
  have hB1_pow : 3 ^ (arrow 3 3 3 + 2) ≤ B1 := by
    have h_a5 : arrow 3 3 5 = arrow 2 3 (arrow 3 3 4) := arrow_succ_succ 2 3 4
    have h_a4 : arrow 3 3 4 = arrow 2 3 (arrow 3 3 3) := arrow_succ_succ 2 3 3
    have ha3_ge : 12 ≤ arrow 3 3 3 := arrow_33 3
    have ha4_ge : arrow 3 3 3 + 2 ≤ arrow 3 3 4 := by
      have hgt := arrow_3x 2 (arrow 3 3 3); rw [h_a4]; omega
    have hpow1 : 3 ^ (arrow 3 3 3 + 2) ≤ 3 ^ (arrow 3 3 4) := Nat.pow_le_pow_right (by omega) ha4_ge
    have hpow2 : 3 ^ (arrow 3 3 4) ≤ arrow 2 3 (arrow 3 3 4) := arrow_3_ge_pow3 (by omega)
    rw [← h_a5] at hpow2
    exact Nat.le_trans (Nat.le_trans hpow1 hpow2) hB1_a5
  have hM1_gt : arrow 3 3 3 < M1 := by have := exp_ge_of_pow3_le h3adic hB1_pow; omega
  have hB1_ge : M1 + 10 ≤ B1 := by
    have hM1_ge : 2 ≤ M1 := by have := arrow_3_3_3_gt_64; omega
    have hl := lin_pow3_succ (M1 - 2)
    rw [show M1 - 2 + 2 = M1 by omega, show M1 - 2 + 3 = M1 + 1 by omega] at hl
    omega
  have h5 := s_R4x 4 B1 (by omega)
  exact ⟨M1, hM1_gt, hB1_ge, h3adic,
         (h1.trans (h2.trans (h3.trans (h4.trans h5)))).weaken (by omega) (by omega) (by omega)⟩

private theorem s_round1_clear :
    ∃ B1 M1,
      arrow 3 3 3 < M1 ∧
      M1 + 10 ≤ B1 ∧
      2 * B1 + 9 = 5 * 3 ^ (M1 + 1) ∧
      SyncB (2 * B1) 0 B1 0 (Kc [0, 1, 1, 1] 4 0)
        (Ecfg 4 (srep [b1, b1, b0, b0] (B1 + 1 - 4) (b1 ▸ₛ const0))) := by
  obtain ⟨M1, h1, h2, h3, h4⟩ := s_round1_clear_aux (U 1 12) (U 2 (U 1 12)) (U 3 (U 2 (U 1 12))) rfl rfl rfl
  exact ⟨U 3 (U 2 (U 1 12)), M1, h1, h2, h3, h4⟩

private theorem s_advance_round (M1 k B : Nat) (hk : 4 ≤ k) (hB : k + 5 ≤ B) (hmod : k % 3 ≠ 0) :
    ∃ k' B' M',
      (k % 3 = 1 → 3 * k' + 2 * k = 3 * B + 5) ∧
      (k % 3 = 2 → 3 * k' + 2 * k = 3 * B + 1) ∧
      arrow (k' - 1) 3 5 ≤ B' ∧
      k' + 5 ≤ B' ∧
      2 * B' + 9 = 5 * 3 ^ (M' + 1) ∧
      (M1 + 5 ≤ k' → (3 : Int) ^ (M1 + 2) ∣ (2 * (B' : Int) + 9)) ∧
      SyncB (2 * B') 0 B' (2 * k)
        (Ecfg k (srep [b1, b1, b0, b0] (B + 1 - k) (b1 ▸ₛ const0)))
        (Ecfg k' (srep [b1, b1, b0, b0] (B' + 1 - k') (b1 ▸ₛ const0))) := by
  have hN : 2 ≤ B + 1 - k := by omega
  have hcase : k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hcase with h1 | h2
  · obtain ⟨ps, hps_ne, hpos, hlen_eq, hstep⟩ := s_round_step_mod1 k (B + 1 - k) hk h1 hN
    let k' := ps.length + 1 + (B + 1 - k - 1)
    have hNk : B + 1 - k + k - 1 = B := by omega
    rw [hNk] at hlen_eq
    obtain ⟨B', M', hlow5, hBk', h3adic, hclr⟩ :=
      s_clear_round_list ps hps_ne hpos (B + 1 - k - 1) (by omega) 1 (by omega)
    have hr4 := s_R4x k' B' (by omega)
    refine ⟨k', B', M', fun _ => hlen_eq, fun h => by omega, hlow5, hBk', h3adic, ?_,
      (hstep.trans (hclr.trans hr4)).weaken (by omega) (by omega) (by omega)⟩
    intro hk'M1
    have hpow : 3 ^ (M1 + 13) ≤ B' := by
      have h1a : 3 ^ ((k' - 1) + 9) ≤ arrow (k' - 1) 3 5 := arrow_j_3_5_ge_pow3 (k' - 1) (by omega)
      have h1b : 3 ^ (M1 + 13) ≤ 3 ^ ((k' - 1) + 9) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.le_trans (Nat.le_trans h1b h1a) hlow5
    have hM' : M1 + 13 ≤ M' + 1 := exp_ge_of_pow3_le h3adic hpow
    have h3int : 2 * (B' : Int) + 9 = 5 * (3 : Int) ^ (M' + 1) := nat_3adic_to_int h3adic
    rw [h3int]
    obtain ⟨c, hc⟩ := pow3_dvd_of_le (a := M1 + 2) (b := M' + 1) (by omega)
    exact ⟨5 * c, by rw [hc]; rw [Int.mul_comm 5, Int.mul_assoc]; rw [Int.mul_comm c 5]⟩
  · have hk5 : 5 ≤ k := by omega
    obtain ⟨a_new, ps, ha_new, hps_ne, hpos, hlen_eq, hstep⟩ := s_round_step_mod2 k (B + 1 - k) hk5 h2 hN
    let k' := ps.length + 1 + (B + 1 - k - 1)
    have hNk : B + 1 - k + k - 1 = B := by omega
    rw [hNk] at hlen_eq
    obtain ⟨B', M', hlow5, hBk', h3adic, hclr⟩ :=
      s_clear_round_list ps hps_ne hpos (B + 1 - k - 1) (by omega) a_new ha_new
    have hr4 := s_R4x k' B' (by omega)
    refine ⟨k', B', M', fun h => by omega, fun _ => hlen_eq, hlow5, hBk', h3adic, ?_,
      (hstep.trans (hclr.trans hr4)).weaken (by omega) (by omega) (by omega)⟩
    intro hk'M1
    have hpow : 3 ^ (M1 + 13) ≤ B' := by
      have h1a : 3 ^ ((k' - 1) + 9) ≤ arrow (k' - 1) 3 5 := arrow_j_3_5_ge_pow3 (k' - 1) (by omega)
      have h1b : 3 ^ (M1 + 13) ≤ 3 ^ ((k' - 1) + 9) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.le_trans (Nat.le_trans h1b h1a) hlow5
    have hM' : M1 + 13 ≤ M' + 1 := exp_ge_of_pow3_le h3adic hpow
    have h3int : 2 * (B' : Int) + 9 = 5 * (3 : Int) ^ (M' + 1) := nat_3adic_to_int h3adic
    rw [h3int]
    obtain ⟨c, hc⟩ := pow3_dvd_of_le (a := M1 + 2) (b := M' + 1) (by omega)
    exact ⟨5 * c, by rw [hc]; rw [Int.mul_comm 5, Int.mul_assoc]; rw [Int.mul_comm c 5]⟩

private theorem next_k_graham {g k B k' : Nat}
    (hkg : graham g + 2 ≤ k) (hlow : arrow (k - 1) 3 5 ≤ B) (hrel : 3 * B + 1 ≤ 3 * k' + 2 * k) :
    graham (g + 1) + 2 ≤ k' ∧ k + 1 ≤ k' := by
  have hg4 : 4 ≤ graham g := graham_ge_4 g
  have h1 : 9 * arrow (k - 1) 3 3 ≤ B := Nat.le_trans (arrow_j_3_5_ge_9 (k - 1) (by omega)) hlow
  have h2 : (k - 1) + 9 ≤ arrow (k - 1) 3 3 := arrow_33 (k - 1)
  have h3 : graham (g + 1) ≤ arrow (k - 1) 3 3 := arrow_level_le (by omega) (by omega)
  have h4 : 4 ≤ graham (g + 1) := graham_ge_4 (g + 1)
  omega

private theorem bound_N_ge {G1 G2 kF BF A : Nat}
    (hkF : 4 ≤ kF) (h9 : 9 * A ≤ BF) (hkA : (kF - 1) + 9 ≤ A) (hkG : G2 + 2 ≤ kF) (hG : G1 ≤ G2) :
    G1 + 1 ≤ BF + 1 - kF - 1 := by omega

private theorem round1_arith {M1 B1 k2 : Nat}
    (hB1_int : 2 * (B1 : Int) + 9 = 5 * (3 : Int) ^ (M1 + 1))
    (hk2_rel : 3 * k2 + 2 * 4 = 3 * B1 + 5) :
    2 * (k2 : Int) + 5 = 5 * (3 : Int) ^ (M1 + 1) - 6 ∧ k2 % 3 = 2 := by
  have hq2 : 2 * (k2 : Int) + 5 = 5 * (3 : Int) ^ (M1 + 1) - 6 := by omega
  have hpow := pow3_succ_int M1
  exact ⟨hq2, by omega⟩

private theorem round2_arith {M1 k2 B2 k3 : Nat} {d2 : Int} (hM1 : 2 ≤ M1)
    (hq2 : 2 * (k2 : Int) + 5 = 5 * (3 : Int) ^ (M1 + 1) - 6)
    (hd2 : 2 * (B2 : Int) + 9 = (3 : Int) ^ (M1 + 2) * d2)
    (hk3_rel : 3 * k3 + 2 * k2 = 3 * B2 + 1) :
    2 * (k3 : Int) + 5 = (3 : Int) ^ (M1 + 2) * d2 - 10 * (3 : Int) ^ M1 + 4 ∧ k3 % 3 = 1 := by
  have hq3 : 2 * (k3 : Int) + 5 = (3 : Int) ^ (M1 + 2) * d2 - 10 * (3 : Int) ^ M1 + 4 := by
    have hstep : 3 * (2 * (k3 : Int) + 5) = 3 * (2 * (B2 : Int) + 9) - 2 * (2 * (k2 : Int) + 5) := by omega
    rw [hd2, hq2, pow3_succ_int M1] at hstep
    omega
  have hk3_mod : k3 % 3 = 1 := by
    obtain ⟨u1, hu1⟩ := pow3_dvd_of_le (a := 1) (b := M1) (by omega)
    obtain ⟨u2, hu2⟩ := pow3_dvd_of_le (a := 1) (b := M1 + 2) (by omega)
    rw [int_pow_one] at hu1 hu2
    have hq3' := hq3
    rw [hu1, hu2, Int.mul_assoc 3 u2 d2] at hq3'
    omega
  exact ⟨hq3, hk3_mod⟩

private theorem round3_arith {M1 k3 B3 k4 : Nat} {d2 d3 : Int} (hM1 : 2 ≤ M1)
    (hq3 : 2 * (k3 : Int) + 5 = (3 : Int) ^ (M1 + 2) * d2 - 10 * (3 : Int) ^ M1 + 4)
    (hd3 : 2 * (B3 : Int) + 9 = (3 : Int) ^ (M1 + 2) * d3)
    (hk4_rel : 3 * k4 + 2 * k3 = 3 * B3 + 5) :
    (3 : Int) ^ (M1 + 1) ∣ ((2 * (k4 : Int) + 5) - 20 * (3 : Int) ^ (M1 - 1)) := by
  have hstep : 3 * (2 * (k4 : Int) + 5) = 3 * (2 * (B3 : Int) + 9) - 2 * (2 * (k3 : Int) + 5) + 8 := by omega
  rw [hd3, hq3] at hstep
  exact round3_to_round4_3adic hM1 hstep

private theorem loop_mod2_arith {M1 j kj : Nat} (hj : j + 1 ≤ M1 - 1)
    (hinvj : (3 : Int) ^ (M1 + 1 - j) ∣
      ((2 * (kj : Int) + 5) - (-2 : Int) ^ j * 20 * (3 : Int) ^ (M1 - 1 - j))) :
    kj % 3 = 2 := by
  obtain ⟨c, hc⟩ := hinvj
  obtain ⟨u1, hu1⟩ := pow3_dvd_of_le (a := 1) (b := M1 + 1 - j) (by omega)
  obtain ⟨u2, hu2⟩ := pow3_dvd_of_le (a := 1) (b := M1 - 1 - j) (by omega)
  rw [int_pow_one] at hu1 hu2
  rw [hu1, hu2] at hc
  have hmul1 : (-2 : Int) ^ j * 20 * (3 * u2) = 3 * ((-2 : Int) ^ j * 20 * u2) := by
    rw [← Int.mul_assoc, Int.mul_comm ((-2 : Int) ^ j * 20) 3, Int.mul_assoc]
  have hmul2 : 3 * u1 * c = 3 * (u1 * c) := Int.mul_assoc 3 u1 c
  rw [hmul1, hmul2] at hc
  omega

private theorem loop_final_mod0_arith {M1 kF : Nat} (hM1 : 2 ≤ M1)
    (hinvF : (3 : Int) ^ (M1 + 1 - (M1 - 1)) ∣
      ((2 * (kF : Int) + 5) - (-2 : Int) ^ (M1 - 1) * 20 * (3 : Int) ^ (M1 - 1 - (M1 - 1)))) :
    kF % 3 = 0 := by
  rw [show M1 - 1 - (M1 - 1) = 0 by omega, show M1 + 1 - (M1 - 1) = 2 by omega] at hinvF
  simp only [Int.pow_zero, Int.mul_one] at hinvF
  obtain ⟨c, hc⟩ := hinvF
  obtain ⟨m, hm⟩ := neg2_pow_mod3 (M1 - 1)
  have hpow2 : (3 : Int) ^ 2 = 9 := by decide
  rw [hpow2] at hc
  have hneg : (-2 : Int) ^ (M1 - 1) = 3 * m + 1 := by omega
  rw [hneg] at hc
  omega

private theorem arrow_ge_9k {k B : Nat} (hk : 4 ≤ k) (hlow : arrow (k - 1) 3 5 ≤ B) :
    9 * k ≤ B := by
  have h9 : 9 * arrow (k - 1) 3 3 ≤ B := Nat.le_trans (arrow_j_3_5_ge_9 (k - 1) (by omega)) hlow
  have hkA : (k - 1) + 9 ≤ arrow (k - 1) 3 3 := arrow_33 (k - 1)
  omega

private theorem stream_sync_halts_from_round1
    (G : Nat → Nat)
    (hG0 : G 0 = 4)
    (hG_step : ∀ {g k B k'}, G g + 2 ≤ k → arrow (k - 1) 3 5 ≤ B →
      3 * B + 1 ≤ 3 * k' + 2 * k → G (g + 1) + 2 ≤ k' ∧ k + 1 ≤ k')
    (hG_mono : ∀ {m n}, m ≤ n → G m ≤ G n)
    (T B1 M1 : Nat)
    (hT64 : 64 < T)
    (hM1_gt : T < M1)
    (hB1_ge : M1 + 10 ≤ B1)
    (hB1_3adic : 2 * B1 + 9 = 5 * 3 ^ (M1 + 1))
    (hr1 : SyncB (2 * B1) 0 B1 0 (Kc [0, 1, 1, 1] 4 0)
      (Ecfg 4 (srep [b1, b1, b0, b0] (B1 + 1 - 4) (b1 ▸ₛ const0)))) :
    ∃ c, c.state = Q.I ∧ c.cur = b1 ∧
      SideHasOnes c.right (G T + 1) ∧
      SyncB (6 * (G T) + 21) 11 (6 * (G T) + 14) 0 blankCfg c := by
  have hstart := blank_to_K4_sync
  have hM1_ge2 : 2 ≤ M1 := by omega
  have hB1_int : 2 * (B1 : Int) + 9 = 5 * (3 : Int) ^ (M1 + 1) := nat_3adic_to_int hB1_3adic
  have hreach1 : SyncB 21 11 (B1 + 14) 0 blankCfg
      (Ecfg 4 (srep [b1, b1, b0, b0] (B1 + 1 - 4) (b1 ▸ₛ const0))) :=
    (hstart.trans hr1).weaken (by omega) (by omega) (by omega)

  -- Round 1 → Round 2 (`k1 = 4`, `k1 % 3 = 1`)
  obtain ⟨k2, B2, M2, hrel1, _, hlow2, hBk2, _, hB2_dvd, h12⟩ :=
    s_advance_round M1 4 B1 (by omega) (by omega) (by omega)
  have hk2_rel : 3 * k2 + 2 * 4 = 3 * B1 + 5 := hrel1 rfl
  have hk2_M1 : M1 + 5 ≤ k2 := by omega
  have hk2_g0 : G 0 + 2 ≤ k2 := by omega
  obtain ⟨hq2, hk2_mod⟩ := round1_arith hB1_int hk2_rel
  have hB2_div : (3 : Int) ^ (M1 + 2) ∣ (2 * (B2 : Int) + 9) := hB2_dvd hk2_M1
  have hreach2 : SyncB (2 * B2 + 21) 11 (B2 + 14) 0 blankCfg
      (Ecfg k2 (srep [b1, b1, b0, b0] (B2 + 1 - k2) (b1 ▸ₛ const0))) :=
    (hreach1.trans h12).weaken (by omega) (by omega) (by omega)
  clear hB1_3adic hB1_int hrel1 hk2_rel hB2_dvd hreach1 h12

  -- Round 2 → Round 3 (`k2 % 3 = 2`)
  obtain ⟨k3, B3, M3, _, hrel2, hlow3, hBk3, _, hB3_dvd, h23⟩ :=
    s_advance_round M1 k2 B2 (by omega) hBk2 (by omega)
  have hk3_rel : 3 * k3 + 2 * k2 = 3 * B2 + 1 := hrel2 hk2_mod
  have ⟨hk3_g1, hk3_gt⟩ := hG_step (k' := k3) hk2_g0 hlow2 (Nat.le_of_eq hk3_rel.symm)
  have hk3_M1 : M1 + 5 ≤ k3 := by omega
  have hB3_div : (3 : Int) ^ (M1 + 2) ∣ (2 * (B3 : Int) + 9) := hB3_dvd hk3_M1
  have hB2_9k : 9 * k2 ≤ B2 := arrow_ge_9k (by omega) hlow2
  have hreach3 : SyncB (2 * B3 + 21) 11 (B3 + 14) 0 blankCfg
      (Ecfg k3 (srep [b1, b1, b0, b0] (B3 + 1 - k3) (b1 ▸ₛ const0))) :=
    (hreach2.trans h23).weaken (by omega) (by omega) (by omega)
  obtain ⟨d2, hd2⟩ := hB2_div
  obtain ⟨hq3, hk3_mod⟩ := round2_arith hM1_ge2 hq2 hd2 hk3_rel
  clear hq2 hk2_mod hd2 hrel2 hlow2 hBk2 hk2_g0 hk2_M1 hk3_rel hB3_dvd hB2_9k hreach2 h23

  -- Round 3 → Round 4 (`k3 % 3 = 1`)
  obtain ⟨k4, B4, M4, hrel3, _, hlow4, hBk4, _, hB4_dvd, h34⟩ :=
    s_advance_round M1 k3 B3 (by omega) hBk3 (by omega)
  have hk4_rel : 3 * k4 + 2 * k3 = 3 * B3 + 5 := hrel3 hk3_mod
  have hk4_ge : 3 * B3 + 1 ≤ 3 * k4 + 2 * k3 := by omega
  have ⟨hk4_g2, hk4_gt⟩ := hG_step (k' := k4) hk3_g1 hlow3 hk4_ge
  have hk4_M1 : M1 + 5 ≤ k4 := by omega
  have hB4_div : (3 : Int) ^ (M1 + 2) ∣ (2 * (B4 : Int) + 9) := hB4_dvd hk4_M1
  have hB3_9k : 9 * k3 ≤ B3 := arrow_ge_9k (by omega) hlow3
  have hreach4 : SyncB (2 * B4 + 21) 11 (B4 + 14) 0 blankCfg
      (Ecfg k4 (srep [b1, b1, b0, b0] (B4 + 1 - k4) (b1 ▸ₛ const0))) :=
    (hreach3.trans h34).weaken (by omega) (by omega) (by omega)
  obtain ⟨d3, hd3⟩ := hB3_div
  have hq4_inv := round3_arith hM1_ge2 hq3 hd3 hk4_rel
  clear hq3 hk3_mod hd3 hrel3 hlow3 hBk3 hk3_g1 hk3_M1 hk4_rel hk4_ge hB4_dvd hB3_9k hreach3 h34

  -- Main constructive induction from Round 4 to Round 4 + j (for all j ≤ M1 - 1)
  have hloop : ∀ j, j ≤ M1 - 1 →
      ∃ k B,
        SyncB (2 * B + 21) 11 (B + 14) 0 blankCfg
          (Ecfg k (srep [b1, b1, b0, b0] (B + 1 - k) (b1 ▸ₛ const0))) ∧
        k + 5 ≤ B ∧
        M1 + 5 ≤ k ∧
        G (2 + j) + 2 ≤ k ∧
        arrow (k - 1) 3 5 ≤ B ∧
        (3 : Int) ^ (M1 + 2) ∣ (2 * (B : Int) + 9) ∧
        (3 : Int) ^ (M1 + 1 - j) ∣
          ((2 * (k : Int) + 5) - (-2 : Int) ^ j * 20 * (3 : Int) ^ (M1 - 1 - j)) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨k4, B4, hreach4, hBk4, hk4_M1, hk4_g2, hlow4, hB4_div, ?_⟩
      simpa using hq4_inv
    | succ j ih =>
      obtain ⟨kj, Bj, hreachj, hBkj, hkj_M1, hkj_g, hlowj, hBj_div, hinvj⟩ := ih (by omega)
      have hkj_mod : kj % 3 = 2 := loop_mod2_arith hj hinvj
      obtain ⟨kj', Bj', Mj', _, hrelj, hlowj', hBkj', _, hBj'_dvd, hstepj⟩ :=
        s_advance_round M1 kj Bj (by omega) hBkj (by omega)
      have hkj'_rel : 3 * kj' + 2 * kj = 3 * Bj + 1 := hrelj hkj_mod
      have ⟨hkj'_g, hkj'_gt⟩ := hG_step (k' := kj') hkj_g hlowj (Nat.le_of_eq hkj'_rel.symm)
      have hkj'_M1 : M1 + 5 ≤ kj' := by omega
      have hBj'_div : (3 : Int) ^ (M1 + 2) ∣ (2 * (Bj' : Int) + 9) := hBj'_dvd hkj'_M1
      have hBj_9k : 9 * kj ≤ Bj := arrow_ge_9k (by omega) hlowj
      have hreachj' : SyncB (2 * Bj' + 21) 11 (Bj' + 14) 0 blankCfg
          (Ecfg kj' (srep [b1, b1, b0, b0] (Bj' + 1 - kj') (b1 ▸ₛ const0))) :=
        (hreachj.trans hstepj).weaken (by omega) (by omega) (by omega)
      have hst : 3 * (2 * (kj' : Int) + 5) = 3 * (2 * (Bj : Int) + 9) - 2 * (2 * (kj : Int) + 5) := by
        clear hinvj hBj_div hBj'_div hG_step hG_mono hG0 hT64 hM1_gt hB1_ge hq4_inv hB4_div
              hreachj hreachj' hstepj hreach4 hstart hr1
        omega
      have hinv_next := step_j_3adic hj hinvj hBj_div hst
      refine ⟨kj', Bj', hreachj', hBkj', hkj'_M1, ?_, hlowj', hBj'_div, hinv_next⟩
      rw [show 2 + (j + 1) = (2 + j) + 1 by omega]
      exact hkj'_g

  -- Final Round M1 + 3: `kF % 3 = 0` → UNCONDITIONAL SYNCHRONIZED HALT AT `I1`!
  obtain ⟨kF, BF, hreachF, hBkF, hkF_M1, hkF_g, hlowF, _, hinvF⟩ := hloop (M1 - 1) (Nat.le_refl _)
  have hkF_mod0 : kF % 3 = 0 := loop_final_mod0_arith hM1_ge2 hinvF
  obtain ⟨c_halt, hq, hb, hones, hfin⟩ :=
    s_round_halt_mod0 kF (BF + 1 - kF) (by omega) hkF_mod0 (by omega)
  have h9F : 9 * arrow (kF - 1) 3 3 ≤ BF := Nat.le_trans (arrow_j_3_5_ge_9 (kF - 1) (by omega)) hlowF
  have hkA : (kF - 1) + 9 ≤ arrow (kF - 1) 3 3 := arrow_33 (kF - 1)
  have hidx : T ≤ 2 + (M1 - 1) := by omega
  have hg_le : G T ≤ G (2 + (M1 - 1)) := hG_mono hidx
  have hN_ge : G T + 1 ≤ BF + 1 - kF - 1 := bound_N_ge (by omega) h9F hkA hkF_g hg_le
  have hBF_big : 9 * kF ≤ BF := by omega
  have hGT_kF : G T + 2 ≤ kF := by omega
  exact ⟨c_halt, hq, hb, hones.mono hN_ge,
         (hreachF.trans hfin).weaken (by omega) (by omega) (by omega)⟩

/-- **Headline Unconditional Theorem (`BB(9, 2)` 6-Machine Synchronized Activity Lattice):**
    Starting from the all-zero blank `Int → Bool` tape (`stdBlank`), ALL SIX machines
    (`P6_G64`, `P6_B0`, `P6_232`, `P6_B0_G0`, `R3_1`, `R4_1`) halt at the **EXACT SAME
    `StdCfg` `c`** (identical state `Q.I`, absolute integer head coordinate, and entire
    `Int → Bool` tape — hence identical final ones `σ = σ(P6_G64) > G(3↑↑↑3)`!), with
    exact step counts:
      - `P6_G64`   : `n`
      - `P6_B0`    : `n + 2 * b0`
      - `P6_232`   : `n + 2 * g0`
      - `P6_B0_G0` : `n + 2 * b0 + 2 * g0`
      - `R3_1`     : `n + 6 * d1`
      - `R4_1`     : `n + 2 * b0 + 6 * d1`
    where:
      - `b0 > 2 * graham (arrow 3 3 3)` (so `P6_B0` beats `P6_G64` by `> 4 * G(3↑↑↑3)`),
      - `g0 ≥ 11` (so `P6_232` unconditionally halts and beats `P6_G64` by `≥ 22`),
      - `6 * d1 - 2 * g0 > 6 * graham (arrow 3 3 3)` (so `R3_1` beats `P6_232` AND `R4_1`
        strictly beats ALL FIVE other machines — `P6_G64`, Codex's `P6_B0`, upstream's `P6_232`,
        `P6_B0_G0`, and `R3_1` — by MORE THAN `6 * graham (arrow 3 3 3)` steps!).

    **Honesty label:** Activity/steps `S(9, 2)` ONLY; final ones are strictly identical (`σ = σ(P6_G64)`). -/
theorem all_six_synchronized_activity_gain :
    ∃ (n b0 g0 d1 : Nat) (c : StdCfg),
      StdSteps P6_G64   n                      stdBlank c ∧ stdHalted P6_G64   c ∧
      StdSteps P6_B0    (n + 2 * b0)           stdBlank c ∧ stdHalted P6_B0    c ∧
      StdSteps P6_232   (n + 2 * g0)           stdBlank c ∧ stdHalted P6_232   c ∧
      StdSteps P6_B0_G0 (n + 2 * b0 + 2 * g0)  stdBlank c ∧ stdHalted P6_B0_G0 c ∧
      StdSteps R3_1     (n + 6 * d1)           stdBlank c ∧ stdHalted R3_1     c ∧
      StdSteps R4_1     (n + 2 * b0 + 6 * d1)  stdBlank c ∧ stdHalted R4_1     c ∧
      HasAtLeastOnes c.tape (graham (arrow 3 3 3) + 1) ∧
      graham (arrow 3 3 3) < n ∧
      2 * graham (arrow 3 3 3) + 7 ≤ b0 ∧
      11 ≤ g0 ∧
      2 * g0 + 6 * graham (arrow 3 3 3) + 14 ≤ 6 * d1 := by
  obtain ⟨B1, M1, hM1_gt, hB1_ge, hB1_3adic, hr1⟩ := s_round1_clear
  obtain ⟨c_stream, hq, hb, hones, ⟨n, b0, g0, d1, dh, hb0, hg0, hbal, hex⟩⟩ :=
    stream_sync_halts_from_round1 graham rfl
      (fun h1 h2 h3 => next_k_graham h1 h2 h3) (fun h => graham_mono h)
      (arrow 3 3 3) B1 M1 arrow_3_3_3_gt_64 hM1_gt hB1_ge hB1_3adic hr1
  obtain ⟨sp6, sb0, sg0, sbg, sr3, sr4⟩ := hex 0
  rw [toStd_blank] at sp6 sb0 sg0 sbg sr3 sr4
  obtain ⟨hp6, hb0h, hg0h, hbgh, hr3h, hr4h⟩ := halted_all_of_I1 hq hb (0 + dh)
  have hstd_ones : HasAtLeastOnes (toStd (0 + dh) c_stream).tape (graham (arrow 3 3 3) + 1) :=
    hones.toStdRight (0 + dh) c_stream
  have hn_ge : graham (arrow 3 3 3) + 1 ≤ n :=
    stdSteps_ge_of_hasAtLeastOnes P6_G64 n (graham (arrow 3 3 3) + 1) _ sp6 hstd_ones
  have hlt : graham (arrow 3 3 3) < n :=
    (fun {a b : Nat} (h : a + 1 ≤ b) => (by omega : a < b)) hn_ge
  have hb0' : 2 * graham (arrow 3 3 3) + 7 ≤ b0 :=
    (fun (g x : Nat) (h : 6 * g + 21 ≤ 3 * x) => (by omega : 2 * g + 7 ≤ x))
      (graham (arrow 3 3 3)) b0 hb0
  have hbal' : 2 * g0 + 6 * graham (arrow 3 3 3) + 14 ≤ 6 * d1 :=
    (fun (g x y : Nat) (h : 2 * x + (6 * g + 14) ≤ 6 * y + 0) =>
      (by omega : 2 * x + 6 * g + 14 ≤ 6 * y))
      (graham (arrow 3 3 3)) g0 d1 hbal
  exact ⟨n, b0, g0, d1, toStd (0 + dh) c_stream,
    sp6, hp6, sb0, hb0h, sg0, hg0h, sbg, hbgh, sr3, hr3h, sr4, hr4h,
    hstd_ones, hlt, hb0', hg0, hbal'⟩

/-- Direct corollary comparing `R4_1` against `P6_G64`, Codex's `P6_B0`, upstream's `P6_232`,
    and `P6_B0_G0` on their unique first-halt runs from blank tape (`stdBlank`). -/
theorem R4_1_strictly_beats_all_baselines
    {n_p6 n_b0 n_232 n_bg n_r3 n_r4 : Nat}
    {c_p6 c_b0 c_232 c_bg c_r3 c_r4 : StdCfg}
    (hp6  : StdSteps P6_G64   n_p6  stdBlank c_p6  ∧ stdHalted P6_G64   c_p6)
    (hb0  : StdSteps P6_B0    n_b0  stdBlank c_b0  ∧ stdHalted P6_B0    c_b0)
    (h232 : StdSteps P6_232   n_232 stdBlank c_232 ∧ stdHalted P6_232   c_232)
    (hbg  : StdSteps P6_B0_G0 n_bg  stdBlank c_bg  ∧ stdHalted P6_B0_G0 c_bg)
    (hr3  : StdSteps R3_1     n_r3  stdBlank c_r3  ∧ stdHalted R3_1     c_r3)
    (hr4  : StdSteps R4_1     n_r4  stdBlank c_r4  ∧ stdHalted R4_1     c_r4) :
    c_r4 = c_p6 ∧ c_b0 = c_p6 ∧ c_232 = c_p6 ∧ c_bg = c_p6 ∧ c_r3 = c_p6 ∧
    n_p6  + 10 * graham (arrow 3 3 3) + 50 ≤ n_r4 ∧
    n_b0  +  6 * graham (arrow 3 3 3) + 36 ≤ n_r4 ∧
    n_232 + 10 * graham (arrow 3 3 3) + 28 ≤ n_r4 ∧
    n_bg  +  6 * graham (arrow 3 3 3) + 14 ≤ n_r4 ∧
    n_r3  +  4 * graham (arrow 3 3 3) + 14 ≤ n_r4 := by
  obtain ⟨n, b0, g0, d1, c,
    sp6, thp6, sb0, thb0, sg0, thg0, sbg, thbg, sr3, thr3, sr4, thr4,
    _, _, hb0_lb, hg0_lb, hbal⟩ := all_six_synchronized_activity_gain
  have e1 := terminal_unique hp6.1  hp6.2  sp6 thp6
  have e2 := terminal_unique hb0.1  hb0.2  sb0 thb0
  have e3 := terminal_unique h232.1 h232.2 sg0 thg0
  have e4 := terminal_unique hbg.1  hbg.2  sbg thbg
  have e5 := terminal_unique hr3.1  hr3.2  sr3 thr3
  have e6 := terminal_unique hr4.1  hr4.2  sr4 thr4
  have harith : ∀ (G n b0 g0 d1 n_p6 n_b0 n_232 n_bg n_r3 n_r4 : Nat),
      n_p6 = n → n_b0 = n + 2 * b0 → n_232 = n + 2 * g0 →
      n_bg = n + 2 * b0 + 2 * g0 → n_r3 = n + 6 * d1 → n_r4 = n + 2 * b0 + 6 * d1 →
      2 * G + 7 ≤ b0 → 11 ≤ g0 → 2 * g0 + 6 * G + 14 ≤ 6 * d1 →
      n_p6  + 10 * G + 50 ≤ n_r4 ∧
      n_b0  +  6 * G + 36 ≤ n_r4 ∧
      n_232 + 10 * G + 28 ≤ n_r4 ∧
      n_bg  +  6 * G + 14 ≤ n_r4 ∧
      n_r3  +  4 * G + 14 ≤ n_r4 := by
    intro G n b0 g0 d1 n_p6 n_b0 n_232 n_bg n_r3 n_r4 h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ :=
    harith (graham (arrow 3 3 3)) n b0 g0 d1 n_p6 n_b0 n_232 n_bg n_r3 n_r4
      e1.1 e2.1 e3.1 e4.1 e5.1 e6.1 hb0_lb hg0_lb hbal
  exact ⟨e6.2.trans e1.2.symm, e2.2.trans e1.2.symm, e3.2.trans e1.2.symm,
         e4.2.trans e1.2.symm, e5.2.trans e1.2.symm, a1, a2, a3, a4, a5⟩

#print axioms P6_B0_table
#print axioms P6_232_table
#print axioms P6_B0_G0_table
#print axioms R3_1_table
#print axioms R4_1_table
#print axioms blank_to_K4_sync
#print axioms all_six_synchronized_activity_gain
#print axioms R4_1_strictly_beats_all_baselines

end BB9.R4Activity
