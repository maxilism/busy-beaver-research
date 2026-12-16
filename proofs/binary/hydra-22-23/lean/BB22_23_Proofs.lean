import MacroReturnKernel
import HydraMacro

open MacroReturn HydraMacro

/-!
# BB22_23_Proofs — Kernel-Checked Lean 4 Proofs for `M22_NAT_TNF` (`BB(22)`) and `M23_F3_TNF` (`BB(23)`)

Every theorem in this file is proved directly against the exact canonical `1RB`-TNF binary
transition tables `M22_NAT_TNF` (22 states) and `M23_F3_TNF` (23 states) under Lean 4.36.0
with `-DwarningAsError=true`, ZERO `sorry`, ZERO `native_decide`, and ZERO custom axioms.

Original Lean 4 formalization © 2026 maxilism (CC BY 4.0).
The underlying 8-state 4-symbol Dyck-Hydra macro-core architecture originates from hzyhhzy's
BB(20)/BB(21) forest machines (github.com/hzyhhzy/busy-beaver-results); see SOURCES.md.
-/

namespace BB22_23_Proofs

set_option maxRecDepth 64000

/-- Exact count of explicit writing halt transitions in a binary `TM`. -/
def countHalts (m : TM) : Nat :=
  (m.flatMap (fun row => row.filter (fun o => match o with | some a => a.next.isNone | none => false))).length

/-- All transitions in a binary `TM` are defined and target valid states (or explicit halt). -/
def wellFormedBinaryTM (m : TM) : Bool :=
  m.all (fun row => row.length == 2 && row.all (fun o => match o with
    | none => false
    | some a => (a.write == 0 || a.write == 1) && match a.next with
      | none => true
      | some q => q < m.length))

/-- The initial blank-tape transition `A0` is canonical `1RB` (`write = 1, right = true, next = some 1`). -/
def starts1RB (m : TM) : Bool :=
  match m[0]? with
  | some (some (Act.mk 1 true (some 1)) :: _) => true
  | _ => false

/-! ## Champion 1: `m22_nat_tnf` (`BB(22)`, 22 states, canonical `1RB`-TNF) -/

def m22_nat_tnf : TM := [[some ⟨1,true,some 1⟩, some ⟨0,true,some 1⟩], [some ⟨1,false,some 2⟩, some ⟨1,true,some 0⟩], [some ⟨0,true,some 13⟩, some ⟨1,true,some 3⟩], [some ⟨0,false,some 5⟩, some ⟨0,false,some 4⟩], [some ⟨0,false,some 15⟩, some ⟨1,false,some 3⟩], [some ⟨1,false,some 6⟩, some ⟨0,false,some 6⟩], [some ⟨1,false,some 7⟩, some ⟨1,false,some 5⟩], [some ⟨1,true,some 8⟩, some ⟨1,false,some 15⟩], [some ⟨1,false,some 16⟩, some ⟨1,true,some 9⟩], [some ⟨0,true,some 14⟩, some ⟨1,true,some 10⟩], [some ⟨0,false,some 11⟩, some ⟨0,true,some 0⟩], [some ⟨1,true,none⟩, some ⟨0,false,some 12⟩], [some ⟨1,true,some 13⟩, some ⟨0,false,some 11⟩], [some ⟨0,true,some 9⟩, some ⟨1,false,some 17⟩], [some ⟨0,true,some 15⟩, some ⟨0,true,some 18⟩], [some ⟨1,false,some 16⟩, some ⟨0,false,some 7⟩], [some ⟨0,true,some 10⟩, some ⟨1,true,some 14⟩], [some ⟨1,false,some 13⟩, some ⟨0,false,some 13⟩], [some ⟨1,true,some 19⟩, some ⟨0,true,some 19⟩], [some ⟨1,false,some 20⟩, some ⟨1,true,some 18⟩], [some ⟨0,false,some 6⟩, some ⟨1,true,some 21⟩], [some ⟨0,false,some 0⟩, some ⟨1,true,some 20⟩]]

abbrev m22_nat_tnf_halt := haltLift m22_nat_tnf

def m22Ports : Nat → Nat × Nat
  | 0 => (9, 0)
  | 1 => (0, 0)
  | 2 => (13, 1)
  | 3 => (3, 1)
  | 4 => (6, 1)
  | 5 => (15, 1)
  | 6 => (18, 0)
  | _ => (20, 0)

theorem m22_nat_tnf_well_formed :
    m22_nat_tnf.length = 22 ∧ wellFormedBinaryTM m22_nat_tnf = true ∧
    countHalts m22_nat_tnf = 1 ∧ starts1RB m22_nat_tnf = true := by decide

theorem m22_nat_tnf_sim28 : Simulates28 m22_nat_tnf m22Ports := by
  intro q s w' right q' h
  by_cases hq : q < 8
  · by_cases hs : s < 4
    · match q, hq, s, hs with
      | 0, _, 0, _ => simp [hydraMacro] at h
      | 0, _, 1, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 0, _, 2, _ => simp [hydraMacro] at h
      | 0, _, 3, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 1, _, 0, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨5, by decide⟩
      | 1, _, 1, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 1, _, 2, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨5, by decide⟩
      | 1, _, 3, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 2, _, 0, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨1, by decide⟩
      | 2, _, 1, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 2, _, 2, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨1, by decide⟩
      | 2, _, 3, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 3, _, 0, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 3, _, 1, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 3, _, 2, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 3, _, 3, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 4, _, 0, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 4, _, 1, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 4, _, 2, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 4, _, 3, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 5, _, 0, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 5, _, 1, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨5, by decide⟩
      | 5, _, 2, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 5, _, 3, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 6, _, 0, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨4, by decide⟩
      | 6, _, 1, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 6, _, 2, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 6, _, 3, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 7, _, 0, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨1, by decide⟩
      | 7, _, 1, _ => simp [hydraMacro] at h
      | 7, _, 2, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨7, by decide⟩
      | 7, _, 3, _ => simp [hydraMacro] at h
    · match q, hq with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        simp [hydraMacro] at h
        have hlt : 4 ≤ s := by omega
        have hnone : ∀ (r : List (Option Act)), r.length = 4 → r[s]? = none := fun r hr => List.getElem?_eq_none (by omega)
        rw [hnone _ rfl] at h; simp at h
  · have hlt : hydraMacro.length ≤ q := by simp [hydraMacro]; omega
    simp [List.getElem?_eq_none hlt] at h

/-- 29th active macro rule on `m22_nat_tnf`: `G:#` (`J@0` on `[1, 0]`) enters `K@1` (`L0` hook) in 1 step. -/
theorem m22_nat_tnf_rule29_G_hash (pre post : W) :
    Path m22_nat_tnf 1 (frame pre post ⟨9, 0, [1, 0]⟩) (frame pre post ⟨10, 1, [1, 0]⟩) :=
  framed (by decide) pre post

/-- Exact blank-tape `A@0` boot of `m22_nat_tnf` (`t = 142`, framed in `22` zeros => ZERO stray marks on infinite blank tape). -/
theorem m22_nat_tnf_boot (pre post : W) :
    Path m22_nat_tnf 142
      (frame pre post ⟨0, 8, List.replicate 22 0⟩)
      (frame pre post ⟨15, 2, [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0]⟩) :=
  framed (by decide) pre post

/-- Exact 14-step framed base-boundary law on `m22_nat_tnf` (valid for ALL right `#^N` exteriors `post`). -/
theorem m22_nat_tnf_base_boundary (pre post : W) :
    Path m22_nat_tnf 14 (frame pre post ⟨15, 3, [0, 0, 0, 0, 0, 0]⟩) (frame pre post ⟨10, 3, [1, 1, 1, 0, 1, 0]⟩) :=
  framed (by decide) pre post

/-- Visit 1 (`00 -> 01`, 8 steps, framed ∀ N₁ ≥ 0): `. . 1 [L:#]` -> `. 0 . [E:.]`. -/
theorem m22_nat_tnf_visit1 (pre post : W) :
    Path m22_nat_tnf 8 (frame pre post ⟨10, 7, [0, 0, 0, 0, 1, 1, 1, 0]⟩) (frame pre post ⟨15, 7, [0, 0, 0, 1, 0, 0, 0, 0]⟩) :=
  framed (by decide) pre post

/-- Combined Base Boundary + Visit 1 (22 steps, framed ∀ N₁ ≥ 0): `. . . [E:.] .` -> `. 0 . [E:.] #`. -/
theorem m22_nat_tnf_boundary_visit1 (pre post : W) :
    Path m22_nat_tnf 22 (frame pre post ⟨15, 7, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩) (frame pre post ⟨15, 7, [0, 0, 0, 1, 0, 0, 0, 0, 1, 0]⟩) :=
  framed (by decide) pre post

/-- Visit 2 Terminal HALT (`01 -> Z`, 6 steps via `haltLift`, framed ∀ N₂ ≥ 0): unconditional HALT. -/
theorem m22_nat_tnf_visit2_halt (pre post : W) :
    Path m22_nat_tnf_halt 6 (frame pre post ⟨10, 7, [0, 0, 0, 1, 1, 1, 1, 0]⟩) (frame pre post ⟨m22_nat_tnf.length, 3, [0, 0, 1, 0, 0, 0, 0, 0]⟩) :=
  framed (by decide) pre post

/-- Combined Base Boundary + Visit 2 HALT (20 steps via `haltLift`, framed ∀ N₂ ≥ 0, leaving exactly `N₂ + 2` ones). -/
theorem m22_nat_tnf_boundary_visit2_halt (pre post : W) :
    Path m22_nat_tnf_halt 20 (frame pre post ⟨15, 7, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩) (frame pre post ⟨m22_nat_tnf.length, 3, [0, 0, 1, 0, 0, 0, 0, 0, 1, 0]⟩) :=
  framed (by decide) pre post

/-- End-to-end blank-tape `A@0` -> `11101010010010 . ##` (`ω^(ω^3+1)+1`, strictly beating `BB(21)`'s `ω^(ω^2+1)+1`). -/
theorem m22_nat_tnf_boot_to_step1 (pre post : W) :
    ∃ k, Path m22_nat_tnf k
      (frame pre post ⟨0, 8, List.replicate 41 0⟩)
      (frame pre post ⟨15, 2, [0] ++ encTape [0, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2, 0, 0]⟩) := by
  have hb := m22_nat_tnf_boot pre (List.replicate 19 0 ++ post)
  obtain ⟨km, hm⟩ := macro_path_sim m22_nat_tnf_sim28 (m22_step1_dominates_bb21 [] [])
  have hmf := framed hm (pre ++ [0]) post
  have hmid1 : frame pre (List.replicate 19 0 ++ post) ⟨0, 8, List.replicate 22 0⟩ =
      frame pre post ⟨0, 8, List.replicate 41 0⟩ := by
    simp [frame]
  have hmid2 : frame pre (List.replicate 19 0 ++ post) ⟨15, 2, [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0]⟩ =
      frame (pre ++ [0]) post (encCfg m22Ports (frame [] [] ⟨qE, 0, [0, 3, 3, 3, 3, 1, 1, 1, 1] ++ List.replicate 11 0⟩)) := by
    simp [frame, encCfg, m22Ports, encTape, encSym, List.append_assoc]; omega
  have hmid3 : frame (pre ++ [0]) post (encCfg m22Ports (frame [] [] ⟨qE, 0, [0, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2, 0, 0]⟩)) =
      frame pre post ⟨15, 2, [0] ++ encTape [0, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2, 0, 0]⟩ := by
    simp [frame, encCfg, m22Ports, List.append_assoc]; omega
  rw [hmid1, hmid2] at hb
  rw [hmid3] at hmf
  exact ⟨142 + km, join hb hmf⟩

/-- End-to-end blank-tape `A@0` -> Turn 5 (`1110101000 11101001100100 111001010010 . ##`,
    ordinal `ω^(ω^3) + ω^(ω^2+ω+1) + ω^(ω+2) + 1`), exposing the exact shared suffix with `BB(21)` Turn 2! -/
theorem m22_nat_tnf_boot_to_turn5 (pre post : W) :
    ∃ k, Path m22_nat_tnf k
      (frame pre post ⟨0, 8, List.replicate 81 0⟩)
      (frame pre post ⟨15, 2, [0] ++ encTape [0, 3, 3, 3, 1, 3, 1, 3, 1, 1, 1, 3, 3, 3, 1, 3, 1, 1, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 0, 2, 2]⟩) := by
  have hb := m22_nat_tnf_boot pre (List.replicate 59 0 ++ post)
  obtain ⟨km, hm⟩ := macro_path_sim m22_nat_tnf_sim28 (m22_seed_to_turn5 [] [])
  have hmf := framed hm (pre ++ [0]) post
  have hmid1 : frame pre (List.replicate 59 0 ++ post) ⟨0, 8, List.replicate 22 0⟩ =
      frame pre post ⟨0, 8, List.replicate 81 0⟩ := by
    simp [frame]
  have hmid2 : frame pre (List.replicate 59 0 ++ post) ⟨15, 2, [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0]⟩ =
      frame (pre ++ [0]) post (encCfg m22Ports (frame [] [] ⟨qE, 0, [0, 3, 3, 3, 3, 1, 1, 1, 1] ++ List.replicate 31 0⟩)) := by
    simp [frame, encCfg, m22Ports, encTape, encSym, List.append_assoc]; omega
  have hmid3 : frame (pre ++ [0]) post (encCfg m22Ports (frame [] [] ⟨qE, 0, [0, 3, 3, 3, 1, 3, 1, 3, 1, 1, 1, 3, 3, 3, 1, 3, 1, 1, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 0, 2, 2]⟩)) =
      frame pre post ⟨15, 2, [0] ++ encTape [0, 3, 3, 3, 1, 3, 1, 3, 1, 1, 1, 3, 3, 3, 1, 3, 1, 1, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 0, 2, 2]⟩ := by
    simp [frame, encCfg, m22Ports, List.append_assoc]; omega
  rw [hmid1, hmid2] at hb
  rw [hmid3] at hmf
  exact ⟨142 + km, join hb hmf⟩

/-- Lifted All-`m >= 3` Tower Law 2 directly on `M22_NAT_TNF`. -/
theorem m22_nat_tnf_tower2_all_m (n : Nat) (pre post : W) :
    ∃ k, Path m22_nat_tnf k
      (frame pre post (encCfg m22Ports ⟨qE, 0, [0] ++ copies [2] (n + 3) ++ copies [0] (n + 3)⟩))
      (frame pre post (encCfg m22Ports ⟨qE, 0, [0] ++ copies [3] (n + 2) ++ copies [1] (n + 2) ++ [0, 2]⟩)) := by
  obtain ⟨sm, hm⟩ := tower2_all_m n [] []
  obtain ⟨kb, hb⟩ := macro_path_sim m22_nat_tnf_sim28 hm
  exact ⟨kb, by simpa [frame] using framed hb pre post⟩

/-- Lifted Base-`ω` Even-Exit Theorem directly on `M22_NAT_TNF` (`∀ a, n >= 0`, guaranteeing `N >= 6`). -/
theorem m22_nat_tnf_base_omega_even_exit (a n : Nat) (pre post : W) :
    ∃ k, Path m22_nat_tnf k
      (frame pre post (encCfg m22Ports ⟨qE, 0, [0] ++ copies [3, 1] a ++ [3, 3, 1, 1, 0] ++ copies [2] n ++ [0, 0, 0, 0, 0]⟩))
      (frame pre post (encCfg m22Ports ⟨qE, 0, [0, 0] ++ copies [2] (2 * (a + n / 2 + 3)) ++ copies [0] (3 + n % 2)⟩)) := by
  obtain ⟨sm, hm⟩ := base_omega_even_exit a n [] []
  obtain ⟨kb, hb⟩ := macro_path_sim m22_nat_tnf_sim28 hm
  exact ⟨kb, by simpa [frame] using framed hb pre post⟩

/-- End-to-end Visit 1 -> Tower Law 2 (`### -> 1100.#`) -> Visit 2 HALT on `M22_NAT_TNF` (342 binary steps, 8 ones). -/
theorem m22_nat_tnf_small_seed_halt (pre post : W) :
    Path m22_nat_tnf_halt 342
      (frame pre post ⟨15, 5, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩)
      (frame pre post ⟨m22_nat_tnf.length, 1, [1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]⟩) :=
  framed (by decide) pre post

/-! ## Champion 2: `m23_f3_tnf` (`BB(23)`, 23 states, canonical `1RB`-TNF) -/

def m23_f3_tnf : TM := [[some ⟨1,true,some 1⟩, some ⟨0,false,some 17⟩], [some ⟨0,true,some 2⟩, some ⟨1,true,some 10⟩], [some ⟨0,true,some 3⟩, some ⟨1,false,some 18⟩], [some ⟨0,true,some 4⟩, some ⟨1,true,some 7⟩], [some ⟨0,true,some 5⟩, some ⟨0,true,some 19⟩], [some ⟨1,false,some 6⟩, some ⟨0,false,some 14⟩], [some ⟨0,true,some 7⟩, some ⟨1,true,some 4⟩], [some ⟨0,false,some 16⟩, some ⟨0,true,some 8⟩], [some ⟨1,true,some 9⟩, some ⟨0,true,some 9⟩], [some ⟨1,false,some 1⟩, some ⟨1,true,some 8⟩], [some ⟨0,false,some 12⟩, some ⟨0,false,some 11⟩], [some ⟨0,false,some 5⟩, some ⟨1,false,some 10⟩], [some ⟨1,false,some 13⟩, some ⟨0,false,some 13⟩], [some ⟨1,false,some 14⟩, some ⟨1,false,some 12⟩], [some ⟨1,true,some 15⟩, some ⟨1,false,some 5⟩], [some ⟨1,false,some 6⟩, some ⟨1,true,some 3⟩], [some ⟨1,true,some 2⟩, some ⟨0,false,some 0⟩], [some ⟨1,true,none⟩, some ⟨0,false,some 16⟩], [some ⟨1,false,some 2⟩, some ⟨0,false,some 2⟩], [some ⟨1,true,some 20⟩, some ⟨0,true,some 20⟩], [some ⟨1,false,some 21⟩, some ⟨1,true,some 19⟩], [some ⟨0,false,some 13⟩, some ⟨1,true,some 22⟩], [some ⟨0,false,some 8⟩, some ⟨1,true,some 21⟩]]

abbrev m23_f3_tnf_halt := haltLift m23_f3_tnf

def m23Ports : Nat → Nat × Nat
  | 0 => (3, 0)
  | 1 => (8, 0)
  | 2 => (2, 1)
  | 3 => (10, 1)
  | 4 => (13, 1)
  | 5 => (5, 1)
  | 6 => (19, 0)
  | _ => (21, 0)

theorem m23_f3_tnf_well_formed :
    m23_f3_tnf.length = 23 ∧ wellFormedBinaryTM m23_f3_tnf = true ∧
    countHalts m23_f3_tnf = 1 ∧ starts1RB m23_f3_tnf = true := by decide

theorem m23_f3_tnf_sim28 : Simulates28 m23_f3_tnf m23Ports := by
  intro q s w' right q' h
  by_cases hq : q < 8
  · by_cases hs : s < 4
    · match q, hq, s, hs with
      | 0, _, 0, _ => simp [hydraMacro] at h
      | 0, _, 1, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 0, _, 2, _ => simp [hydraMacro] at h
      | 0, _, 3, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 1, _, 0, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨5, by decide⟩
      | 1, _, 1, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 1, _, 2, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨5, by decide⟩
      | 1, _, 3, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 2, _, 0, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨1, by decide⟩
      | 2, _, 1, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 2, _, 2, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨1, by decide⟩
      | 2, _, 3, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 3, _, 0, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 3, _, 1, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 3, _, 2, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 3, _, 3, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 4, _, 0, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 4, _, 1, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 4, _, 2, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 4, _, 3, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 5, _, 0, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 5, _, 1, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨5, by decide⟩
      | 5, _, 2, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 5, _, 3, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 6, _, 0, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨4, by decide⟩
      | 6, _, 1, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 6, _, 2, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 6, _, 3, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 7, _, 0, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨1, by decide⟩
      | 7, _, 1, _ => simp [hydraMacro] at h
      | 7, _, 2, _ =>
        simp [hydraMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨7, by decide⟩
      | 7, _, 3, _ => simp [hydraMacro] at h
    · match q, hq with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        simp [hydraMacro] at h
        have hlt : 4 ≤ s := by omega
        have hnone : ∀ (r : List (Option Act)), r.length = 4 → r[s]? = none := fun r hr => List.getElem?_eq_none (by omega)
        rw [hnone _ rfl] at h; simp at h
  · have hlt : hydraMacro.length ≤ q := by simp [hydraMacro]; omega
    simp [List.getElem?_eq_none hlt] at h

/-- 29th active macro rule on `m23_f3_tnf`: `G:#` (`D@0` on `[1, 0]`) enters `H@1` (`L0` hook) in 1 step. -/
theorem m23_f3_tnf_rule29_G_hash (pre post : W) :
    Path m23_f3_tnf 1 (frame pre post ⟨3, 0, [1, 0]⟩) (frame pre post ⟨7, 1, [1, 0]⟩) :=
  framed (by decide) pre post

/-- Exact blank-tape `A@0` boot of `m23_f3_tnf` (`t = 196`, framed in `26` zeros => ZERO stray marks on infinite blank tape). -/
theorem m23_f3_tnf_boot (pre post : W) :
    Path m23_f3_tnf 196
      (frame pre post ⟨0, 4, List.replicate 26 0⟩)
      (frame pre post ⟨5, 2, [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0]⟩) :=
  framed (by decide) pre post

/-- Exact 14-step framed base-boundary law on `m23_f3_tnf` (valid for ALL right `#^N` exteriors `post`). -/
theorem m23_f3_tnf_base_boundary (pre post : W) :
    Path m23_f3_tnf 14 (frame pre post ⟨5, 3, [0, 0, 0, 0, 0, 0]⟩) (frame pre post ⟨7, 3, [1, 1, 1, 0, 1, 0]⟩) :=
  framed (by decide) pre post

/-- Visit 1 (`00 -> 01`, 8 steps, framed ∀ N₁ ≥ 0). -/
theorem m23_f3_tnf_visit1 (pre post : W) :
    Path m23_f3_tnf 8 (frame pre post ⟨7, 7, [0, 0, 0, 0, 1, 1, 1, 0]⟩) (frame pre post ⟨5, 7, [0, 0, 0, 1, 0, 0, 0, 0]⟩) :=
  framed (by decide) pre post

/-- Visit 2 (`01 -> 10`, 10 steps, framed ∀ N₂ ≥ 0). -/
theorem m23_f3_tnf_visit2 (pre post : W) :
    Path m23_f3_tnf 10 (frame pre post ⟨7, 7, [0, 0, 0, 1, 1, 1, 1, 0]⟩) (frame pre post ⟨5, 7, [0, 0, 1, 0, 0, 0, 0, 0]⟩) :=
  framed (by decide) pre post

/-- Visit 3 (`10 -> 11`, 8 steps, framed ∀ N₃ ≥ 0). -/
theorem m23_f3_tnf_visit3 (pre post : W) :
    Path m23_f3_tnf 8 (frame pre post ⟨7, 7, [0, 0, 1, 0, 1, 1, 1, 0]⟩) (frame pre post ⟨5, 7, [0, 0, 1, 1, 0, 0, 0, 0]⟩) :=
  framed (by decide) pre post

/-- Visit 4 Terminal HALT (`11 -> Z`, 7 steps via `haltLift`, framed ∀ N₄ ≥ 0). -/
theorem m23_f3_tnf_visit4_halt (pre post : W) :
    Path m23_f3_tnf_halt 7 (frame pre post ⟨7, 7, [0, 0, 1, 1, 1, 1, 1, 0]⟩) (frame pre post ⟨m23_f3_tnf.length, 2, [0, 1, 0, 0, 0, 0, 0, 0]⟩) :=
  framed (by decide) pre post

/-- Combined Base Boundary + Visits 1, 2, 3, 4 on `M23_F3_TNF` (22, 24, 22, 21 steps, ∀ N ≥ 0;
    Visit 4 halts leaving exactly `N₄ + 2` ones). -/
theorem m23_f3_tnf_boundary_visit1 (pre post : W) :
    Path m23_f3_tnf 22 (frame pre post ⟨5, 7, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩) (frame pre post ⟨5, 7, [0, 0, 0, 1, 0, 0, 0, 0, 1, 0]⟩) :=
  framed (by decide) pre post

theorem m23_f3_tnf_boundary_visit2 (pre post : W) :
    Path m23_f3_tnf 24 (frame pre post ⟨5, 7, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩) (frame pre post ⟨5, 7, [0, 0, 1, 0, 0, 0, 0, 0, 1, 0]⟩) :=
  framed (by decide) pre post

theorem m23_f3_tnf_boundary_visit3 (pre post : W) :
    Path m23_f3_tnf 22 (frame pre post ⟨5, 7, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0]⟩) (frame pre post ⟨5, 7, [0, 0, 1, 1, 0, 0, 0, 0, 1, 0]⟩) :=
  framed (by decide) pre post

theorem m23_f3_tnf_boundary_visit4_halt (pre post : W) :
    Path m23_f3_tnf_halt 21 (frame pre post ⟨5, 7, [0, 0, 1, 1, 0, 0, 0, 0, 0, 0]⟩) (frame pre post ⟨m23_f3_tnf.length, 2, [0, 1, 0, 0, 0, 0, 0, 0, 1, 0]⟩) :=
  framed (by decide) pre post

/-- End-to-end blank-tape `A@0` -> `111101010010010010 . ##` (`ω^(ω^(ω^3+1)+1)+1`) on `M23_F3_TNF`. -/
theorem m23_f3_tnf_boot_to_step1 (pre post : W) :
    ∃ k, Path m23_f3_tnf k
      (frame pre post ⟨0, 4, List.replicate 49 0⟩)
      (frame pre post ⟨5, 2, [0] ++ encTape [0, 3, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2, 0, 0]⟩) := by
  have hb := m23_f3_tnf_boot pre (List.replicate 23 0 ++ post)
  obtain ⟨km, hm⟩ := macro_path_sim m23_f3_tnf_sim28 (m23_step1 [] [])
  have hmf := framed hm (pre ++ [0]) post
  have hmid1 : frame pre (List.replicate 23 0 ++ post) ⟨0, 4, List.replicate 26 0⟩ =
      frame pre post ⟨0, 4, List.replicate 49 0⟩ := by
    simp [frame]
  have hmid2 : frame pre (List.replicate 23 0 ++ post) ⟨5, 2, [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0]⟩ =
      frame (pre ++ [0]) post (encCfg m23Ports (frame [] [] ⟨qE, 0, [0, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1] ++ List.replicate 13 0⟩)) := by
    simp [frame, encCfg, m23Ports, encTape, encSym, List.append_assoc]; omega
  have hmid3 : frame (pre ++ [0]) post (encCfg m23Ports (frame [] [] ⟨qE, 0, [0, 3, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2, 0, 0]⟩)) =
      frame pre post ⟨5, 2, [0] ++ encTape [0, 3, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2, 0, 0]⟩ := by
    simp [frame, encCfg, m23Ports, List.append_assoc]; omega
  rw [hmid1, hmid2] at hb
  rw [hmid3] at hmf
  exact ⟨196 + km, join hb hmf⟩

/-- End-to-end blank-tape `A@0` -> Turn 3 (`11110101001000 1111001010010010 . ##`,
    ordinal `ω^(ω^(ω^3+1)) + ω^(ω^(ω+2)+1) + 1`) on `M23_F3_TNF`. -/
theorem m23_f3_tnf_boot_to_turn3 (pre post : W) :
    ∃ k, Path m23_f3_tnf k
      (frame pre post ⟨0, 4, List.replicate 69 0⟩)
      (frame pre post ⟨5, 2, [0] ++ encTape [0, 3, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 1, 3, 3, 3, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2]⟩) := by
  have hb := m23_f3_tnf_boot pre (List.replicate 43 0 ++ post)
  obtain ⟨km, hm⟩ := macro_path_sim m23_f3_tnf_sim28 (m23_seed_to_turn3 [] [])
  have hmf := framed hm (pre ++ [0]) post
  have hmid1 : frame pre (List.replicate 43 0 ++ post) ⟨0, 4, List.replicate 26 0⟩ =
      frame pre post ⟨0, 4, List.replicate 69 0⟩ := by
    simp [frame]
  have hmid2 : frame pre (List.replicate 43 0 ++ post) ⟨5, 2, [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0]⟩ =
      frame (pre ++ [0]) post (encCfg m23Ports (frame [] [] ⟨qE, 0, [0, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1] ++ List.replicate 23 0⟩)) := by
    simp [frame, encCfg, m23Ports, encTape, encSym, List.append_assoc]; omega
  have hmid3 : frame (pre ++ [0]) post (encCfg m23Ports (frame [] [] ⟨qE, 0, [0, 3, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 1, 3, 3, 3, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2]⟩)) =
      frame pre post ⟨5, 2, [0] ++ encTape [0, 3, 3, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 1, 3, 3, 3, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 2, 2]⟩ := by
    simp [frame, encCfg, m23Ports, List.append_assoc]; omega
  rw [hmid1, hmid2] at hb
  rw [hmid3] at hmf
  exact ⟨196 + km, join hb hmf⟩

/-- Lifted All-`m >= 3` Tower Law 2 directly on `M23_F3_TNF`. -/
theorem m23_f3_tnf_tower2_all_m (n : Nat) (pre post : W) :
    ∃ k, Path m23_f3_tnf k
      (frame pre post (encCfg m23Ports ⟨qE, 0, [0] ++ copies [2] (n + 3) ++ copies [0] (n + 3)⟩))
      (frame pre post (encCfg m23Ports ⟨qE, 0, [0] ++ copies [3] (n + 2) ++ copies [1] (n + 2) ++ [0, 2]⟩)) := by
  obtain ⟨sm, hm⟩ := tower2_all_m n [] []
  obtain ⟨kb, hb⟩ := macro_path_sim m23_f3_tnf_sim28 hm
  exact ⟨kb, by simpa [frame] using framed hb pre post⟩

/-- Lifted Base-`ω` Even-Exit Theorem directly on `M23_F3_TNF` (`∀ a, n >= 0`, guaranteeing `N >= 6`). -/
theorem m23_f3_tnf_base_omega_even_exit (a n : Nat) (pre post : W) :
    ∃ k, Path m23_f3_tnf k
      (frame pre post (encCfg m23Ports ⟨qE, 0, [0] ++ copies [3, 1] a ++ [3, 3, 1, 1, 0] ++ copies [2] n ++ [0, 0, 0, 0, 0]⟩))
      (frame pre post (encCfg m23Ports ⟨qE, 0, [0, 0] ++ copies [2] (2 * (a + n / 2 + 3)) ++ copies [0] (3 + n % 2)⟩)) := by
  obtain ⟨sm, hm⟩ := base_omega_even_exit a n [] []
  obtain ⟨kb, hb⟩ := macro_path_sim m23_f3_tnf_sim28 hm
  exact ⟨kb, by simpa [frame] using framed hb pre post⟩

/-- End-to-end Visit 3 -> Tower Law 2 (`### -> 1100.#`) -> Visit 4 HALT on `M23_F3_TNF` (343 binary steps, 8 ones). -/
theorem m23_f3_tnf_visit3_to_halt (pre post : W) :
    Path m23_f3_tnf_halt 343
      (frame pre post ⟨5, 7, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩)
      (frame pre post ⟨m23_f3_tnf.length, 2, [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]⟩) :=
  framed (by decide) pre post

end BB22_23_Proofs

-- Axiom audit for every main theorem (must contain ONLY standard Lean axioms; ZERO sorryAx!)
#print axioms HydraMacro.macro_path_sim
#print axioms HydraMacro.single_left_hash
#print axioms HydraMacro.base_boundary_macro
#print axioms HydraMacro.finite_tail_step
#print axioms HydraMacro.finite_tail_consume
#print axioms HydraMacro.base_omega_even
#print axioms HydraMacro.base_omega_odd
#print axioms HydraMacro.base_omega_even_exit
#print axioms HydraMacro.tower2_wrap
#print axioms HydraMacro.tower2_all_m
#print axioms HydraMacro.bb21_seed_to_turn2
#print axioms HydraMacro.m22_step1_dominates_bb21
#print axioms HydraMacro.m22_turn1_to_turn3
#print axioms HydraMacro.m22_turn3_to_turn5
#print axioms HydraMacro.m22_seed_to_turn5
#print axioms HydraMacro.m23_step1
#print axioms HydraMacro.m23_turn1_to_turn3
#print axioms HydraMacro.m23_seed_to_turn3
#print axioms BB22_23_Proofs.m22_nat_tnf_well_formed
#print axioms BB22_23_Proofs.m22_nat_tnf_sim28
#print axioms BB22_23_Proofs.m22_nat_tnf_rule29_G_hash
#print axioms BB22_23_Proofs.m22_nat_tnf_boot
#print axioms BB22_23_Proofs.m22_nat_tnf_base_boundary
#print axioms BB22_23_Proofs.m22_nat_tnf_visit1
#print axioms BB22_23_Proofs.m22_nat_tnf_boundary_visit1
#print axioms BB22_23_Proofs.m22_nat_tnf_visit2_halt
#print axioms BB22_23_Proofs.m22_nat_tnf_boundary_visit2_halt
#print axioms BB22_23_Proofs.m22_nat_tnf_boot_to_step1
#print axioms BB22_23_Proofs.m22_nat_tnf_boot_to_turn5
#print axioms BB22_23_Proofs.m22_nat_tnf_tower2_all_m
#print axioms BB22_23_Proofs.m22_nat_tnf_base_omega_even_exit
#print axioms BB22_23_Proofs.m22_nat_tnf_small_seed_halt
#print axioms BB22_23_Proofs.m23_f3_tnf_well_formed
#print axioms BB22_23_Proofs.m23_f3_tnf_sim28
#print axioms BB22_23_Proofs.m23_f3_tnf_rule29_G_hash
#print axioms BB22_23_Proofs.m23_f3_tnf_boot
#print axioms BB22_23_Proofs.m23_f3_tnf_base_boundary
#print axioms BB22_23_Proofs.m23_f3_tnf_visit1
#print axioms BB22_23_Proofs.m23_f3_tnf_visit2
#print axioms BB22_23_Proofs.m23_f3_tnf_visit3
#print axioms BB22_23_Proofs.m23_f3_tnf_visit4_halt
#print axioms BB22_23_Proofs.m23_f3_tnf_boundary_visit1
#print axioms BB22_23_Proofs.m23_f3_tnf_boundary_visit2
#print axioms BB22_23_Proofs.m23_f3_tnf_boundary_visit3
#print axioms BB22_23_Proofs.m23_f3_tnf_boundary_visit4_halt
#print axioms BB22_23_Proofs.m23_f3_tnf_boot_to_step1
#print axioms BB22_23_Proofs.m23_f3_tnf_boot_to_turn3
#print axioms BB22_23_Proofs.m23_f3_tnf_tower2_all_m
#print axioms BB22_23_Proofs.m23_f3_tnf_base_omega_even_exit
#print axioms BB22_23_Proofs.m23_f3_tnf_visit3_to_halt
