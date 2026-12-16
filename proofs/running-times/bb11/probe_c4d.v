(** Independent probe for BB11_C4D.v:
    1. Checks all 22 transition table entries of BB11_C4.tm, BB11_C4D.tm_AD, and BB11_C4D.tm_TNF
       by conversion (eq_refl), plus blank start configurations c0 and c0_D.
    2. Prints types and runs Print Assumptions on every main theorem. *)

From BB8 Require BB11_C4 BB11_C4_bound BB11_C4D.
From BB8 Require Import Individual112.
From Coq Require Import PeanoNat.
Local Open Scope sym_scope.

Check (eq_refl : q0 = A).
Check (eq_refl : s0 = S0).
Check (eq_refl : BB11_C4D.c0_D = (D, (const S0, S0, const S0))).

(* Check BB11_C4.tm: 1RB1RH_1RC0LD_1LD1RJ_1LE1LB_1LF1LE_1RG0LE_1RA1RG_0LI1LF_0RC1LI_1RK0RG_---0LB *)
Check (eq_refl : BB11_C4.tm (A, 0) = Some (1, TM.R, B)).  Check (eq_refl : BB11_C4.tm (A, 1) = Some (1, TM.R, H)).
Check (eq_refl : BB11_C4.tm (B, 0) = Some (1, TM.R, C)).  Check (eq_refl : BB11_C4.tm (B, 1) = Some (0, TM.L, D)).
Check (eq_refl : BB11_C4.tm (C, 0) = Some (1, TM.L, D)).  Check (eq_refl : BB11_C4.tm (C, 1) = Some (1, TM.R, J)).
Check (eq_refl : BB11_C4.tm (D, 0) = Some (1, TM.L, E)).  Check (eq_refl : BB11_C4.tm (D, 1) = Some (1, TM.L, B)).
Check (eq_refl : BB11_C4.tm (E, 0) = Some (1, TM.L, F)).  Check (eq_refl : BB11_C4.tm (E, 1) = Some (1, TM.L, E)).
Check (eq_refl : BB11_C4.tm (F, 0) = Some (1, TM.R, G)).  Check (eq_refl : BB11_C4.tm (F, 1) = Some (0, TM.L, E)).
Check (eq_refl : BB11_C4.tm (G, 0) = Some (1, TM.R, A)).  Check (eq_refl : BB11_C4.tm (G, 1) = Some (1, TM.R, G)).
Check (eq_refl : BB11_C4.tm (H, 0) = Some (0, TM.L, I)).  Check (eq_refl : BB11_C4.tm (H, 1) = Some (1, TM.L, F)).
Check (eq_refl : BB11_C4.tm (I, 0) = Some (0, TM.R, C)).  Check (eq_refl : BB11_C4.tm (I, 1) = Some (1, TM.L, I)).
Check (eq_refl : BB11_C4.tm (J, 0) = Some (1, TM.R, K)).  Check (eq_refl : BB11_C4.tm (J, 1) = Some (0, TM.R, G)).
Check (eq_refl : BB11_C4.tm (K, 0) = None).              Check (eq_refl : BB11_C4.tm (K, 1) = Some (0, TM.L, B)).

(* Check BB11_C4D.tm_AD: 1LE1LB_1RC0LA_1LA1RJ_1RB1RH_1LF1LE_1RG0LE_1RD1RG_0LI1LF_0RC1LI_1RK0RG_---0LB *)
Check (eq_refl : BB11_C4D.tm_AD (A, 0) = Some (1, TM.L, E)).  Check (eq_refl : BB11_C4D.tm_AD (A, 1) = Some (1, TM.L, B)).
Check (eq_refl : BB11_C4D.tm_AD (B, 0) = Some (1, TM.R, C)).  Check (eq_refl : BB11_C4D.tm_AD (B, 1) = Some (0, TM.L, A)).
Check (eq_refl : BB11_C4D.tm_AD (C, 0) = Some (1, TM.L, A)).  Check (eq_refl : BB11_C4D.tm_AD (C, 1) = Some (1, TM.R, J)).
Check (eq_refl : BB11_C4D.tm_AD (D, 0) = Some (1, TM.R, B)).  Check (eq_refl : BB11_C4D.tm_AD (D, 1) = Some (1, TM.R, H)).
Check (eq_refl : BB11_C4D.tm_AD (E, 0) = Some (1, TM.L, F)).  Check (eq_refl : BB11_C4D.tm_AD (E, 1) = Some (1, TM.L, E)).
Check (eq_refl : BB11_C4D.tm_AD (F, 0) = Some (1, TM.R, G)).  Check (eq_refl : BB11_C4D.tm_AD (F, 1) = Some (0, TM.L, E)).
Check (eq_refl : BB11_C4D.tm_AD (G, 0) = Some (1, TM.R, D)).  Check (eq_refl : BB11_C4D.tm_AD (G, 1) = Some (1, TM.R, G)).
Check (eq_refl : BB11_C4D.tm_AD (H, 0) = Some (0, TM.L, I)).  Check (eq_refl : BB11_C4D.tm_AD (H, 1) = Some (1, TM.L, F)).
Check (eq_refl : BB11_C4D.tm_AD (I, 0) = Some (0, TM.R, C)).  Check (eq_refl : BB11_C4D.tm_AD (I, 1) = Some (1, TM.L, I)).
Check (eq_refl : BB11_C4D.tm_AD (J, 0) = Some (1, TM.R, K)).  Check (eq_refl : BB11_C4D.tm_AD (J, 1) = Some (0, TM.R, G)).
Check (eq_refl : BB11_C4D.tm_AD (K, 0) = None).              Check (eq_refl : BB11_C4D.tm_AD (K, 1) = Some (0, TM.L, B)).

(* Check BB11_C4D.tm_TNF: 1RB1RF_1RC1RB_1LD0RB_1LE1LD_1LF1LH_1LG0RA_1RA1LJ_0RI1RC_0LG1RI_1LK0LD_---0RF *)
Check (eq_refl : BB11_C4D.tm_TNF (A, 0) = Some (1, TM.R, B)).  Check (eq_refl : BB11_C4D.tm_TNF (A, 1) = Some (1, TM.R, F)).
Check (eq_refl : BB11_C4D.tm_TNF (B, 0) = Some (1, TM.R, C)).  Check (eq_refl : BB11_C4D.tm_TNF (B, 1) = Some (1, TM.R, B)).
Check (eq_refl : BB11_C4D.tm_TNF (C, 0) = Some (1, TM.L, D)).  Check (eq_refl : BB11_C4D.tm_TNF (C, 1) = Some (0, TM.R, B)).
Check (eq_refl : BB11_C4D.tm_TNF (D, 0) = Some (1, TM.L, E)).  Check (eq_refl : BB11_C4D.tm_TNF (D, 1) = Some (1, TM.L, D)).
Check (eq_refl : BB11_C4D.tm_TNF (E, 0) = Some (1, TM.L, F)).  Check (eq_refl : BB11_C4D.tm_TNF (E, 1) = Some (1, TM.L, H)).
Check (eq_refl : BB11_C4D.tm_TNF (F, 0) = Some (1, TM.L, G)).  Check (eq_refl : BB11_C4D.tm_TNF (F, 1) = Some (0, TM.R, A)).
Check (eq_refl : BB11_C4D.tm_TNF (G, 0) = Some (1, TM.R, A)).  Check (eq_refl : BB11_C4D.tm_TNF (G, 1) = Some (1, TM.L, J)).
Check (eq_refl : BB11_C4D.tm_TNF (H, 0) = Some (0, TM.R, I)).  Check (eq_refl : BB11_C4D.tm_TNF (H, 1) = Some (1, TM.R, C)).
Check (eq_refl : BB11_C4D.tm_TNF (I, 0) = Some (0, TM.L, G)).  Check (eq_refl : BB11_C4D.tm_TNF (I, 1) = Some (1, TM.R, I)).
Check (eq_refl : BB11_C4D.tm_TNF (J, 0) = Some (1, TM.L, K)).  Check (eq_refl : BB11_C4D.tm_TNF (J, 1) = Some (0, TM.L, D)).
Check (eq_refl : BB11_C4D.tm_TNF (K, 0) = None).               Check (eq_refl : BB11_C4D.tm_TNF (K, 1) = Some (0, TM.R, F)).

Check BB11_C4D.C4D_halts.
Check BB11_C4D.C4D_AD_halts.
Check BB11_C4D.C4D_TNF_halts.
Check BB11_C4D.C4D_score_exact.
Check BB11_C4D.C4D_AD_score_exact.
Check BB11_C4D.C4D_TNF_score_exact.
Check BB11_C4D.C4D_sigma_lower_bound.
Check BB11_C4D.C4D_beats_C4A_score.
Check BB11_C4D.C4D_TNF_beats_C4A_score.
Check BB11_C4D.C4D_beats_C4A_steps.
Check BB11_C4D.C4D_TNF_beats_C4A_steps.

Print Assumptions BB11_C4D.C4D_halts.
Print Assumptions BB11_C4D.C4D_AD_halts.
Print Assumptions BB11_C4D.C4D_TNF_halts.
Print Assumptions BB11_C4D.C4D_score_exact.
Print Assumptions BB11_C4D.C4D_AD_score_exact.
Print Assumptions BB11_C4D.C4D_TNF_score_exact.
Print Assumptions BB11_C4D.C4D_sigma_lower_bound.
Print Assumptions BB11_C4D.C4D_beats_C4A_score.
Print Assumptions BB11_C4D.C4D_TNF_beats_C4A_score.
Print Assumptions BB11_C4D.C4D_beats_C4A_steps.
Print Assumptions BB11_C4D.C4D_TNF_beats_C4A_steps.
