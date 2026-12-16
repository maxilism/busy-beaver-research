(* maxilism | CC BY 4.0 *)
(** An eight-state, two-symbol machine on the all-zero tape.
    Both the write and the move into state Z count. *)
From Coq Require Import String Ascii.
From G12 Require Export TapeCheck8 CounterCheck8 Graham8.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target graham.

Theorem bb8_bound :
  exists steps marks,
    run_Z "1RB1RG_1RC0LB_1LD1LB_1RE0RH_0LC0RF_0RG1RD_1RA1RF_1RZ1LE"%string
          steps marks /\
    graham 172 < Nat.iter 172 omega 172 /\
    Nat.iter 172 omega 172 <= 64 * Nat.iter 172 omega GSeed.seed /\
    64 * Nat.iter 172 omega GSeed.seed < marks /\
    marks < steps.
Proof.
  destruct (large_if allPlans8 allVia8 tape_check counter_check)
    as [T [N [M [_ [H [_ [_ [L K]]]]]]]].
  rewrite target_iter in L.
  pose proof (graham_below 172 172 ltac:(lia)) as G.
  pose proof (it_base omega omega_steep omega_mono 172 172 GSeed.seed
                      ltac:(lia) seed172) as B.
  exists (T + 2*N + 1), M. split; [exact H|].
  repeat split; lia.
Qed.

Print GSeed.tower.
Print GSeed.seed.
Print fin_fgh.
Print omega.
Print three_up.
Print graham.
Check bb8_bound.
Print Assumptions bb8_bound.
