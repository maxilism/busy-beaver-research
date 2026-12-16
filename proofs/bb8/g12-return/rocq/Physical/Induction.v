(* maxilism | CC BY 4.0 *)
(** Both variable-length return obligations follow from the guarded
    execution proof. Only the finite launch to the designated seed
    remains to be supplied here. *)
From Physical Require Export BatchBridge BatchGuard RowsStart Growth.
From Branch Require Import Pulses Bound.
Set Default Goal Selector "!".
Open Scope nat_scope.
Theorem ordinary1RB : batch1RB_obligation.
Proof. exact (batch_from_guard1RB sound_track1RB). Qed.

Definition seed_cut1RB :=
  forall a b k h t, Origin.initial a b k h t ->
  exists H d x v y n l r, seed_segment a b k h t H d x v y n l r.
Theorem induction1RB : seed_cut1RB -> arithmetic_remaining.
Proof.
  intro Cut.
  exact (join_arithmetic (start_rows1RB sound_track1RB Cut) ordinary1RB ordinary_gains).
Qed.
