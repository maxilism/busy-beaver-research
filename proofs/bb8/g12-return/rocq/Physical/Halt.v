(* maxilism | CC BY 4.0 *)
(** Blank A, eight states, two symbols. The transition entering Z counts
    as a step. The checker computes the protocol and all witness tests. *)
From Coq Require Import String.
From Physical Require Export Induction SeedStart GrowthBound.
From Branch Require Import Pulses Bound.
From Residue Require Import Active.
From GCert Require Import Frame.
Local Opaque omega Nat.iter.
Set Default Goal Selector "!".
Open Scope nat_scope.

Theorem arithmetic1RB : arithmetic_remaining.
Proof. exact (induction1RB seed_segment_start). Qed.

Theorem middle1RB : middle_segment.
Proof.
  destruct (chart_certificate arithmetic1RB) as
    (a & b & k & h & t & H & d & x & v & u & Init & O & R).
  apply scalar_middle. exists a,b,k,h,t. exists H,d,x,v,u. split;[exact Init|]. split;[exact O|].
  destruct O as (_ & V & _ & C & L & _).
  apply (active_returns H v u);[|exact V|exact R].
  pose proof (opening_size x H C L).
  pose proof (it_up _ omega_steep 37 38 ltac:(lia)). lia.
Qed.

Theorem return_bound :
  exists T S, run_Z table1RB T S /\ diagonal (diagonal 38)<S<T.
Proof. exact (chart_bound arithmetic1RB). Qed.

Theorem halt1RB :
  exists T S, run_Z "1RB1RG_1RC0LB_1LD1LB_1RE0LC_1RB0RF_0RG1RH_1RA1RF_1RE1RZ"%string T S /\
     48*diagonal (28*diagonal 38)<S<T.
Proof. exact (chart_bound28 arithmetic1RB). Qed.

Theorem score1RB T S :
  run_Z table1RB T S -> 48*diagonal (28*diagonal 38)<S<T.
Proof.
  intro Run. destruct halt1RB as (t & s & H & B).
  destruct (run_Z_unique _ _ _ _ _ Run H) as [-> ->]. exact B.
Qed.
Check halt1RB.
Print Assumptions arithmetic1RB.
Print Assumptions middle1RB.
Print Assumptions return_bound.
Print Assumptions halt1RB.
Print Assumptions score1RB.
