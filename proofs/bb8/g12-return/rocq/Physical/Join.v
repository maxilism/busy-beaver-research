(* maxilism | CC BY 4.0 *)
(** Integration of the three prime calculations with the chart.  The
    remaining obligations concern the origin of the slots in two
    particular tables and the two growth witnesses in an ordinary pass. *)
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
From Physical Require Export Side RowsSound Sources.
From Residue Require Import Active Connect Projections.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans dispatch launch
  Qz Mz scale1RB center_for aden anum dnum lnum f K.

Definition start1RB_obligation :=
  forall a b k h t u, phase0 a b k h t u -> ready u -> fits false u ->
  exists H d x v, 3<=H /\ ginput v /\ margin d<=hd 4 v /\
    chain 37 x /\ x<=4*(2*H+6) /\ Bound.raw H v<levB u /\
    seed1RB H v u /\ pair1RB u.
Definition batch1RB_obligation :=
  forall k b c, 7<=k -> k<levB b -> pair1RB b -> ready b ->
    fits false b -> passB b c -> ready c -> batch1RB k b c /\ pair1RB c.
Definition gains1RB_obligation :=
  forall b c, ready b -> fits false b -> passB b c -> ready c -> gains b c.

(** The entry bound on K persists because the return produces a new
    boundary strictly above the previous one. *)
Lemma join_growth k b c : 7<=k -> k<levB b -> gains b c -> k<levB c.
Proof.
  intros L B (j & m & v & w & J & M & V & W & X0 & Y).
  pose proof (gain (levB b) (levB c) (pB c) j m (Bound.raw j v) (Bound.raw m w)
    ltac:(lia) J M (raw_lower j v ltac:(lia) V) (raw_lower m w ltac:(lia) W) X0 Y) as [A _].
  pose proof (omega_steep (levB b) ltac:(lia)). lia.
Qed.

Definition join_inv k i b :=
  k<levB b /\ pair1RB b /\ side_state k i b /\ fixed_low k b.

Theorem join_tail H d v u : batch1RB_obligation -> gains1RB_obligation ->
  4<=H -> ginput v -> margin d<=hd 4 v -> Bound.raw H v<levB u ->
  seed1RB H v u -> pair1RB u -> arithmetic_tail H v u.
Proof.
  intros Batch Gains J V M B S0 Pair.
  destruct (entry_signed1RB H v u J V S0) as [E L].
  pose proof (seed_ceiling H d v ltac:(lia) V M) as U.
  assert (Z0:K H v<levB u) by (unfold Bound.raw in B;lia).
  assert (A:7<=K H v) by (destruct (phase_class _ _ J V) as [q [D _]];lia).
  split;[exact (drop1RB _ _ _ E)|].
  split;[exact (dropLow1RB _ _ L)|].
  exists (join_inv (K H v)). split.
  - exact (conj Z0 (conj Pair (conj (side_start H v u J V E) L))).
  - split.
    + intros i b I _ (_ & _ & D & Low).
      exact (side_other H v i b J V I D Low).
    + intros i b c I (Z1 & P & D & _) R F Run T _.
      destruct (Batch _ _ _ A Z1 P R F Run T) as [Q Next].
      destruct (return_signed1RB _ _ _ Q) as [Step Low].
      pose proof (Gains _ _ R F Run T) as Gain.
      split.
      * exact (conj (join_growth _ _ _ A Z1 Gain)
          (conj Next (conj (side_step H v i b c J V I D Step) Low))).
      * exact (conj Gain (conj (drop1RB _ _ _ Step) (dropLow1RB _ _ Low))).
Qed.

Theorem join_arithmetic : start1RB_obligation -> batch1RB_obligation ->
  gains1RB_obligation -> arithmetic_remaining.
Proof.
  intros Start Batch Gains a b k h t u Init R F.
  destruct (Start _ _ _ _ _ _ Init R F) as
    (H & d & x & v & J & V & M & C0 & L & B & Seed & Pair).
  pose proof (opening_size x H C0 L).
  pose proof (it_up _ omega_steep 37 38 ltac:(lia)).
  exists H,d,x,v. split;[exact J|]. split;[exact V|]. split;[exact M|].
  split;[exact C0|]. split;[exact L|]. split;[exact B|].
  exact (join_tail H d v u Batch Gains ltac:(lia) V M B Seed Pair).
Qed.

Theorem join_bound : start1RB_obligation -> batch1RB_obligation ->
  gains1RB_obligation ->
  exists T S, run_Z table1RB T S /\ diagonal (diagonal 38)<S<T.
Proof. intros A B G. exact (chart_bound (join_arithmetic A B G)). Qed.
