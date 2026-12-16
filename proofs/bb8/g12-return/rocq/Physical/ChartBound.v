(* maxilism | CC BY 4.0 *)
(** A sufficient arithmetic obligation. Both physical branches and the
    real part of the return invariant are now internal to the proof. *)
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
From Physical Require Export ResidueChart.
From Residue Require Import Active Connect Projections.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans dispatch.

Definition arithmetic_tail H v u :=
  let k := K H v in let n := turns H v in let f := projection k in
  initial_row k (Digits.raw H v - center_for k) (f u) /\ low_rows k u /\
  exists I : nat -> boundary -> Prop,
    I 0 u /\
    (forall i b, i<=n -> ready b -> I i b -> other_primes b) /\
    (forall i b c, i<n -> I i b -> ready b -> fits false b ->
       passB b c -> ready c -> pB b+94<=pB c ->
       I (S i) c /\ gains b c /\ fresh_row k (f b) (f c) /\ low_rows k c).

Definition arithmetic_remaining := forall a b k h t u,
  phase0 a b k h t u -> ready u -> fits false u ->
  exists H d x v, 3<=H /\ ginput v /\ margin d<=hd 4 v /\
    chain 37 x /\ x<=4*(2*H+6) /\ Bound.raw H v<levB u /\ arithmetic_tail H v u.

Theorem close_cycle H v u : ready u -> arithmetic_tail H v u -> active_cycle H v u.
Proof.
  intros R (A & L & I & Start & Other & Step).
  split;[exact A|]. split;[exact L|].
  exists (fun i w=>ready w /\ I i w). split;[exact (conj R Start)|]. split.
  - intros i b B [W J] Q.
    pose proof (usual_fit _ _ (Other i b ltac:(lia) W J) Q) as F.
    destruct (ordinary_ready _ W F) as (c & P & V & M).
    destruct (Step _ _ _ B J W F P V M) as (N & G & X & Y).
    exists c. exact (conj (conj V N) (conj (conj P G) (conj X Y))).
  - intros b [W J] Q. exact (exit_from_chart _ W
      (last_fit _ _ (Other _ b (Nat.le_refl _) W J) Q)).
Qed.
Theorem chart_certificate : arithmetic_remaining -> active_certificate.
Proof.
  intro ProofData. destruct initial_ready as (a & b & k & h & t & u & P & R & F).
  destruct (ProofData _ _ _ _ _ _ P R F) as
    (H & d & x & v & J & V & M & C0 & L & B & Tail).
  destruct P as [Init Prefix]. exists a,b,k,h,t. exists H,d,x,v,u.
  split;[exact Init|]. split.
  - exact (conj J (conj V (conj M (conj C0 (conj L (conj B Prefix)))))).
  - exact (close_cycle H v u R Tail).
Qed.
Theorem chart_bound : arithmetic_remaining ->
  exists T S, run_Z table1RB T S /\ diagonal (diagonal 38)<S<T.
Proof. intro A. exact (active_bound (chart_certificate A)). Qed.
