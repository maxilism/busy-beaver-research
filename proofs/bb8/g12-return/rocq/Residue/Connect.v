(* maxilism | CC BY 4.0 *)
(** Integrate the five-adic return with Physical.Bridge. The remaining
    obligations are local and require a supported signed affine row at
    entry and after each ordinary phase, not an N-step congruence. *)
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
From Physical Require Import Bridge.
From Residue Require Import Projections.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans.

(** levB is the common producing level of the two descriptors at
    a boundary. vlevel is the current level j; p does not enter s. *)
Definition projection k (u:boundary) : Z :=
  (-24*Z.of_nat (xB u) -10*Z.of_nat (hB u)
   -40*Z.of_nat (vlevel false (vB u)) +25*Z.of_nat (levB u)
   +62+15*(center_for k / 2))%Z.
Definition row_cycle H v u :=
  let k := K H v in let n := turns H v in let f := projection k in
  initial_row k (Digits.raw H v - center_for k) (f u) /\
  exists I : nat->boundary->Prop,
    I 0 u /\
    (forall i b, i<n -> I i b -> ordinary (f b) ->
       exists c, I (S i) c /\ ordinary_step b c /\ fresh_row k (f b) (f c)) /\
    (forall b, I n b -> shifted (f b) -> exit_step b).

Theorem projected_returns H v u : 4<=H -> ginput v -> row_cycle H v u -> returns (turns H v) u.
Proof.
  intros J V [E [I [A [B T]]]].
  destruct (phase_period H v J V) as [K0 [N _]].
  exists (fun i b => I i b /\ inv (turns H v) i (projection (K H v) b)).
  split.
  - split;[exact A|apply (start_inv _ _ _ J V);apply initial_entry;exact E].
  - split.
    + intros i b L [M D].
      destruct (B i b L M (before_exit _ _ _ L D)) as [w [G [R F]]].
      exists w. split;[split;[exact G|]|exact R].
      exact (next_inv _ _ _ _ _ K0 L D (fresh_step (K H v) _ _ ltac:(lia) F)).
    + intros b [M D]. exact (T _ M (at_exit _ _ _ J V D)).
Qed.

Definition row_certificate :=
  exists a b k h t H r x v u,
    Origin.initial a b k h t /\ opening a b k h t H r x v u /\ row_cycle H v u.
Theorem projected_scalar : row_certificate -> scalar_certificate.
Proof.
  intros (a & b & k & h & t & H & r & x & v & u & Init & O & R).
  exists a,b,k,h,t. exists H,r,x,v,u. split;[exact Init|]. split;[exact O|].
  destruct O as (_ & V & _ & C0 & L & _).
  apply (projected_returns H v u);[|exact V|exact R].
  pose proof (opening_size x H C0 L).
  pose proof (it_up _ omega_steep 37 38 ltac:(lia)). lia.
Qed.
Theorem projected_bound : row_certificate ->
  exists T S, run_Z table1RB T S /\ diagonal (diagonal 38)<S<T.
Proof. intro R. exact (scalar_bound (projected_scalar R)). Qed.
