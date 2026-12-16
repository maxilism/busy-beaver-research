(* maxilism | CC BY 4.0 *)
(** Verify the finite calculations of the normalized raw and return units. *)
From Coq Require Import ZArith Lia Ring.
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses.
From Residue Require Export Center.
Open Scope Z_scope.
Set Default Goal Selector "!".

Lemma subr x y z : x=y+z -> z=x-y. Proof. lia. Qed.
Lemma derivC : C D (Z.of_nat (deriv 23)) 4096149033824143.
Proof.
  pose proof (f_equal Z.of_nat (deriv_pow 23)) as A.
  rewrite !Nat2Z.inj_pow,Nat2Z.inj_add,!Nat2Z.inj_mul,Nat2Z.inj_pow in A.
  change (16^D = 1+5*D*Z.of_nat (deriv 23)) in A.
  apply (cancelC (5*D));[unfold D;lia|].
  rewrite (subr _ _ _ A). clear A.
  eapply transC;[apply subC;[apply mpC;unfold D;lia|apply reflC]|calcC].
Qed.
Lemma slopeC : C D (Z.of_nat (slope 11)) Slope.
Proof.
  unfold slope. rewrite !Nat2Z.inj_mul.
  pose proof (reduceC 23 46 _ _ ltac:(lia) short12) as T.
  eapply transC;[apply mulC;[apply mulC;[apply reflC|exact T]|exact derivC]|calcC].
Qed.
Lemma defectC y u : C M (Z.of_nat y) X -> defect 11 y u -> C D (Z.of_nat u) U.
Proof.
  intros Y H. unfold defect in H. apply (f_equal Z.of_nat) in H.
  rewrite Nat2Z.inj_add,!Nat2Z.inj_mul,Nat2Z.inj_pow in H.
  apply (cancelC (4*D));[unfold D;lia|].
  change (Z.of_nat (Nat.iter 12 pulse (y+2)%nat)=Z.of_nat (Nat.iter 12 pulse y)+4*D*Z.of_nat u) in H.
  replace (4*D*Z.of_nat u) with (Z.of_nat (Nat.iter 12 pulse (y+2)%nat)-Z.of_nat (Nat.iter 12 pulse y)) by lia.
  change (4*D*D) with M.
  eapply transC;[apply subC;[exact (moved12 _ Y)|exact (fixed12 _ Y)]|calcC].
Qed.
Lemma unit_digits y u : C M (Z.of_nat y) X -> defect 11 y u ->
    C D (4*(Z.of_nat (slope 11)^E*Z.of_nat u)) PU.
Proof.
  intros Y H. eapply transC.
  - apply mulC;[apply reflC|apply mulC;[|apply (defectC _ _ Y H)]].
    eapply transC;[apply powC;[unfold E;lia|apply slopeC]|apply mpC;unfold D;lia].
  - calcC.
Qed.

Lemma Kdigits j v : (4<=j)%nat -> ginput v ->
  C M (Z.of_nat (K j v)+2) X /\ C M (Z.of_nat (Y j v-2)) X.
Proof.
  intros J V. destruct (stabilized_inputs _ _ J V) as [[x [n [_ [N T]]]] [y [m [_ [P F]]]]].
  change 2 with (Z.of_nat 2) at 1. rewrite <-Nat2Z.inj_add,T,F.
  split;apply center;lia.
Qed.
Lemma tail_index k : C M (Z.of_nat k+2) X ->
    exists h:nat, (k/2=11+(Z.to_nat E+5^(2*11)*h))%nat.
Proof.
  intros [q Q]. unfold M,X in Q.
  assert (R: 0<=q) by lia.
  exists (Z.to_nat ((X-24-2*E)/(2*5^22)+2*5^24*q)).
  pose proof (half k) as T.
  apply Nat2Z.inj. rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,Nat2Z.inj_pow.
  change (Z.of_nat (2*11)) with 22.
  let t:=eval vm_compute in ((X-24-2*E)/(2*5^22)) in change ((X-24-2*E)/(2*5^22)) with t.
  change (Z.of_nat 5) with 5. unfold E. rewrite !Z2Nat.id by lia. lia.
Qed.

Definition raw j v := Z.of_nat (GTwo.second (f j v)+2*j+4).
Definition center_for k := Z.of_nat (Nat.iter (S (k/2+220)) pulse 0%nat)+8.
Lemma raw_ring c p x y q r d : 4*(x*y)=PU+D*q ->
 c+p*(4*(x*y+D*r))+4*(p*D*5^416)*d-c = p*PU+p*D*(q+4*r+4*5^416*d).
Proof. intros H. rewrite Z.mul_add_distr_l with (n:=4) (m:=x*y),H. ring. Qed.
Theorem raw_digits j v : (4<=j)%nat -> ginput v ->
  let k:=Z.of_nat (K j v) in
  C (5^(k+1+23)) (raw j v - center_for (K j v)) (5^(k+1)*PU).
Proof.
  intros J V k.
  destruct (Kdigits _ _ J V) as [A B].
  destruct (tail_index _ A) as [h H].
  assert (Y4: exists t,(Y j v-2=4*t)%nat).
  { destruct (stabilized_inputs _ _ J V) as [_ [x [m [_ [N T]]]]].
    rewrite T. destruct m;[lia|]. rewrite Nat.iter_succ. apply pulse_four. }
  destruct (pulse_defect 11 _ Y4) as [b P].
  destruct (unit_digits _ _ B P) as [q Q].
  destruct (finite_formula _ _ 11 _ _ _ J V H P) as [r [d F]].
  apply (f_equal Z.of_nat) in F.
  rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Nat2Z.inj_pow,!Nat2Z.inj_add,!Nat2Z.inj_mul,!Nat2Z.inj_pow,Nat2Z.inj_add,Z2Nat.id in F by (unfold E;lia).
  unfold raw,center_for. rewrite !Nat2Z.inj_add,Nat2Z.inj_mul. fold k in F.

  change (Z.of_nat 4) with 4 in F. change (Z.of_nat 1) with 1 in F.
  change (Z.of_nat 5) with 5 in F. change (Z.of_nat 440) with 440 in F.
  change (Z.of_nat 8) with 8 in F.

  assert (L:0<=k) by (unfold k;lia).
  replace (5^(k+440)) with (5^(k+1)*D*5^416) in F by
    (unfold D;rewrite <-!Z.pow_add_r by lia; f_equal; lia).
  exists (q+4*Z.of_nat r+4*5^416*Z.of_nat d).
  change (Z.of_nat 4) with 4.
  rewrite F,(Z.pow_add_r 5 (k+1) 23) by lia. fold D.
  rewrite (Nat2Z.inj_add (5*b) 1) in Q.
  exact (raw_ring (center_for (K j v)) (5^(k+1)) _ _ q (Z.of_nat r) (Z.of_nat d) Q).
Qed.

Definition passes j v := ((K j v-42)/36)%nat.
Lemma phase_period j v : (4<=j)%nat -> ginput v ->
  let n:=Z.of_nat (passes j v) in
  Z.of_nat (K j v)=36*n+42 /\ 3<=n /\ exists q, 0<=q /\ n=N0+4*D*q.
Proof.
  intros J V n.
  destruct (phase_class _ _ J V) as [b [A B]].
  assert (T: n=4*Z.of_nat b+3).
  { unfold n,passes. rewrite B,Nat.mul_comm,Nat.div_mul by lia. lia. }
  assert (P:Z.of_nat (K j v)=36*n+42) by lia.
  split;[exact P|]. split;[lia|].
  destruct (Kdigits _ _ J V) as [[a F] _].
  unfold X,M in F. assert (R:0<=a) by lia.
  assert (H: C D (144*Z.of_nat b) (144*5983929486985845)).
  { exists ((X-44-36*N0)/D+4*D*a).
    let t:=eval vm_compute in ((X-44-36*N0)/D) in change ((X-44-36*N0)/D) with t.
    unfold D. lia. }
  destruct (coprimeC D 144 _ _ ltac:(vm_compute;reflexivity) H) as [q Q].
  exists q. unfold D in *. unfold N0. split;lia.
Qed.
Lemma return_digits n : (exists q, 0<=q /\ n=N0+4*D*q) ->
    C D (LU^n*(DU*PU)) ExitU.
Proof.
  intros [q [R T]]. rewrite T.
  assert (P: C D (LU^(4*D)) 1) by (eapply transC;[apply mpC;unfold D;lia|calcC]).
  eapply transC;[apply mulC;[|apply reflC]|].
  - eapply transC;[apply periodC;[unfold N0;lia|unfold D;lia|exact R|exact P]|apply mpC;unfold D;lia].
  - calcC.
Qed.
