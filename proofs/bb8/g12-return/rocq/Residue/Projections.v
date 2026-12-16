(* maxilism | CC BY 4.0 *)
(** From affine equations with supported raw labels to the cleared
    congruences. All rows are integer-scaled, after projecting by s. *)
From Coq Require Import ZArith Lia Ring List.
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses.
From Residue Require Export FirstExit.
Open Scope Z_scope.
Set Default Goal Selector "!".

Lemma centers_agree k l : (k<=l)%nat ->
  C (5^(Z.of_nat k+24)) (center_for l) (center_for k).
Proof.
  intros H. unfold center_for. apply addC;[|apply reflC].
  pose proof (half k) as L. pose proof (half l) as U.
  destruct (pulse_center (k/2+220) (S (l/2+220)) 0 ltac:(lia)) as [q Q].
  eapply (reduceC _ (Z.of_nat (2*(k/2+220)))); [lia|].
  rewrite Q,Nat2Z.inj_add,!Nat2Z.inj_mul,Nat2Z.inj_pow.
  exists (4*Z.of_nat q). change (Z.of_nat 4) with 4. change (Z.of_nat 5) with 5. rewrite Nat2Z.inj_mul. ring.
Qed.
Lemma supported k j v : (4<=j)%nat -> ginput v -> (k+23<=K j v)%nat ->
    C (5^(Z.of_nat k+24)) (raw j v - center_for k) 0.
Proof.
  intros J V B. pose proof (raw_digits _ _ J V) as T.
  pose proof (centers_agree k (K j v) ltac:(lia)) as A.
  replace (raw j v-center_for k) with
    ((raw j v-center_for (K j v)) + (center_for (K j v)-center_for k)) by ring.
  rewrite <- (Z.add_0_r 0). apply addC.
  - eapply transC;[apply (reduceC _ (Z.of_nat (K j v)+1+23));[lia|exact T]|].
    apply (reduceC _ (Z.of_nat (K j v)+1));[lia|exists PU;ring].
  - destruct A as [q Q]. exists q. rewrite Q. ring.
Qed.
Definition deep_row k (r:rows) :=
  Forall (fun bx => exists j v, (4<=j)%nat /\ ginput v /\ (k+23<=K j v)%nat /\
                     snd bx = raw j v - center_for k) r.
Lemma deep_total k r : deep_row k r -> C (5^(Z.of_nat k+24)) (total r) 0.
Proof.
  intros H. induction H as [|[a x] l B _ I].
  - apply reflC.
  - destruct B as (j & v & J & V & L & F). cbn [snd] in F. cbn [total].
    subst x. rewrite <- (Z.add_0_l 0). apply addC;[|exact I].
    destruct (supported _ _ _ J V L) as [q Q]. exists (a*q). rewrite Q. ring.
Qed.

(** The row r can be any length and all signs are permitted. After
    multiplication by 5^26 (entry) or 5^36 (return), all remaining
    denominators must be prime to 5, so d need not contain a factor 5. *)
Definition projected k x y := exists d r, Z.gcd 5 d=1 /\ deep_row k r /\ d*(x-y)=total r.
Definition initial_row k delta c := projected k (5^26*(2^56*c)) (dnum*delta).
Definition fresh_row k c c' := projected k (5^36*(2^76*c')) (lnum*c).
Lemma project k x y : projected k x y -> C (5^(Z.of_nat k+24)) x y.
Proof.
  intros (d & r & D & H & E). apply (unitC _ d);[lia|exact D|].
  destruct (deep_total _ _ H) as [q Q]. exists q. rewrite <-E in Q. lia.
Qed.
Lemma initial_entry k delta c : initial_row k delta c -> entry (Z.of_nat k) delta c.
Proof. apply project. Qed.
Lemma fresh_step k c c' : (2<=k)%nat -> fresh_row k c c' -> step (Z.of_nat k) c c'.
Proof. intros H R. apply (reduceC _ (Z.of_nat k+24));[lia|apply project,R]. Qed.

(** The first distinguishing guard, conditional on its measured derivative
    and the orthogonal 2-adic check.  The hypotheses use the derivative
    of h itself, not h/20. *)
Definition guard99 c h := C 4 h 0 /\ C (5^18)
  (3276800000000000000000*(h-16)) (126224591303149443*c).
Lemma jump99 c h : shifted c -> guard99 c h -> h mod 20=12 /\ (h-24) mod 20=8.
Proof.
  intros Q [[r R] S].
  assert (T:C (5^18) (3276800000000000000000*(h-16)) (3276800000000000000000*(-4))).
  { eapply transC; [exact S|]. eapply transC.
    - apply mulC; [apply reflC|exact (reduceC 18 40 _ _ ltac:(lia) Q)].
    - calcC. }
  change (C (5^17*5) (5^17*2^32*(h-16)) (5^17*2^32*(-4))) in T.
  rewrite <-!Z.mul_assoc in T.
  pose proof (cancelC (5^17) 5 _ _ ltac:(lia) T) as H.
  destruct (coprimeC 5 (2^32) _ _ ltac:(vm_compute;reflexivity) H) as [t A].
  replace h with (12+(r-3-t)*20) at 1 by lia.
  replace (h-24) with (8+(r-4-t)*20) by lia.
  rewrite !Z_mod_plus_full. split;reflexivity.
Qed.
