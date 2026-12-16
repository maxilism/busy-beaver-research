(* maxilism | CC BY 4.0 *)
(** Compute a compatible center at the precision needed to divide out
    the first 23 digits in the normalized pulse. *)
From Coq Require Import ZArith Lia Ring.
From G12 Require Import GResidue.
From Branch Require Import Pulses.
From Residue Require Export Five.
Open Scope Z_scope.
Set Default Goal Selector "!".
Definition M := 4*5^46.
Definition X := 537918424218003705542657649399332.
Definition D := 5^23.
Definition E := 1689480680168404.
Definition U := 8034901227736956.
Definition Slope := 3083943448810156.
Definition PU := 5778062431036429.
Definition N0 := 23935717947943383.
Definition LU := 3583005753845587.
Definition DU := 9509885220375141.
Definition ExitU := 11248909062484117.

Lemma pow2cycle : C (5^46) (2^M) 1.
Proof. eapply transC;[apply mpC;lia|calcC]. Qed.
Lemma powerC (x:nat) r : 0<=r<M -> C M (Z.of_nat x) r ->
  C (5^46) (Z.of_nat (2^x)) (mp (5^46) 2 r).
Proof.
  intros R [q Q]. rewrite Nat2Z.inj_pow. change (Z.of_nat 2) with 2. rewrite Q.
  eapply transC;[|apply mpC;lia]. apply periodC;[lia|unfold M;lia| |apply pow2cycle].
  unfold M in *. lia.
Qed.
Definition next r := (40*mp (5^46) 2 r - 8) mod M.
Lemma nextC (x:nat) r : 0<=r<M -> C M (Z.of_nat x) r -> C M (Z.of_nat (pulse x)) (next r).
Proof.
  intros R H. destruct (powerC _ _ R H) as [q Q].
  pose proof (f_equal Z.of_nat (pulse_identity x)) as P.
  rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Q in P. unfold next.
  eapply transC;[|apply modC;unfold M;lia]. exists (10*q). unfold M. lia.
Qed.
Lemma iterC (x n:nat) r : 0<=r<M -> C M (Z.of_nat x) r ->
  0<=Nat.iter n next r<M /\ C M (Z.of_nat (Nat.iter n pulse x)) (Nat.iter n next r).
Proof.
  intros R H. induction n as [|n [B T]].
  - split;assumption.
  - rewrite !Nat.iter_succ. split; [apply Z.mod_pos_bound;unfold M;lia|apply nextC;assumption].
Qed.
Lemma center24 : C M (Z.of_nat (Nat.iter 24 pulse 0%nat)) X.
Proof.
  destruct (iterC 0 24 0 ltac:(unfold M;lia) (reflC _ _)) as [_ T].
  replace X with (Nat.iter 24 next 0) by (vm_compute;reflexivity). exact T.
Qed.
Lemma center m x : (24<=m)%nat -> C M (Z.of_nat (Nat.iter m pulse x)) X.
Proof.
  intros H. destruct (pulse_center 23 m x H) as [q Q].
  rewrite Q,Nat2Z.inj_add,!Nat2Z.inj_mul,Nat2Z.inj_pow.
  eapply transC;[|apply center24]. exists (Z.of_nat q). reflexivity.
Qed.
Lemma moved12 (y:nat) : C M (Z.of_nat y) X ->
  C M (Z.of_nat (Nat.iter 12 pulse (y+2)%nat)) 352618182397612575095269954086832.
Proof.
  intros H. pose proof (addC _ _ _ 2 2 H (reflC _ _)) as A.
  destruct (iterC (y+2) 12 (X+2) ltac:(unfold X,M;lia)
    ltac:(rewrite Nat2Z.inj_add; exact A)) as [_ T].
  replace 352618182397612575095269954086832 with (Nat.iter 12 next (X+2))
    by (vm_compute; reflexivity). exact T.
Qed.
Lemma fixed12 (y:nat) : C M (Z.of_nat y) X ->
  C M (Z.of_nat (Nat.iter 12 pulse y)) X.
Proof.
  intros H. destruct (iterC y 12 X ltac:(unfold X,M;lia) H) as [_ T].
  replace X with (Nat.iter 12 next X) by (vm_compute; reflexivity). exact T.
Qed.
Lemma short12 : C (5^46) (Z.of_nat (2^(Nat.iter 12 pulse 0%nat))) (mp (5^46) 2 (Nat.iter 12 next 0)).
Proof.
  destruct (iterC 0 12 0 ltac:(unfold M;lia) (reflC _ _)) as [B T].
  exact (powerC _ _ B T).
Qed.
