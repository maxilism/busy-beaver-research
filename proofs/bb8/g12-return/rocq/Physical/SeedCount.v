(* maxilism | CC BY 4.0 *)
(** Keep the full omega(5) already present in the first link.
    The 37 further links and the descent to K add 38 more iterations. *)
From Physical Require Export Bridge.
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque omega Nat.iter fin_fgh K f big.

Lemma seed_base : 160<=omega 5.
Proof.
  change (160<=fin_fgh 5 5).
  eapply Nat.le_trans;[|exact (f_index 2 5 5 ltac:(lia) ltac:(lia))].
  rewrite f2_pow. exact (Nat.le_refl 160).
Qed.

Lemma seed_chain_size i x : chain i x -> 64*Nat.iter (S i) omega 5+64<=x.
Proof.
  intro C. induction C as [x B|i x p y C I U L].
  - rewrite its,it0. pose proof (big_exp 7 5 ltac:(lia) ltac:(lia)). lia.
  - pose proof (it_up _ omega_steep (S i) 5 ltac:(lia)). rewrite its.
    pose proof (big_exp p (Nat.iter (S i) omega 5) ltac:(lia) ltac:(lia)). lia.
Qed.

Theorem turns39_5 H d x v :
  ginput v -> margin d<=hd 4 v -> chain 37 x -> x<=4*(2*H+6) ->
  Nat.iter 39 omega 5 < turns H v.
Proof.
  intros V M C U. pose proof (proj1 (count_exact H x v V C U)) as Count.
  pose proof (seed_chain_size _ _ C) as Size.
  pose proof (it_up _ omega_steep 38 5 ltac:(lia)).
  pose proof (K_big H d v ltac:(lia) V M).
  pose proof (big_exp (H-1) (Nat.iter 38 omega 5) ltac:(lia) ltac:(lia)).
  rewrite its. lia.
Qed.

Lemma seed_omega_lt x y : 2<=x -> x<y -> omega x<omega y.
Proof.
  intros X U. change (fin_fgh x x<fin_fgh y y).
  pose proof (strict_f x x y X ltac:(lia)).
  pose proof (f_index x y y ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma seed_iter_lt n x y : 2<=x -> x<y ->
  Nat.iter n omega x<Nat.iter n omega y.
Proof.
  intros X U. induction n as [|n I].
  - rewrite !it0. exact U.
  - rewrite !its. apply seed_omega_lt;[pose proof (it_up _ omega_steep n x X);lia|exact I].
Qed.
Theorem turns39_5_gt : diagonal 38 < Nat.iter 39 omega 5.
Proof.
  unfold diagonal. rewrite (itr omega 38 5).
  apply seed_iter_lt;[lia|pose proof seed_base;lia].
Qed.
