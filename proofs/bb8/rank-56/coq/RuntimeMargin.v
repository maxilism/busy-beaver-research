(* Copyright 2026 maxilism
   SPDX-License-Identifier: CC-BY-4.0 *)

(** Physical configuration budget compared with the actual hierarchy in M8.Defs. *)
From Coq Require Import Lia PeanoNat.
From M8 Require Defs.
Import Defs.
Local Open Scope nat_scope.

Lemma iter_ge g (Hg : forall x, x <= g x) : forall n x, x <= iter n g x.
Proof. induction n; intros; cbn [iter]; [lia | specialize (IHn x); specialize (Hg (iter n g x)); lia]. Qed.

Lemma iter_more g (Hg : forall x, x <= g x) : forall n m x, n <= m -> iter n g x <= iter m g x.
Proof.
  intros n m x H. induction H; [lia | cbn [iter]; specialize (Hg (iter m g x)); lia].
Qed.

Lemma iter_mono g (Hg : forall x y, x <= y -> g x <= g y) :
  forall n x y, x <= y -> iter n g x <= iter n g y.
Proof. induction n; intros; cbn [iter]; auto. Qed.

Lemma level_ge : forall k n, n <= f k n.
Proof. induction k; intro n; cbn [f]; [lia | apply iter_ge, IHk]. Qed.

Lemma level_mono k : forall x y, x <= y -> f k x <= f k y.
Proof.
  induction k; intros x y H; cbn [f]; [lia |].
  eapply Nat.le_trans; [apply iter_mono, H; exact IHk | apply iter_more; [apply level_ge | exact H]].
Qed.

Lemma levels i j : forall x, 1 <= x -> i <= j -> f i x <= f j x.
Proof.
  intros x Hx H. induction H; [lia |].
  eapply Nat.le_trans; [exact IHle |].
  change (iter 1 (f m) x <= iter x (f m) x). apply iter_more; [apply level_ge | exact Hx].
Qed.

Lemma W_mono x y : 1 <= x -> x <= y -> f_omega x <= f_omega y.
Proof.
  intros Hx H. unfold f_omega.
  eapply Nat.le_trans; [exact (levels x y x Hx H) | apply level_mono; exact H].
Qed.

Lemma one_level x : f 1 x = 2*x.
Proof.
  assert (E : forall n a, iter n (f 0) a = n+a) by (induction n; intros; cbn; auto).
  change (iter x (f 0) x = 2*x). rewrite E. lia.
Qed.

Lemma two_level x : f 2 x = 2^x*x.
Proof.
  assert (E : forall n a, iter n (f 1) a = 2^n*a).
  { induction n; intros; cbn [iter]; [cbn; lia |]. rewrite one_level, IHn, Nat.pow_succ_r'; nia. }
  apply E.
Qed.

Lemma even_level k x : f (S k) x mod 2 = 0.
Proof.
  revert x. induction k; intro x.
  - rewrite one_level. symmetry. apply Nat.mod_unique with (q := x); lia.
  - destruct x as [| x]; [reflexivity |].
    change (f (S k) (iter x (f (S k)) (S x)) mod 2 = 0). apply IHk.
Qed.

Lemma power_four : forall n, 4 <= n -> 4*n <= 2^n.
Proof. intros n H. induction H; [cbn; lia | rewrite Nat.pow_succ_r'; lia]. Qed.

Lemma W_ge n : n <= f_omega n.
Proof. apply level_ge. Qed.

Lemma W_even k : f_omega (S k) mod 2 = 0.
Proof. apply even_level. Qed.

Lemma next_diagonal x : 4 <= x -> 2^(4*f_omega x) <= f_omega (S x).
Proof.
  intro Hx. set (a := f x (S x)). set (b := f x a).
  assert (Ha : f_omega x <= a) by (unfold f_omega, a; apply level_mono; lia).
  assert (Ga : 4 <= a) by (pose proof (W_ge x); lia).
  assert (Hb : 2^a <= b).
  { unfold b. eapply Nat.le_trans; [| apply (levels 2 x); lia]. rewrite two_level.
    pose proof (Nat.pow_nonzero 2 a ltac:(lia)). nia. }
  assert (Gb : 4*f_omega x <= b) by (pose proof (power_four a Ga); lia).
  assert (Bpos : 1 <= b) by (unfold b; pose proof (level_ge x a); lia).
  eapply Nat.le_trans with (m := 2^b); [apply Nat.pow_le_mono_r; lia |].
  eapply Nat.le_trans with (m := f 2 b); [rewrite two_level; nia |].
  eapply Nat.le_trans; [apply (levels 2 x); lia |].
  change (iter 3 (f x) (S x) <= iter (S x) (f x) (S x)).
  apply iter_more; [apply level_ge | lia].
Qed.

Global Opaque f f_omega.
Lemma budget_lt N z : 4 <= z -> N < z -> 16*N*2^(2*N) < 2^(4*z).
Proof.
  intros Hz HN. pose proof (Nat.pow_gt_lin_r 2 N ltac:(lia)) as G.
  assert (P : 0 < 2^(2*N)) by (pose proof (Nat.pow_nonzero 2 (2*N) ltac:(lia)); lia).
  eapply Nat.lt_le_trans with (m := 2^(4+N+2*N)).
  - rewrite !Nat.pow_add_r. change (2^4) with 16. nia.
  - apply Nat.pow_le_mono_r; lia.
Qed.

(** Hypotheses in order: Headline.Bx_fw's upper half and m8_bracket's upper half,
    using Bx_knuth for the equivalent form of the bracket argument. *)
Theorem runtime_margin B N :
  12*B+27 <= f_omega 13 ->
  N < f_omega (f_omega (12*B+27)) ->
  16*N*2^(2*N) < f_omega (f_omega (f_omega 13)).
Proof.
  set (d := 12*B+27). intros Hd HN.
  assert (D4 : 4 <= d) by (unfold d; lia).
  assert (Odd : d mod 2 = 1) by (unfold d; symmetry; apply Nat.mod_unique with (q := 6*B+13); lia).
  assert (Even : f_omega 13 mod 2 = 0) by exact (W_even 12).
  assert (Gap : S d <= f_omega 13) by (destruct (Nat.eq_dec d (f_omega 13)); [congruence | lia]).
  pose proof (W_ge d). pose proof (W_ge (f_omega d)).
  assert (Wstep : f_omega d < f_omega (S d)).
  { pose proof (next_diagonal d D4). pose proof (Nat.pow_gt_lin_r 2 (4*f_omega d) ltac:(lia)); lia. }
  assert (Dinner : S (f_omega d) <= f_omega (f_omega 13)) by
    (pose proof (W_mono (S d) (f_omega 13) ltac:(lia) Gap); lia).
  eapply Nat.lt_le_trans; [apply budget_lt with (z:=f_omega (f_omega d)); lia |].
  eapply Nat.le_trans; [apply next_diagonal; lia | apply W_mono; lia].
Qed.
Print Assumptions runtime_margin.
