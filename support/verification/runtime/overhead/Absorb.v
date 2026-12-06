(* Original arithmetic bridge by maxilism. CC BY 4.0 for original work. *)
From Coq Require Import Lia PeanoNat ZArith.
From BB8 Require JZ_UB.
Module U := JZ_UB.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Lemma square_floor (v:nat) : 25 <= v -> 3*(v+100)^2 <= 2^v.
Proof.
  intros h; induction h.
  - apply Nat2Z.inj_le. rewrite !Nat2Z.inj_mul,!Nat2Z.inj_pow,Nat2Z.inj_add.
    change (46875 <= 33554432)%Z. lia.
  - rewrite (Nat.pow_succ_r' 2 m).
    eapply Nat.le_trans with (m:=2*(3*(m+100)^2)).
    + cbn [Nat.pow]. nia.
    + nia.
Qed.

Lemma iter_double n x : U.iter n (U.f 1) x = 2^n * x.
Proof. induction n.
  - rewrite U.iter_0; simpl; lia.
  - rewrite U.iter_S1,U.f1,IHn,Nat.pow_succ_r'; nia.
Qed.
Lemma exp_le_f2 v : 1<=v -> 2^v <= U.f 2 v.
Proof. intros H. rewrite (U.f_S 1), iter_double. nia. Qed.
Lemma dblexp_le_f3 v : 2<=v -> 2^(2^v) <= U.f 3 v.
Proof.
  intros hv. pose proof (exp_le_f2 v ltac:(lia)) as A.
  pose proof (U.f_id 2 v) as B.
  eapply Nat.le_trans; [apply Nat.pow_le_mono_r; [lia|exact A]|].
  eapply Nat.le_trans; [apply exp_le_f2;lia|].
  rewrite (U.f_S 2). change (U.iter 2 (U.f 2) v <= U.iter v (U.f 2) v).
  apply U.iter_mono_n; [apply U.f_id|exact hv].
Qed.

(* A clock upper bound, not a population comparison. W_L(Z) is the budget
   BEFORE the published score proof spends the second iterate. *)
Theorem clock_absorb T A L Z target :
  T <= 2^(3*(A+100)^2) -> A<=U.f_wk L Z ->
  25<=Z -> S L<=Z -> Z<=target -> T <= U.f_w2 target.
Proof.
  intros HT HA HZ HL Ht. set (v:=U.f_wk L Z) in *.
  assert (Hzv: Z<=v) by (apply U.f_wk_id).
  eapply Nat.le_trans; [exact HT|].
  eapply Nat.le_trans with (m:=2^(2^v)).
  - apply Nat.pow_le_mono_r; [lia|]. eapply Nat.le_trans; [|exact (square_floor v ltac:(lia))].
    apply Nat.mul_le_mono_l, Nat.pow_le_mono_l. lia.
  - eapply Nat.le_trans; [apply dblexp_le_f3; lia|].
    eapply Nat.le_trans with (m:=U.f_omega v); [apply U.f_le_omega;lia|].
    eapply Nat.le_trans with (m:=U.f_wk L v).
    + rewrite <- U.f_wk_0. apply U.f_wk_level_le; lia.
    + change (U.iter 2 (U.f_wk L) Z <= U.f_w2 target).
      eapply Nat.le_trans with (m:=U.f_wk (S L) Z); [apply U.iter_wk_le;lia|].
      eapply Nat.le_trans; [apply U.f_wk_le_w2; [exact HL|lia]|].
      apply U.f_w2_mono; assumption.
Qed.
Print Assumptions clock_absorb.
