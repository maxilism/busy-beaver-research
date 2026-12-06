(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import Lia PeanoNat.
From BB8 Require BB16_G6_cmp BB16_G6 JZ_UB G45Q17 Compare45 Individual172.
From New18 Require BB18_R4_5D Individual182.
Module C := BB16_G6_cmp. Module B := BB16_G6. Module N := G45Q17. Module U := JZ_UB. Module R := BB18_R4_5D.
Local Open Scope nat_scope.
Lemma GU n : B.iter n B.G 5 + 20 <= U.iter n U.f_omega 25.
Proof. induction n as [|n IH]; [reflexivity |]. cbn [B.iter U.iter].
 eapply Nat.le_trans; [apply C.J_G_ub|apply U.f_omega_mono;exact IH]. Qed.
Definition Y := U.f_w2 128.
Lemma X_bound : N.X45+20 <= Y.
Proof. rewrite <-Compare45.xx, <-Compare45.iter45. eapply Nat.le_trans;[apply GU|].
 unfold Y. eapply Nat.le_trans;[|apply (U.f_wk_le_w2 1 128);lia].
 change (U.iter 45 (U.f_wk 0) 25 <= U.f_wk 1 128). apply U.iter_wk_le;lia. Qed.
Lemma y_min : 128<=Y. Proof. unfold Y. pose proof (U.f_w2_gt 128 ltac:(lia));lia. Qed.
Opaque Y N.X45 B.hoc U.f_wk U.f_w2. Strategy opaque [Y N.X45 B.hoc U.f_wk U.f_w2].
Lemma cap k j : N.X45+12=3*k+2 -> B.hoc 0 k 5 + 2*k+2=3*S j -> 2*j+4 <= U.f_w2 Y.
Proof. intros H J. pose proof X_bound as X. pose proof y_min as ym.
 assert (P : k+25<=Y). { generalize dependent N.X45. intros;lia. }
 clear H X. generalize dependent Y. intros y ym P.
 pose proof (C.J_hoc_ub k 0 5) as h. cbn [Nat.add] in h.
 pose proof (U.f_wk_mono (S k) (k+5+20) y ltac:(lia)) as h'.
 pose proof (U.f_wk_ge2 (S k) y ltac:(lia)) as g.
 pose proof (U.f_wk_ge2 (S k) (U.f_wk (S k) y) ltac:(lia)) as gg.
 pose proof (U.iter_wk_le (S k) 2 y y ltac:(lia) (le_n y)) as it.
 rewrite !U.iter_S1, U.iter_0 in it.
 pose proof (U.f_wk_le_w2 (S (S k)) y ltac:(lia) ltac:(lia)) as top.
 lia. Qed.
Transparent R.f_w2 U.f_w2 R.f_wk U.f_wk R.f U.f R.f_omega U.f_omega R.iter U.iter.
Lemma scale : U.f_w2 = R.f_w2. Proof. reflexivity. Qed.
Lemma seed : 128 <= R.f_wk 13 11.
Proof. pose proof (R.f_le_omega 3 2 11 ltac:(lia) ltac:(lia) ltac:(lia)) as A.
 pose proof (R.f_wk_level_le 0 13 11 ltac:(lia) ltac:(lia)) as B. rewrite R.f_wk_0 in B.
 assert (E : R.f 3 2=2048) by (vm_compute;reflexivity). rewrite E in A.
 generalize dependent (R.f_omega 11). generalize (R.f_wk 13 11). clear. intros;lia. Qed.
Module Q18.
  Import New18.Individual182.
  Definition score n := exists c, c0 -[R.tm]->* c /\ halted R.tm c /\ R.ones c n.
End Q18.
Lemma finish_bound j n a b d e : 2*j+4 <= a -> a <= b -> b <= d -> d <= e -> e < n -> (2*j+3)+1 < n+1.
Proof. intros;lia. Qed.
Lemma scale2 x : U.f_w2 (U.f_w2 x) = R.f_w2 (R.f_w2 x). Proof. rewrite scale. reflexivity. Qed.
Transparent Y. Strategy expand [Y].
Opaque U.f_w2 R.f_w2. Strategy opaque [U.f_w2 R.f_w2].
Lemma transfer x n : n <= U.f_w2 (U.f_w2 x) -> n <= R.f_w2 (R.f_w2 x).
Proof. rewrite <- (scale2 x). trivial. Qed.
Lemma capR k j : N.X45+12=3*k+2 -> B.hoc 0 k 5 + 2*k+2=3*S j -> 2*j+4 <= R.f_w2 (R.f_w2 128).
Proof. intros K J. exact (transfer 128 _ (cap k j K J)). Qed.
Opaque R.f_w2 R.f_wk R.f_omega R.f U.f_w2 U.f_wk N.X45.
Strategy opaque [R.f_w2 R.f_wk R.f_omega R.f U.f_w2 U.f_wk N.X45].
Theorem orders_18 : N.X45 mod 9 = 2 -> exists j n, Compare45.Q17.score j /\ Q18.score n /\ (2*j+3)+1 < n+1.
Proof. intro H. destruct (N.conditional_score H) as (k & j & K & J & T).
 rewrite Compare45.nU in J. pose proof (capR k j K J) as UB.
 destruct R.sigma_lower_bound as (c & n & E & Halt & O & LB).
 pose proof (R.f_w2_mono _ _ (R.f_w2_mono _ _ seed)) as G.
 set (v := R.f_w2 (R.f_w2 (R.f_wk 13 11))) in G, LB. pose proof (R.f_w2_id v) as L1.
 pose proof (R.f_w2_id (R.f_w2 v)) as L2. exists j,n. split; [exact T|]. split;[exists c;auto|].
 exact (finish_bound j n _ v _ _ UB G L1 L2 LB). Qed.
Print Assumptions orders_18.
