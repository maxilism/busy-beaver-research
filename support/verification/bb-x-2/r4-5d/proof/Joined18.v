(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import Lia PeanoNat.
From BB8 Require BB18_R18c BB19_J19sq_cmp JZ_UB Individual182.
From New18 Require BB18_R4_5D Individual182.
Module R := BB18_R18c. Module D := BB18_R4_5D. Module U := JZ_UB.
Module OldSide.
  Import BB8.Individual182.
  Definition score (n:nat) : Prop := exists c, c0 -[R.tm]->* c /\ halted R.tm c /\ R.ones c n.
  Lemma upper : exists n, score n /\ (n <= U.f_w2 (U.f_w2 (U.f 5 2)))%nat.
  Proof.
    destruct R.score_exact as (a & k & b & a' & j & c & E1 & E2 & E3 & E4 & E5 & P & H & O).
    exists (2 * S j + 1)%nat. split; [exists c; auto |].
    exact (BB19_J19sq_cmp.R18c_count_ub a k b a' j E1 E2 E3 E4 E5).
  Qed.
End OldSide.
Module NewSide.
  Import New18.Individual182.
  Definition score (n:nat) : Prop := exists c, c0 -[D.tm]->* c /\ halted D.tm c /\ D.ones c n.
End NewSide.
Local Open Scope nat_scope.
Transparent D.f D.f_w2 D.f_wk D.f_omega D.iter U.f U.f_w2 U.f_wk U.f_omega U.iter.
Lemma same_f : U.f = D.f. Proof. reflexivity. Qed.
Lemma same_w2 : U.f_w2 = D.f_w2. Proof. reflexivity. Qed.
Opaque U.f U.f_w2 D.f D.f_w2 D.f_wk D.f_omega.
Strategy opaque [U.f U.f_w2 D.f D.f_w2 D.f_wk D.f_omega].
Theorem beats_R18c_blank : exists n m, OldSide.score n /\ NewSide.score m /\ n < m+1.
Proof.
  destruct OldSide.upper as (n & Hn & UB).
  destruct D.sigma_lower_bound as (c & m & Rn & Hh & O & LB).
  rewrite same_f, same_w2 in UB.
  assert (h : D.f 5 2 <= D.f_wk 13 11).
  { eapply Nat.le_trans; [apply (D.f_le_omega 5 2 11); lia |].
    rewrite <- D.f_wk_0; apply D.f_wk_level_le; lia. }
  pose proof (D.f_w2_mono _ _ (D.f_w2_mono _ _ h)) as X.
  set (v := D.f_w2 (D.f_w2 (D.f_wk 13 11))) in *.
  pose proof (D.f_w2_id v) as H1. pose proof (D.f_w2_id (D.f_w2 v)) as H2.
  exists n,m. split; [exact Hn |]. split; [exists c; auto | lia].
Qed.
Print Assumptions beats_R18c_blank.
