(** The blank-D run of Ketchersid's C4. The explicit K0 halt writes one
    additional mark for both starting states. *)
From BB8 Require Import Individual112 BB11_C4 BB11_C4_bound.
From Coq Require Import Lia PeanoNat List.
Import ListNotations.
Set Default Goal Selector "!".
Notation startD := (D, tape0).
Notation run x y := (x -[tm]->* y).
Notation Tn n := (iter n Zs (1, 3)%nat).
Notation fuelD := (W 729 (W 548 38) / 4)%nat.
Opaque W Zs Rnd.

Lemma exit_one j b : run (Ca j b (1 >> const 0)) (Y (S j) (b+2) (const 0)).
Proof.
  rewrite (const_unfold _ 0) at 1.
  eapply evstep_trans; [apply progress_evstep, CA_SH |].
  replace (Ca (S j) b (const 0)) with (Ca (S j) b (0 >> const 0))
    by (f_equal; symmetry; apply const_unfold).
  apply progress_evstep, CA_EXIT.
Qed.

Lemma make_stock p m : run (Y p (2*m+4) (const 0))
  (Z 1 3 (2*p+1) ([1;0]^^m *> 1 >> 1 >> const 0)).
Proof.
  eapply evstep_trans; [apply progress_evstep, JPH0 |].
  eapply evstep_trans; [apply CONV_iter |].
  rewrite Nat.add_0_r. apply progress_evstep, RESTART.
Qed.

Notation tail180 := ([1;0]^^180 *> 1 >> 1 >> const 0).
Lemma boot_D : run startD (Ca 729 (W 729 (W 548 38)) (1 >> const 0)).
Proof.
  eapply evstep_trans with (c' := Ch 2 3 (1 >> const 0)).
  { unfold Ch, tape0. cbn [lpow Str_app app]. do 56 step. apply evstep_refl. }
  eapply evstep_trans; [apply progress_evstep, CH_CA |].
  eapply evstep_trans; [apply exit_one |].
  replace (W 2 3 + 2)%nat with (2*180+4)%nat by
    (rewrite W_S; cbn [iter]; rewrite !W_1; reflexivity).
  eapply evstep_trans; [apply make_stock |].
  eapply evstep_trans; [apply progress_evstep, (ZSTEP 1 3 3 tail180); cbn; lia |].
  rewrite Zs13. change (run (Y 3 (2*545+3) (0 >> 0 >> 0 >> tail180)) (Ca 729 (W 729 (W 548 38)) (1 >> const 0))).
  eapply evstep_trans; [apply progress_evstep, (ZCORE 2 545) |].
  rewrite W21.
  eapply evstep_trans; [apply (CA_SH_iter 180) |].
  eapply evstep_trans; [apply progress_evstep, CA_CH |].
  apply progress_evstep, CH_CA.
Qed.

Lemma residue_stock n : (n mod 4 = 2 -> n + 2 = 2*(2*(n/4))+4)%nat.
Proof. intros; mods; lia. Qed.

Lemma stock_D : run startD (X (fst (Tn 365)) (snd (Tn 365)+2)
                                 ([1;0;1;0]^^fuelD *> 1 >> 1 >> const 0)).
Proof.
  eapply evstep_trans; [apply boot_D |].
  eapply evstep_trans; [apply exit_one |].
  assert (Hb : (W 729 (W 548 38) mod 4 = 2)%nat).
  { rewrite W_mod4 by lia. rewrite W_par. reflexivity. }
  assert (E : (W 729 (W 548 38) + 2 = 2*(2*fuelD)+4)%nat)
    by (apply residue_stock; exact Hb).
  rewrite E. eapply evstep_trans; [apply make_stock |].
  eapply evstep_trans; [apply (ZLOOP 365 1 _ (1,3)%nat); cbn; lia |].
  rewrite lpow_double. unfold Z, X. apply evstep_refl.
Qed.

Notation qfirst := (iter fuelD Rnd (fst (Tn 365), snd (Tn 365) + 2)%nat).
Notation middle Q := (Tn (fst Q / 2 + 1)%nat).
Notation lastseed Q := (Tn ((fst (middle Q) + snd Q / 2 + 1) / 2)%nat).
Notation finalpair Q := (iter (snd (middle Q) / 4)%nat Rnd
                         (fst (lastseed Q), snd (lastseed Q) + 2)%nat).

Lemma run_D : run startD (c_end (fst (finalpair qfirst)) (snd (finalpair qfirst))).
Proof.
  destruct (iter_Zs_inv 365) as [Hp Hb].
  pose proof (plus2_mod4 _ Hb) as Hu.
  destruct (iter_Rnd_inv fuelD _ _ Hp Hu) as [Hp1 Hu1].
  eapply evstep_trans; [apply stock_D |].
  eapply evstep_trans; [apply ROUNDS'; assumption |].
  eapply evstep_trans; [apply MID; assumption |].
  destruct (iter_Zs_inv ((fst (middle qfirst) + snd qfirst / 2 + 1) / 2)) as [Hj Hv].
  eapply evstep_trans; [apply ROUNDS'; [exact Hj | apply plus2_mod4; exact Hv] |].
  apply progress_evstep, HALT.
Qed.

Theorem score_D : exists c, run startD c /\ halted tm c /\
  ones c (snd (finalpair qfirst) + 3 + fst (finalpair qfirst)).
Proof.
  eexists. split; [apply run_D |]. split; [apply c_end_halted | apply ones_c_end].
Qed.

(** Compare the exact recursive scores. A gap of two in the first
    coordinate survives division by two in the round counter. *)
Local Open Scope nat_scope.
Definition weak (x y : nat*nat) := fst x <= fst y /\ snd x <= snd y.
Definition ahead (x y : nat*nat) := fst x + 2 <= fst y /\ snd x <= snd y.

Lemma W_both i j a b : i <= j -> a <= b -> W i a <= W j b.
Proof.
  intros Hi Hb. transitivity (W i b); [apply W_mono; exact Hb |].
  replace j with ((j-i)+i) by (mods; lia). apply W_level_mono.
Qed.

Lemma Z_weak x y : weak x y -> weak (Zs x) (Zs y).
Proof.
  destruct x as [j b], y as [k d]. unfold weak. rewrite !Zs_unfold.
  cbn [fst snd]. intros [H K]. split; [mods; lia |].
  apply W_both; [mods; lia |]. apply W_both; [mods; lia|mods; lia].
Qed.

Lemma T_step n : weak (Tn n) (Tn (S n)).
Proof.
  induction n. - change (weak (1,3) (Zs (1,3))). rewrite Zs13. unfold weak; cbn; lia.
  - apply Z_weak. exact IHn.
Qed.

Lemma T_weak i j : i <= j -> weak (Tn i) (Tn j).
Proof.
  induction 1. - unfold weak; auto.
  - pose proof (T_step m). unfold weak in *; mods; lia.
Qed.

Lemma T_gap n : fst (Tn n) + 2 <= fst (Tn (S n)).
Proof.
  pose proof (T_weak 0 n (Nat.le_0_l n)) as [_ Hb].
  change (3 <= snd (Tn n)) in Hb. change (fst (Tn n) + 2 <= fst (Zs (Tn n))).
  destruct (Tn n) as [j b]. rewrite Zs_unfold. cbn [fst snd] in *. mods; lia.
Qed.

Lemma T_ahead i j : i < j -> ahead (Tn i) (Tn j).
Proof.
  intros H. pose proof (T_gap i). pose proof (T_weak (S i) j H).
  pose proof (T_weak i j ltac:(mods; lia)). unfold weak, ahead in *. mods; lia.
Qed.

Lemma T_index n : 2*n+1 <= fst (Tn n).
Proof. induction n; [cbn; mods; lia | pose proof (T_gap n); mods; lia]. Qed.

Lemma round_weak x y : weak x y -> weak (Rnd x) (Rnd y).
Proof.
  destruct x as [p u], y as [q v]. unfold weak. rewrite !Rnd_unfold.
  cbn [fst snd]. intros [H K].
  destruct (T_weak (p/2+1) (q/2+1) ltac:(mods; lia)). mods; lia.
Qed.

Lemma round_ahead x y : ahead x y -> ahead (Rnd x) (Rnd y).
Proof.
  destruct x as [p u], y as [q v]. unfold ahead. rewrite !Rnd_unfold.
  cbn [fst snd]. intros [H K].
  destruct (T_ahead (p/2+1) (q/2+1) ltac:(mods; lia)). mods; lia.
Qed.

Definition seed n := (fst (Tn n), snd (Tn n)+2).
Lemma seed_grows n : weak (seed n) (Rnd (seed n)).
Proof.
  unfold seed. rewrite Rnd_unfold. unfold weak. cbn [fst snd].
  pose proof (T_index n).
  destruct (T_weak n (fst (Tn n)/2+1) ltac:(mods; lia)). mods; lia.
Qed.

Lemma rounds_grow n r : weak (iter r Rnd (seed n)) (iter (S r) Rnd (seed n)).
Proof. induction r; [apply seed_grows | apply round_weak; exact IHr]. Qed.

Lemma rounds_compare n m a b : n < m -> a <= b ->
  ahead (iter a Rnd (seed n)) (iter b Rnd (seed m)).
Proof.
  intros Hnm Hab. induction Hab.
  - induction a. + destruct (T_ahead n m Hnm). unfold ahead, seed; cbn [iter fst snd]; mods; lia.
    + apply round_ahead; exact IHa.
  - pose proof (rounds_grow m m0). unfold weak, ahead in *. mods; lia.
Qed.

Lemma finish_compare x y : ahead x y -> ahead (finalpair x) (finalpair y).
Proof.
  intros [Hp Hu].
  destruct (T_ahead (fst x/2+1) (fst y/2+1) ltac:(mods; lia)) as [Hj Hb].
  apply rounds_compare; mods; lia.
Qed.

Lemma div_order x y z : 2*x+16 <= y -> y+3 <= z -> x/4 <= z/4.
Proof. intros; mods; lia. Qed.

Lemma fuel_order : (W 5 (W 2 4) / 4 <= fuelD)%nat.
Proof.
  rewrite W24.
  exact (div_order _ _ _ W5_le_W548 (W_grow 729 (W 548 38))).
Qed.

Lemma score_increases p q u v : p+2 <= q -> u <= v -> u+3+p < v+3+q.
Proof. mods; lia. Qed.

Lemma seeds_order : 3 < 365. Proof. lia. Qed.
Opaque iter.

Theorem beats_C4_score : exists cA cD nA nD,
    run c0 cA /\ halted tm cA /\ ones cA nA /\
    run startD cD /\ halted tm cD /\ ones cD nD /\ nA < nD.
Proof.
  destruct score_exact as [cA [HA [EA NA]]].
  destruct score_D as [cD [HD [ED ND]]].
  pose proof (rounds_compare 3 365 na1 fuelD seeds_order fuel_order) as HQ.
  destruct (finish_compare _ _ HQ) as [Hj Hu].
  exists cA, cD, (snd nFIN + 3 + fst nFIN), (snd (finalpair qfirst) + 3 + fst (finalpair qfirst)). split; [exact HA|]. split; [exact EA|]. split; [exact NA|].
  split; [exact HD|]. split; [exact ED|]. split; [exact ND|].
  exact (score_increases (fst nFIN) (fst (finalpair qfirst)) (snd nFIN) (snd (finalpair qfirst)) Hj Hu).
Qed.

Local Close Scope nat_scope.

(** The start-A table printed in the release. *)
Definition tmD : TM := fun '(q,s) => match q,s with
| A,0 => Some (1,L,E) | A,1 => Some (1,L,B)
| B,0 => Some (1,R,C) | B,1 => Some (0,L,A)
| C,0 => Some (1,L,A) | C,1 => Some (1,R,J)
| D,0 => Some (1,R,B) | D,1 => Some (1,R,H)
| E,0 => Some (1,L,F) | E,1 => Some (1,L,E)
| F,0 => Some (1,R,G) | F,1 => Some (0,L,E)
| G,0 => Some (1,R,D) | G,1 => Some (1,R,G)
| H,0 => Some (0,L,I) | H,1 => Some (1,L,F)
| I,0 => Some (0,R,C) | I,1 => Some (1,L,I)
| J,0 => Some (1,R,K) | J,1 => Some (0,R,G)
| K,0 => None         | K,1 => Some (0,L,B)
end.
Definition swap (q : Q) := match q with A => D | D => A | _ => q end.
Lemma swap_table : Perm tm tmD swap.
Proof.
  split.
  - intros q s; destruct q,s; cbn; discriminate || reflexivity.
  - intros q s w d q' H; destruct q,s; cbn in H; inversion H; reflexivity.
Qed.

Lemma ones_swap q t n : ones (q,t) n -> ones (swap q,t) n.
Proof.
  intros [q' [l [r [s [E N]]]]]. inversion E; subst.
  eexists _, _, _, _. split; [reflexivity | reflexivity].
Qed.

Theorem blank_A_comparison : exists a d nA nD tA tD,
  c0 -[tm]->> tA / a /\ halted tm a /\ ones a nA /\
  c0 -[tmD]->> tD / d /\ halted tmD d /\ ones d nD /\ (S nA < S nD)%nat.
Proof.
  destruct beats_C4_score as [a [[q t] [nA [nD [RA [HA [NA [RD [HD [ND H]]]]]]]]]].
  destruct (with_counter RA) as [tA CA]. destruct (with_counter RD) as [tD CD].
  exists a, (swap q,t), nA, nD, tA, tD.
  split; [exact CA |]. split; [exact HA |]. split; [exact NA |].
  split; [exact (perm_multistep _ _ _ swap_table _ _ _ _ _ CD) |].
  split; [exact (perm_halted _ _ _ _ _ swap_table HD) |].
  split; [apply ones_swap; exact ND | lia].
Qed.

Print Assumptions blank_A_comparison.
