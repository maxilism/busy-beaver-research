(** * Formal Coq proof that C4@D halts and strictly beats C4@A in both score and steps *)

(** Target machine C4@D: unmodified Ketchersid C4
      1RB1RH_1RC0LD_1LD1RJ_1LE1LB_1LF1LE_1RG0LE_1RA1RG_0LI1LF_0RC1LI_1RK0RG_---0LB
    started in state D on the blank tape (c0_D := D;; tape0), together with exact
    isomorphisms to both start-A presentations:
      - A <-> D relabelling (tm_AD):
        1LE1LB_1RC0LA_1LA1RJ_1RB1RH_1LF1LE_1RG0LE_1RD1RG_0LI1LF_0RC1LI_1RK0RG_---0LB
      - Canonical 1RB-TNF (tm_TNF, L <-> R mirror + first-visit renaming):
        1RB1RF_1RC1RB_1LD0RB_1LE1LD_1LF1LH_1LG0RA_1RA1LJ_0RI1RC_0LG1RI_1LK0LD_---0RF

    Imports BB11_C4 and BB11_C4_bound verbatim. Zero axioms / zero Admitted.

    Main theorems:
      - C4D_halts, C4D_AD_halts, C4D_TNF_halts
      - C4D_score_exact, C4D_AD_score_exact, C4D_TNF_score_exact
      - C4D_sigma_lower_bound  : N(C4@D) > f_omega2 (f_omega2 (f 729 (f 548 38)))
      - C4D_beats_C4A_score    : N(C4@D) > N(C4@A) (and TNF version C4D_TNF_beats_C4A_score)
      - C4D_beats_C4A_steps    : S(C4@D) > S(C4@A) (and TNF version C4D_TNF_beats_C4A_steps) *)

From BB8 Require Import Individual112.
From BB8 Require Import BB11_C4.
From BB8 Require Import BB11_C4_bound.
From Coq Require Import Lia PeanoNat List ArithRing.
Import ListNotations.
Set Default Goal Selector "!".

Local Open Scope sym_scope.

(** ** Section 1: Blank-tape start in state D and fast 5-chunk boot *)

Definition c0_D : Q * tape := D;; tape0.

Lemma W23 : W 2 3 = 362%nat.
Proof. rewrite W_S. cbn [iter]. rewrite !W_1. reflexivity. Qed.

Lemma boot_D_56 : c0_D -->* Ch 2 3 (1 >> const 0).
Proof.
  unfold c0_D, tape0, Ch. cbn [lpow Str_app app].
  do 56 step.
  apply evstep_refl.
Qed.

Lemma boot_D_Y3 : c0_D -->* Y 3 364 (const 0).
Proof.
  eapply evstep_trans; [apply boot_D_56 |].
  eapply evstep_trans; [apply progress_evstep, (CH_CA 2 3) |].
  rewrite W23.
  assert (E1 : Ca 2 362 (1 >> const 0) = Ca 2 362 (1 >> 0 >> const 0))
    by (f_equal; f_equal; apply const_unfold).
  rewrite E1.
  eapply evstep_trans; [apply progress_evstep, CA_SH |].
  assert (E2 : Ca 3 362 (const 0) = Ca 3 362 (0 >> const 0))
    by (f_equal; apply const_unfold).
  rewrite E2.
  apply progress_evstep.
  replace 364%nat with (362 + 2)%nat by reflexivity.
  apply CA_EXIT.
Qed.

Lemma boot_D_Z137 : c0_D -->* Z 1 3 7 ([1; 0]^^180 *> 1 >> 1 >> const 0).
Proof.
  eapply evstep_trans; [apply boot_D_Y3 |].
  replace 364%nat with (2 * 180 + 4)%nat by reflexivity.
  eapply evstep_trans; [apply progress_evstep, (JPH0 3 180) |].
  eapply evstep_trans; [apply CONV_iter |].
  replace (3 + 0)%nat with 3%nat by reflexivity.
  replace 7%nat with (2 * 3 + 1)%nat by reflexivity.
  apply progress_evstep, RESTART.
Qed.

Lemma boot_D_Z3 : c0_D -->* Z 3 1091 3 ([1; 0]^^180 *> 1 >> 1 >> const 0).
Proof.
  eapply evstep_trans; [apply boot_D_Z137 |].
  replace 7%nat with (4 + 3)%nat by reflexivity.
  eapply evstep_trans; [apply progress_evstep, (ZSTEP 1 3 3); [lia | reflexivity] |].
  rewrite Zs13. cbn [fst snd]. apply evstep_refl.
Qed.

Lemma boot_D_ca : c0_D -->* Ca 729 (W 729 (W 548 38)) (1 >> const 0).
Proof.
  eapply evstep_trans; [apply boot_D_Z3 |].
  unfold Z.
  replace 3%nat with (S 2) at 1 by reflexivity.
  replace (1091 + 2)%nat with (2 * 545 + 3)%nat by reflexivity.
  cbn [lpow app Str_app].
  eapply evstep_trans; [apply progress_evstep, (ZCORE 2 545) |].
  replace (2 + 545 + 2)%nat with 549%nat by reflexivity.
  replace (2 + 545 + 1)%nat with 548%nat by reflexivity.
  rewrite W21.
  eapply evstep_trans; [apply (CA_SH_iter 180 549 (W 548 38) (1 >> 1 >> const 0)) |].
  replace (549 + 180)%nat with 729%nat by reflexivity.
  eapply evstep_trans; [apply progress_evstep, CA_CH |].
  apply progress_evstep, CH_CA.
Qed.

Lemma W729_mod : W 729 (W 548 38) = (4 * (W 729 (W 548 38) / 4) + 2)%nat.
Proof.
  assert (G : forall v x, (v mod 4 = 3 - x mod 2)%nat -> (x mod 2 = 1)%nat -> v = (4 * (v / 4) + 2)%nat)
    by (intros; mods; lia).
  apply (G _ (W 548 38)).
  - apply W_mod4. lia.
  - rewrite W_par. reflexivity.
Qed.

Lemma boot_D_gen : forall a,
  Ca 729 (4 * a + 2) (1 >> const 0) -->*
  X (fst (iter 365 Zs (1, 3)%nat)) (snd (iter 365 Zs (1, 3)%nat) + 2) ([1; 0; 1; 0]^^a *> 1 >> 1 >> const 0).
Proof.
  intros a.
  assert (E1 : Ca 729 (4 * a + 2) (1 >> const 0) = Ca 729 (4 * a + 2) (1 >> 0 >> const 0))
    by (f_equal; f_equal; apply const_unfold).
  rewrite E1.
  eapply evstep_trans; [apply progress_evstep, CA_SH |].
  assert (E2 : Ca 730 (4 * a + 2) (const 0) = Ca 730 (4 * a + 2) (0 >> const 0))
    by (f_equal; apply const_unfold).
  rewrite E2.
  eapply evstep_trans; [apply progress_evstep, CA_EXIT |].
  replace (4 * a + 2 + 2)%nat with (2 * (2 * a) + 4)%nat by lia.
  eapply evstep_trans; [apply progress_evstep, (JPH0 730 (2 * a)) |].
  eapply evstep_trans; [apply CONV_iter |].
  eapply evstep_trans; [apply progress_evstep, RESTART |].
  replace (2 * (730 + 0) + 1)%nat with (4 * 365 + 1)%nat by reflexivity.
  eapply evstep_trans; [apply (ZLOOP 365 1 _ (1, 3)%nat); cbn; lia |].
  rewrite lpow_double. unfold Z, X. apply evstep_refl.
Qed.

(** ** Section 2: Halting run and exact score for C4@D *)

Notation nT3_D := (iter 365 Zs (1, 3)%nat).
Notation na1_D := (W 729 (W 548 38) / 4)%nat.
Notation nQ1_D := (iter na1_D Rnd (fst nT3_D, snd nT3_D + 2)%nat).
Notation nM1_D := (iter (fst nQ1_D / 2 + 1) Zs (1, 3)%nat).
Notation ns2_D := ((fst nM1_D + snd nQ1_D / 2 + 1) / 2)%nat.
Notation nc2_D := (snd nM1_D / 4)%nat.
Notation nT4_D := (iter ns2_D Zs (1, 3)%nat).
Notation nFIN_D := (iter nc2_D Rnd (fst nT4_D, snd nT4_D + 2)%nat).

Lemma run_Q1_D : c0_D -->* X (fst nQ1_D) (snd nQ1_D) (1 >> 1 >> const 0) /\
  (fst nQ1_D mod 2 = 1)%nat /\ (snd nQ1_D mod 4 = 1)%nat.
Proof.
  destruct (iter_Zs_inv 365) as [H1 H2].
  pose proof (plus2_mod4 _ H2) as H3.
  split; [| exact (iter_Rnd_inv _ _ _ H1 H3)].
  eapply evstep_trans; [apply boot_D_ca |].
  rewrite W729_mod at 1.
  eapply evstep_trans; [apply boot_D_gen |].
  apply ROUNDS'; assumption.
Qed.

Lemma run_FIN_D : c0_D -->* c_end (fst nFIN_D) (snd nFIN_D).
Proof.
  destruct run_Q1_D as [Hrun [H1 H2]].
  destruct (iter_Zs_inv ns2_D) as [H3 H4].
  pose proof (plus2_mod4 _ H4) as H5.
  eapply evstep_trans; [exact Hrun |].
  eapply evstep_trans; [apply MID; assumption |].
  eapply evstep_trans; [apply ROUNDS'; assumption |].
  apply progress_evstep, HALT.
Qed.

Theorem C4D_halts : halts tm c0_D.
Proof.
  destruct (with_counter run_FIN_D) as [n Hn].
  eapply halts_multistep; [| exact Hn].
  apply halted_halts. apply c_end_halted.
Qed.

Theorem C4D_score_exact :
  exists c, c0_D -->* c /\ halted tm c /\ ones c (snd nFIN_D + 3 + fst nFIN_D).
Proof.
  exists (c_end (fst nFIN_D) (snd nFIN_D)).
  split; [exact run_FIN_D |].
  split; [apply c_end_halted |].
  apply ones_c_end.
Qed.

(** ** Section 3: Exact isomorphisms to start-A tables tm_AD and tm_TNF *)

(* A <-> D relabelling (start A):
   1LE1LB_1RC0LA_1LA1RJ_1RB1RH_1LF1LE_1RG0LE_1RD1RG_0LI1LF_0RC1LI_1RK0RG_---0LB *)
Definition tm_AD : TM := fun '(q, s) =>
  match q, s with
  | A, 0 => Some (1, L, E)  | A, 1 => Some (1, L, B)
  | B, 0 => Some (1, R, C)  | B, 1 => Some (0, L, A)
  | C, 0 => Some (1, L, A)  | C, 1 => Some (1, R, J)
  | D, 0 => Some (1, R, B)  | D, 1 => Some (1, R, H)
  | E, 0 => Some (1, L, F)  | E, 1 => Some (1, L, E)
  | F, 0 => Some (1, R, G)  | F, 1 => Some (0, L, E)
  | G, 0 => Some (1, R, D)  | G, 1 => Some (1, R, G)
  | H, 0 => Some (0, L, I)  | H, 1 => Some (1, L, F)
  | I, 0 => Some (0, R, C)  | I, 1 => Some (1, L, I)
  | J, 0 => Some (1, R, K)  | J, 1 => Some (0, R, G)
  | K, 0 => None            | K, 1 => Some (0, L, B)
  end.

Definition swap_AD (q : Q) : Q :=
  match q with
  | A => D | D => A | x => x
  end.

Lemma perm_tm_AD : Perm tm tm_AD swap_AD.
Proof.
  split; intros q s; destruct q, s; try discriminate;
    intros; inversion H; subst; reflexivity.
Qed.

(* Canonical 1RB-TNF (start A, L <-> R mirror + first-visit renaming):
   1RB1RF_1RC1RB_1LD0RB_1LE1LD_1LF1LH_1LG0RA_1RA1LJ_0RI1RC_0LG1RI_1LK0LD_---0RF *)
Definition tm_TNF : TM := fun '(q, s) =>
  match q, s with
  | A, 0 => Some (1, R, B)  | A, 1 => Some (1, R, F)
  | B, 0 => Some (1, R, C)  | B, 1 => Some (1, R, B)
  | C, 0 => Some (1, L, D)  | C, 1 => Some (0, R, B)
  | D, 0 => Some (1, L, E)  | D, 1 => Some (1, L, D)
  | E, 0 => Some (1, L, F)  | E, 1 => Some (1, L, H)
  | F, 0 => Some (1, L, G)  | F, 1 => Some (0, R, A)
  | G, 0 => Some (1, R, A)  | G, 1 => Some (1, L, J)
  | H, 0 => Some (0, R, I)  | H, 1 => Some (1, R, C)
  | I, 0 => Some (0, L, G)  | I, 1 => Some (1, R, I)
  | J, 0 => Some (1, L, K)  | J, 1 => Some (0, L, D)
  | K, 0 => None            | K, 1 => Some (0, R, F)
  end.

Definition tnf_map (q : Q) : Q :=
  match q with
  | D => A | E => B | F => C | G => D
  | A => E | B => F | C => G
  | H => H | I => I | J => J | K => K
  end.

Lemma perm_tm_TNF : Perm (flip tm) tm_TNF tnf_map.
Proof.
  split; intros q s; destruct q, s; try discriminate;
    intros; inversion H; subst; reflexivity.
Qed.

Lemma ones_perm_q : forall q q' t N, ones (q;; t) N -> ones (q';; t) N.
Proof.
  intros q q' t N [qx [L [R [s [Heq HN]]]]].
  inversion Heq; subst.
  exists q', L, R, s. split; reflexivity.
Qed.

Lemma ones_flip_conf : forall c N, ones c N -> ones (flip_conf c) N.
Proof.
  intros c N [q [L [R [s [Heq HN]]]]]. subst c.
  exists q, R, L, s. split; [reflexivity | lia].
Qed.

Lemma C4D_AD_halts_in_iff : forall n, halts_in tm c0_D n <-> halts_in tm_AD c0 n.
Proof.
  intros n. unfold c0_D, c0. change q0 with (swap_AD D).
  split.
  - apply perm_halts_in, perm_tm_AD.
  - apply perm_halts_in', perm_tm_AD.
Qed.

Lemma unflip_step : forall (M : TM) c c',
  c -[ flip M ]-> c' -> flip_conf c -[ M ]-> flip_conf c'.
Proof.
  intros M [q [[l s] r]] c' H.
  inverts H as E; unfold flip in E;
    destruct (M (q, s)) as [[[sx []] qx] |] eqn:HM; try discriminate;
    inverts E; [apply step_right | apply step_left]; exact HM.
Qed.

Lemma unflip_multistep : forall (M : TM) n c c',
  c -[ flip M ]->> n / c' -> flip_conf c -[ M ]->> n / flip_conf c'.
Proof.
  intros M n. induction n as [| n IH]; intros c c' H; inverts H as H1 H2.
  - constructor.
  - econstructor; [apply unflip_step; exact H1 | apply IH; exact H2].
Qed.

Lemma unflip_halted : forall (M : TM) c,
  halted (flip M) c -> halted M (flip_conf c).
Proof.
  intros M [q [[l s] r]] H. unfold halted, flip in *. simpl in *.
  destruct (M (q, s)) as [[[s' d'] q'] |]; [discriminate | reflexivity].
Qed.

Lemma unflip_halts_in : forall (M : TM) c n,
  halts_in (flip M) c n -> halts_in M (flip_conf c) n.
Proof.
  intros M c n [ch [Hexec Hhalt]].
  exists (flip_conf ch).
  split; [apply unflip_multistep; exact Hexec | apply unflip_halted; exact Hhalt].
Qed.

Lemma C4D_TNF_halts_in_iff : forall n, halts_in tm c0_D n <-> halts_in tm_TNF c0 n.
Proof.
  intros n. unfold c0_D, c0. change q0 with (tnf_map D).
  split; intros H.
  - apply (perm_halts_in (flip tm) tm_TNF tnf_map D tape0 n perm_tm_TNF).
    change (D;; tape0) with (flip_conf (D;; tape0)).
    apply flip_halts_in. exact H.
  - apply (perm_halts_in' (flip tm) tm_TNF tnf_map D tape0 n perm_tm_TNF) in H.
    apply unflip_halts_in in H. exact H.
Qed.

Theorem C4D_AD_halts : halts tm_AD c0.
Proof.
  destruct C4D_halts as [n Hn]. exists n. apply C4D_AD_halts_in_iff. exact Hn.
Qed.

Theorem C4D_TNF_halts : halts tm_TNF c0.
Proof.
  destruct C4D_halts as [n Hn]. exists n. apply C4D_TNF_halts_in_iff. exact Hn.
Qed.

Theorem C4D_AD_score_exact :
  exists c, c0 -[ tm_AD ]->* c /\ halted tm_AD c /\ ones c (snd nFIN_D + 3 + fst nFIN_D).
Proof.
  destruct C4D_score_exact as [[q t] [Hrun [Hhalt Hones]]].
  destruct (with_counter Hrun) as [n Hn].
  exists (swap_AD q;; t).
  split.
  - eapply without_counter.
    change c0 with (swap_AD D;; tape0).
    exact (perm_multistep tm tm_AD swap_AD perm_tm_AD n D tape0 q t Hn).
  - split.
    + exact (perm_halted tm tm_AD swap_AD q t perm_tm_AD Hhalt).
    + exact (ones_perm_q q (swap_AD q) t _ Hones).
Qed.

Theorem C4D_TNF_score_exact :
  exists c, c0 -[ tm_TNF ]->* c /\ halted tm_TNF c /\ ones c (snd nFIN_D + 3 + fst nFIN_D).
Proof.
  destruct C4D_score_exact as [[q t] [Hrun [Hhalt Hones]]].
  destruct (with_counter Hrun) as [n Hn].
  pose proof (flip_multistep tm n c0_D (q;; t) Hn) as Hf.
  change (flip_conf c0_D) with (D;; tape0) in Hf.
  destruct t as [[l s] r].
  exists (tnf_map q;; (r, s, l)).
  split.
  - eapply without_counter.
    change c0 with (tnf_map D;; tape0).
    exact (perm_multistep (flip tm) tm_TNF tnf_map perm_tm_TNF n D tape0 q (r, s, l) Hf).
  - split.
    + apply (perm_halted (flip tm) tm_TNF tnf_map q (r, s, l) perm_tm_TNF).
      exact (flip_halted tm (q;; (l, s, r)) Hhalt).
    + apply (ones_perm_q q (tnf_map q) (r, s, l)).
      exact (ones_flip_conf (q;; (l, s, r)) _ Hones).
Qed.

(** ** Section 4: Fast-growing hierarchy lower bound for C4@D *)

Local Close Scope sym_scope.
Local Open Scope nat_scope.

Opaque W Zs Rnd f f_omega f_omega1 f_omega2.

Lemma W_S_step : forall j b, W (S j) (S b) = W j (W (S j) b).
Proof. intros j b. rewrite !W_S. reflexivity. Qed.

Lemma W2_pow3 : forall k, 3 ^ (k + 1) <= W 2 k.
Proof.
  induction k as [| k IHk].
  - rewrite W_S. cbn [iter]. rewrite !W_1. simpl. lia.
  - rewrite W_S.
    change (iter (S (S k)) (W 1) 2) with (W 1 (iter (S k) (W 1) 2)).
    rewrite W_1, <- W_S.
    replace (S k + 1) with (S (k + 1)) by lia.
    rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma f2_mul_pow2 : forall k x, iter k (f 1) x = x * 2 ^ k.
Proof.
  induction k as [| k IHk]; intros x; cbn [iter].
  - simpl. lia.
  - rewrite f1, IHk, Nat.pow_succ_r'. nia.
Qed.

Lemma f2_eq : forall n, f 2 n = n * 2 ^ n.
Proof. intros n. rewrite f_S. apply f2_mul_pow2. Qed.

Lemma two_f2_le_3pow : forall n, 1 <= n -> 2 * f 2 n <= 3 ^ (2 * n + 1).
Proof.
  induction n as [| n IHn]; intros Hn; [lia |].
  destruct n as [| n'].
  - rewrite f2_eq. simpl. lia.
  - specialize (IHn ltac:(lia)).
    rewrite f2_eq in *.
    replace (2 * S (S n') + 1) with (S (S (2 * S n' + 1))) by lia.
    rewrite (Nat.pow_succ_r' 2 (S n')), (Nat.pow_succ_r' 3 (S (2 * S n' + 1))), (Nat.pow_succ_r' 3 (2 * S n' + 1)).
    set (P2 := 2 ^ S n') in *.
    set (P3 := 3 ^ (2 * S n' + 1)) in *.
    nia.
Qed.

Lemma W_ge_2f : forall j, 2 <= j -> forall n, 1 <= n -> 2 * f j n <= W j (2 * n).
Proof.
  intros j Hj. induction j as [| j IHj]; [lia |].
  destruct j as [| j]; [lia |].
  destruct j as [| j].
  - intros n Hn.
    pose proof (two_f2_le_3pow n Hn) as H1.
    pose proof (W2_pow3 (2 * n)) as H2. lia.
  - assert (Hstep : forall k y z, 1 <= y -> 2 * y <= z ->
        2 * iter k (f (S (S j))) y <= iter k (W (S (S j))) z).
    { induction k as [| k IHk]; intros y z Hy Hz; cbn [iter]; [exact Hz |].
      pose proof (iter_ge (f (S (S j))) (f_id (S (S j))) k y) as Hge.
      specialize (IHk y z Hy Hz).
      pose proof (IHj ltac:(lia) (iter k (f (S (S j))) y) ltac:(lia)) as Hw.
      pose proof (W_mono (S (S j)) (2 * iter k (f (S (S j))) y) (iter k (W (S (S j))) z) IHk).
      lia. }
    intros n Hn.
    rewrite f_S, W_S.
    replace (S (2 * n)) with (n + (n + 1)) by lia.
    rewrite iter_add.
    apply Hstep; [exact Hn |].
    pose proof (iter_lin3 (W (S (S j))) (W_grow (S (S j))) (n + 1) 2). lia.
Qed.

Lemma W_iter_2f : forall j, 2 <= j -> forall k y z, 1 <= y -> 2 * y <= z ->
  2 * iter k (f j) y <= iter k (W j) z.
Proof.
  intros j Hj. induction k as [| k IHk]; intros y z Hy Hz; cbn [iter]; [exact Hz |].
  pose proof (iter_ge (f j) (f_id j) k y) as Hge.
  specialize (IHk y z Hy Hz).
  pose proof (W_ge_2f j Hj (iter k (f j) y) ltac:(lia)) as Hw.
  pose proof (W_mono j (2 * iter k (f j) y) (iter k (W j) z) IHk). lia.
Qed.

Lemma W22 : W 2 2 = 119.
Proof. rewrite W_S. cbn [iter]. rewrite !W_1. reflexivity. Qed.

Lemma W548_38_ge : 2 * f 548 38 <= W 548 38.
Proof.
  rewrite W_S', f_S.
  apply (W_iter_2f 547 ltac:(lia) 38 38 (W 547 2) ltac:(lia)).
  pose proof (W_level_mono 545 2 2) as H1. change (545 + 2) with 547 in H1.
  rewrite W22 in H1. lia.
Qed.

Lemma W729_ge_4f : forall m x, 1 <= m -> 2 * m <= x -> 4 * f 729 m <= W 729 x.
Proof.
  intros m x Hm Hx.
  pose proof (W_mono 729 (2 * m) x Hx) as H1.
  assert (H2 : 4 * f 729 m <= W 729 (2 * m)).
  { rewrite W_S, f_S. cbn [iter].
    replace (2 * m) with (m + m) by lia.
    rewrite iter_add.
    pose proof (iter_lin3 (W 728) (W_grow 728) m 2) as Hlin.
    pose proof (W_iter_2f 728 ltac:(lia) m m (iter m (W 728) 2) Hm ltac:(lia)) as Hit.
    pose proof (W_level_mono 727 1 (iter m (W 728) (iter m (W 728) 2))) as Hlvl.
    change (727 + 1) with 728 in Hlvl.
    rewrite W_1 in Hlvl. lia. }
  lia.
Qed.

Lemma a1_D_ge : f 729 (f 548 38) <= na1_D.
Proof.
  assert (Hm : 1 <= f 548 38) by (pose proof (f_id 548 38); lia).
  pose proof (W729_ge_4f (f 548 38) (W 548 38) Hm W548_38_ge) as H.
  generalize (W 729 (W 548 38)) (f 729 (f 548 38)) H. intros w x Hx. mods; lia.
Qed.

Lemma a1_D_pos : 1 <= na1_D.
Proof.
  pose proof (W_grow 548 38) as H1.
  pose proof (W_grow 729 (W 548 38)) as H2.
  exact (div4_pos (W 729 (W 548 38)) ltac:(lia)).
Qed.

Lemma W_step2 : forall j, 1 <= j -> W j 2 + 9 <= W (S j) 2.
Proof.
  intros j Hj. rewrite W_S_2.
  pose proof (W_level_mono (j - 1) 1 (W j (W j 2))) as H1.
  replace (j - 1 + 1) with j in H1 by lia. rewrite W_1 in H1.
  pose proof (W_grow j 2). pose proof (W_grow j (W j 2)). lia.
Qed.

Lemma W_lin9 : forall d j, 1 <= j -> W j 2 + 9 * d <= W (d + j) 2.
Proof.
  induction d as [| d IHd]; intros j Hj; [simpl; lia |].
  specialize (IHd j Hj). pose proof (W_step2 (d + j) ltac:(lia)).
  change (S d + j) with (S (d + j)). lia.
Qed.

Lemma W548_38_ge_1091 : 1091 <= W 548 38.
Proof.
  pose proof (W_level_mono 546 2 38) as H1. change (546 + 2) with 548 in H1.
  pose proof (W_mono 2 4 38 ltac:(lia)) as H2.
  rewrite W24 in H2. lia.
Qed.

Lemma snd_iter3_ge_W729 : forall M, 1091 <= M ->
  2 * W 729 M + 16 <= W (549 + M / 2) (W 548 1).
Proof.
  intros M HM.
  set (d := 549 + M / 2 - 731).
  assert (Hd : 549 + M / 2 = S (d + 730)) by (unfold d; mods; lia).
  assert (H9d : M + 1 <= W (d + 730) 2).
  { pose proof (W_lin9 d 730 ltac:(lia)) as Hl.
    assert (Hbase : 9 * d >= M + 1) by (unfold d; mods; lia). lia. }
  rewrite Hd.
  pose proof (W_grow 548 1) as Hg1.
  pose proof (W_mono (S (d + 730)) 2 (W 548 1) ltac:(lia)) as Hm1.
  rewrite W_S_2 in Hm1.
  pose proof (W_grow (d + 730) (W (d + 730) 2)) as Hg2.
  pose proof (W_mono (d + 730) (W (d + 730) 2) (W (d + 730) (W (d + 730) 2)) ltac:(lia)) as Hm2.
  pose proof (W_level_mono d 730 (W (d + 730) 2)) as Hlv1.
  pose proof (W_mono 730 (M + 1) (W (d + 730) 2) H9d) as Hm3.
  assert (H730 : 2 * W 729 M + 16 <= W 730 (M + 1)).
  { replace (M + 1) with (S M) by lia.
    change (W 730 (S M)) with (W (S 729) (S M)).
    rewrite W_S_step.
    change (S 729) with 730.
    pose proof (W_level 729 M) as Hlv2.
    change (S 729) with 730 in Hlv2.
    pose proof (W_mono 729 (W 729 M) (W 730 M) Hlv2) as Hm4.
    pose proof (W_level_mono 728 1 (W 729 M)) as Hlv3.
    change (728 + 1) with 729 in Hlv3.
    rewrite W_1 in Hlv3.
    pose proof (W_grow 729 M) as Hg3. lia. }
  lia.
Qed.

Lemma iter3_Zs_eq : iter 3 Zs (1, 3) = (549 + W 548 38 / 2 + 1, W (549 + W 548 38 / 2) (W 548 1)).
Proof.
  change (iter 3 Zs (1, 3)) with (Zs (iter 2 Zs (1, 3))).
  rewrite Z12, Zs_unfold.
  change (549 - 1) with 548. reflexivity.
Qed.

Lemma fst_iter4_D : 4 * na1_D + 8 <= fst (iter 4 Zs (1, 3)).
Proof.
  change (iter 4 Zs (1, 3)) with (Zs (iter 3 Zs (1, 3))).
  rewrite iter3_Zs_eq, Zs_unfold. cbn [fst].
  pose proof (snd_iter3_ge_W729 (W 548 38) W548_38_ge_1091) as H.
  generalize (W 729 (W 548 38)) (W (549 + W 548 38 / 2) (W 548 1)) H.
  intros w v Hv. mods; lia.
Qed.

Lemma fst_iter4_le_365 : fst (iter 4 Zs (1, 3)) <= fst nT3_D.
Proof.
  assert (E : iter 365 Zs (1, 3) = iter 361 Zs (iter 4 Zs (1, 3)))
    by (rewrite <- iter_add; reflexivity).
  rewrite E.
  destruct (Z_any 4 ltac:(lia)) as [Hok _].
  destruct (Zs_iter_dom 361 _ Hok) as [_ [H2 _]]. lia.
Qed.

Lemma T3_D_big : 4 * na1_D + 8 <= fst nT3_D.
Proof. pose proof fst_iter4_D. pose proof fst_iter4_le_365. lia. Qed.

Lemma Q1_D_dom : 4 * f_omega2 na1_D + 8 <= fst nQ1_D.
Proof. exact (Q1_gen na1_D nT3_D a1_D_pos T3_D_big). Qed.

Lemma f2a1_D_pos : 1 <= f_omega2 na1_D.
Proof. pose proof (f_omega2_id na1_D). pose proof a1_D_pos. lia. Qed.

Lemma FIN_D_dom : 4 * f_omega2 (f_omega2 na1_D) + 8 <= fst nFIN_D.
Proof. exact (stock2_dom (f_omega2 na1_D) (fst nQ1_D) (snd nQ1_D) f2a1_D_pos Q1_D_dom). Qed.

Lemma N_D_ge : f_omega2 (f_omega2 (f 729 (f 548 38))) < snd nFIN_D + 3 + fst nFIN_D.
Proof.
  pose proof FIN_D_dom as H1.
  pose proof (f_omega2_mono _ _ a1_D_ge) as H2.
  pose proof (f_omega2_mono _ _ H2) as H3.
  lia.
Qed.

Theorem C4D_sigma_lower_bound :
  exists c N, c0_D -[ tm ]->* c /\ halted tm c /\ ones c N /\
    f_omega2 (f_omega2 (f 729 (f 548 38))) < N.
Proof.
  destruct C4D_score_exact as [c [H1 [H2 H3]]].
  exists c, (snd nFIN_D + 3 + fst nFIN_D).
  split; [exact H1 |]. split; [exact H2 |]. split; [exact H3 |].
  exact N_D_ge.
Qed.

(** ** Section 5: Strict monotonicity of Zs and Rnd, and C4@D strictly beats C4@A in score *)

Definition le2 (x y : nat * nat) : Prop := fst x <= fst y /\ snd x <= snd y.

Lemma W_mono2 : forall j1 j2 b1 b2, j1 <= j2 -> b1 <= b2 -> W j1 b1 <= W j2 b2.
Proof.
  intros j1 j2 b1 b2 Hj Hb.
  pose proof (W_level_mono (j2 - j1) j1 b1) as H1.
  replace (j2 - j1 + j1) with j2 in H1 by lia.
  pose proof (W_mono j2 b1 b2 Hb) as H2. lia.
Qed.

Lemma Zs_mono : forall x y, 1 <= fst x -> le2 x y -> le2 (Zs x) (Zs y).
Proof.
  intros [j1 b1] [j2 b2] Hj [H1 H2]. cbn [fst snd] in *.
  unfold le2. rewrite !Zs_unfold. cbn [fst snd].
  assert (Hb : b1 / 2 <= b2 / 2) by (apply Nat.Div0.div_le_mono; lia).
  split; [lia |].
  apply W_mono2; [lia |].
  apply W_mono2; [lia | lia].
Qed.

Lemma Zs_strict : forall x, 1 <= fst x -> fst x + 1 <= fst (Zs x) /\ snd x + 1 <= snd (Zs x).
Proof.
  intros [j b] Hj. cbn [fst snd] in *.
  rewrite Zs_unfold. cbn [fst snd].
  split; [lia |].
  pose proof (W_grow (j - 1) 1) as Hg.
  pose proof (W_mono (j + b / 2) 2 (W (j - 1) 1) ltac:(lia)) as Hm.
  pose proof (W_lin9 (j + b / 2 - 1) 1 ltac:(lia)) as Hl.
  replace (j + b / 2 - 1 + 1) with (j + b / 2) in Hl by lia.
  rewrite W_1 in Hl.
  assert (Hlin : b + 1 <= 11 + 9 * (j + b / 2 - 1)) by (mods; lia).
  lia.
Qed.

Lemma iter_Zs_fst_ge1 : forall t, 1 <= fst (iter t Zs (1, 3)).
Proof.
  induction t as [| t IHt]; cbn [iter]; [cbn; lia |].
  destruct (Zs_strict _ IHt). lia.
Qed.

Lemma iter_Zs_mono : forall t1 t2, t1 <= t2 -> le2 (iter t1 Zs (1, 3)) (iter t2 Zs (1, 3)).
Proof.
  intros t1 t2 Ht.
  replace t2 with ((t2 - t1) + t1) by lia.
  rewrite iter_add.
  induction (t2 - t1) as [| d IHd]; cbn [iter].
  - split; lia.
  - destruct IHd as [H1 H2].
    pose proof (iter_Zs_fst_ge1 (d + t1)) as Hg.
    rewrite iter_add in Hg.
    destruct (Zs_strict _ Hg) as [S1 S2]. split; lia.
Qed.

Lemma iter_Zs_strict : forall t1 t2, t1 < t2 ->
  fst (iter t1 Zs (1, 3)) < fst (iter t2 Zs (1, 3)) /\
  snd (iter t1 Zs (1, 3)) < snd (iter t2 Zs (1, 3)).
Proof.
  intros t1 t2 Ht.
  pose proof (iter_Zs_mono (S t1) t2 ltac:(lia)) as [M1 M2].
  cbn [iter] in M1, M2.
  destruct (Zs_strict _ (iter_Zs_fst_ge1 t1)) as [S1 S2]. lia.
Qed.

Lemma iter_Zs_fst_2t : forall t, 1 <= t -> 2 * t + 1 <= fst (iter t Zs (1, 3)).
Proof.
  induction t as [| t IHt]; intros Ht; [lia |].
  destruct t as [| t'].
  - cbn [iter]. rewrite Zs13. cbn [fst]. lia.
  - specialize (IHt ltac:(lia)).
    set (jb := iter (S t') Zs (1, 3)) in *.
    change (iter (S (S t')) Zs (1, 3)) with (Zs jb).
    pose proof (iter_Zs_mono 1 (S t') ltac:(lia)) as [_ Hb].
    change (iter 1 Zs (1, 3)) with (Zs (1, 3)) in Hb.
    rewrite Zs13 in Hb. fold jb in Hb.
    destruct jb as [j b]. rewrite Zs_unfold. cbn [fst snd] in *. mods; lia.
Qed.

Lemma Rnd_mono : forall x y, le2 x y -> le2 (Rnd x) (Rnd y).
Proof.
  intros [p1 u1] [p2 u2] [Hp Hu]. cbn [fst snd] in *.
  unfold le2. rewrite !Rnd_unfold. cbn [fst snd].
  assert (Hd1 : p1 / 2 <= p2 / 2) by (apply Nat.Div0.div_le_mono; lia).
  assert (Hd2 : u1 / 2 <= u2 / 2) by (apply Nat.Div0.div_le_mono; lia).
  destruct (iter_Zs_mono (p1 / 2 + 1) (p2 / 2 + 1) ltac:(lia)) as [M1 M2].
  split; lia.
Qed.

Definition okR (pu : nat * nat) : Prop :=
  exists t, 1 <= t /\ t < fst pu / 2 + 1 /\ snd pu = snd (iter t Zs (1, 3)) + 2.

Lemma okR_from_Zs : forall t, 1 <= t ->
  okR (fst (iter t Zs (1, 3)), snd (iter t Zs (1, 3)) + 2).
Proof.
  intros t Ht. exists t. split; [exact Ht |].
  cbn [fst snd]. split; [| reflexivity].
  pose proof (iter_Zs_fst_2t t Ht). mods; lia.
Qed.

Lemma Rnd_okR_step : forall pu, okR pu ->
  okR (Rnd pu) /\ fst pu + 1 <= fst (Rnd pu) /\ snd pu + 1 <= snd (Rnd pu).
Proof.
  intros [p u] [t [Ht [Htp Hu]]]. cbn [fst snd] in *.
  rewrite Rnd_unfold. cbn [fst snd].
  pose proof (iter_Zs_fst_2t (p / 2 + 1) ltac:(lia)) as H2t.
  destruct (iter_Zs_strict t (p / 2 + 1) Htp) as [_ Hs].
  split.
  - exists (p / 2 + 1). split; [lia |]. cbn [fst snd].
    split; [mods; lia | reflexivity].
  - split; [mods; lia | lia].
Qed.

Lemma iter_Rnd_okR : forall k pu, okR pu ->
  okR (iter k Rnd pu) /\ fst pu + k <= fst (iter k Rnd pu) /\ snd pu + k <= snd (iter k Rnd pu).
Proof.
  induction k as [| k IHk]; intros pu Hok; cbn [iter].
  - split; [exact Hok | lia].
  - destruct (IHk pu Hok) as [H1 [H2 H3]].
    destruct (Rnd_okR_step _ H1) as [H4 [H5 H6]].
    split; [exact H4 | lia].
Qed.

Lemma iter_Rnd_mono : forall a1 a2 x1 x2,
  a1 <= a2 -> okR x2 -> le2 x1 x2 ->
  le2 (iter a1 Rnd x1) (iter a2 Rnd x2).
Proof.
  intros a1 a2 x1 x2 Ha Hok Hle.
  assert (H1 : le2 (iter a1 Rnd x1) (iter a1 Rnd x2)).
  { clear Ha Hok a2. induction a1 as [| a1 IHa]; cbn [iter]; [exact Hle |].
    apply Rnd_mono. exact IHa. }
  replace a2 with ((a2 - a1) + a1) by lia.
  rewrite iter_add.
  destruct (iter_Rnd_okR a1 x2 Hok) as [Hok' _].
  destruct (iter_Rnd_okR (a2 - a1) _ Hok') as [_ [G1 G2]].
  destruct H1 as [L1 L2]. split; lia.
Qed.

Lemma iter_Rnd_mono_plus2 : forall a1 a2 x1 x2,
  a1 + 2 <= a2 -> okR x2 -> le2 x1 x2 ->
  le2 (Rnd (Rnd (iter a1 Rnd x1))) (iter a2 Rnd x2).
Proof.
  intros a1 a2 x1 x2 Ha Hok Hle.
  change (Rnd (Rnd (iter a1 Rnd x1))) with (iter (2 + a1) Rnd x1).
  apply iter_Rnd_mono; [lia | exact Hok | exact Hle].
Qed.

Lemma na1_A_lt_D : na1 + 2 <= na1_D.
Proof.
  pose proof W5_le_W548 as H1.
  rewrite <- W5_eq in H1.
  pose proof (W_grow 729 (W 548 38)) as H2.
  generalize (W 5 (W 2 4)) (W 548 38) (W 729 (W 548 38)) H1 H2.
  intros a b c Hab Hbc. mods; lia.
Qed.

Lemma snd_pair : forall a b : nat, snd (a, b) = b.
Proof. reflexivity. Qed.

Lemma nT3_A_le_D : le2 (fst nT3, snd nT3 + 2) (fst nT3_D, snd nT3_D + 2).
Proof.
  destruct (iter_Zs_mono 3 365 ltac:(lia)) as [H1 H2].
  split; [rewrite !fst_pair; exact H1 | rewrite !snd_pair; lia].
Qed.

Lemma nQ1_A_le_D : le2 (Rnd (Rnd nQ1)) nQ1_D.
Proof.
  exact (iter_Rnd_mono_plus2 na1 na1_D
           (fst nT3, snd nT3 + 2) (fst nT3_D, snd nT3_D + 2)
           na1_A_lt_D (okR_from_Zs 365 ltac:(lia)) nT3_A_le_D).
Qed.

Lemma nQ1_okR : okR nQ1.
Proof.
  destruct (iter_Rnd_okR na1 (fst nT3, snd nT3 + 2) (okR_from_Zs 3 ltac:(lia))) as [H _].
  exact H.
Qed.

Lemma fst_nQ1_lt_D : fst nQ1 + 2 <= fst nQ1_D /\ snd nQ1 + 2 <= snd nQ1_D.
Proof.
  destruct (Rnd_okR_step nQ1 nQ1_okR) as [Hok1 [A1 A2]].
  destruct (Rnd_okR_step (Rnd nQ1) Hok1) as [_ [B1 B2]].
  destruct nQ1_A_le_D as [C1 C2]. lia.
Qed.

Lemma M1_k_lt : fst nQ1 / 2 + 1 < fst nQ1_D / 2 + 1.
Proof.
  destruct fst_nQ1_lt_D as [H _].
  generalize (fst nQ1) (fst nQ1_D) H. intros a b Hab. mods; lia.
Qed.

Lemma Zs_snd_4x : forall x, 1 <= fst x -> 3 <= snd x -> 4 * snd x + 16 <= snd (Zs x).
Proof.
  intros [j b] Hj Hb. cbn [fst snd] in *.
  rewrite Zs_unfold. cbn [fst snd].
  pose proof (W_grow (j - 1) 1) as Hg.
  pose proof (W_mono (j + b / 2) 2 (W (j - 1) 1) ltac:(lia)) as Hm.
  pose proof (W_lin9 (j + b / 2 - 1) 1 ltac:(lia)) as Hl.
  replace (j + b / 2 - 1 + 1) with (j + b / 2) in Hl by lia.
  rewrite W_1 in Hl.
  destruct (Nat.le_gt_cases 30 b) as [Hbig | Hsmall].
  - assert (Hlin : 4 * b + 16 <= 11 + 9 * (j + b / 2 - 1)) by (mods; lia). lia.
  - assert (Hge2 : 2 <= j + b / 2) by (mods; lia).
    pose proof (W_level_mono (j + b / 2 - 2) 2 (W (j - 1) 1)) as Hlv2.
    replace (j + b / 2 - 2 + 2) with (j + b / 2) in Hlv2 by lia.
    pose proof (W_mono 2 4 (W (j - 1) 1) ltac:(lia)) as Hm2.
    rewrite W24 in Hm2. lia.
Qed.

Lemma iter_Zs_snd_ge3 : forall t, 3 <= snd (iter t Zs (1, 3)).
Proof.
  intros t. pose proof (iter_Zs_mono 0 t ltac:(lia)) as [_ H]. cbn in H. exact H.
Qed.

Lemma iter_Zs_snd_4x : forall k1 k2, k1 < k2 ->
  fst (iter k1 Zs (1, 3)) < fst (iter k2 Zs (1, 3)) /\
  4 * snd (iter k1 Zs (1, 3)) + 16 <= snd (iter k2 Zs (1, 3)).
Proof.
  intros k1 k2 Hk.
  destruct (iter_Zs_strict k1 k2 Hk) as [Hf _].
  split; [exact Hf |].
  pose proof (iter_Zs_mono (S k1) k2 ltac:(lia)) as [_ Hm].
  cbn [iter] in Hm.
  pose proof (Zs_snd_4x _ (iter_Zs_fst_ge1 k1) (iter_Zs_snd_ge3 k1)) as H4.
  lia.
Qed.

Lemma nM1_A_lt_D : fst nM1 < fst nM1_D /\ 4 * snd nM1 + 16 <= snd nM1_D.
Proof. exact (iter_Zs_snd_4x _ _ M1_k_lt). Qed.

Lemma nc2_A_lt_D : nc2 + 2 <= nc2_D.
Proof.
  destruct nM1_A_lt_D as [_ H].
  generalize (snd nM1) (snd nM1_D) H. intros a b Hab. mods; lia.
Qed.

Lemma ns2_A_le_D : ns2 <= ns2_D.
Proof.
  destruct nM1_A_lt_D as [H1 _].
  destruct fst_nQ1_lt_D as [_ H2].
  generalize (fst nM1) (fst nM1_D) (snd nQ1) (snd nQ1_D) H1 H2.
  intros a b c d H1' H2'. mods; lia.
Qed.

Lemma nT4_A_le_D : le2 (fst nT4, snd nT4 + 2) (fst nT4_D, snd nT4_D + 2).
Proof.
  destruct (iter_Zs_mono _ _ ns2_A_le_D) as [H1 H2].
  split; [rewrite !fst_pair; exact H1 | rewrite !snd_pair; lia].
Qed.

Lemma ns2_pos_gen : forall k u, 1 <= k -> 1 <= (fst (iter k Zs (1, 3)) + u / 2 + 1) / 2.
Proof.
  intros k u Hk. pose proof (iter_Zs_fst_2t k Hk). mods; lia.
Qed.

Lemma ns2_D_pos : 1 <= ns2_D.
Proof. exact (ns2_pos_gen (fst nQ1_D / 2 + 1) (snd nQ1_D) ltac:(lia)). Qed.

Lemma ns2_A_pos : 1 <= ns2.
Proof. exact (ns2_pos_gen (fst nQ1 / 2 + 1) (snd nQ1) ltac:(lia)). Qed.

Lemma nFIN_A_le_D_plus2 : le2 (Rnd (Rnd nFIN)) nFIN_D.
Proof.
  exact (iter_Rnd_mono_plus2 nc2 nc2_D
           (fst nT4, snd nT4 + 2) (fst nT4_D, snd nT4_D + 2)
           nc2_A_lt_D (okR_from_Zs ns2_D ns2_D_pos) nT4_A_le_D).
Qed.

Lemma nFIN_okR : okR nFIN.
Proof.
  destruct (iter_Rnd_okR nc2 (fst nT4, snd nT4 + 2) (okR_from_Zs ns2 ns2_A_pos)) as [H _].
  exact H.
Qed.

Lemma score_A_lt_D : snd nFIN + 3 + fst nFIN < snd nFIN_D + 3 + fst nFIN_D.
Proof.
  destruct (Rnd_okR_step nFIN nFIN_okR) as [Hok1 [A1 A2]].
  destruct (Rnd_okR_step (Rnd nFIN) Hok1) as [_ [B1 B2]].
  destruct nFIN_A_le_D_plus2 as [C1 C2]. lia.
Qed.

Theorem C4D_beats_C4A_score :
  exists NA ND,
    (exists cA, c0 -[ tm ]->* cA /\ halted tm cA /\ ones cA NA) /\
    (exists cD, c0_D -[ tm ]->* cD /\ halted tm cD /\ ones cD ND) /\
    NA < ND.
Proof.
  exists (snd nFIN + 3 + fst nFIN), (snd nFIN_D + 3 + fst nFIN_D).
  split; [exact score_exact |].
  split; [exact C4D_score_exact |].
  exact score_A_lt_D.
Qed.

Theorem C4D_TNF_beats_C4A_score :
  exists NA ND,
    (exists cA, c0 -[ tm ]->* cA /\ halted tm cA /\ ones cA NA) /\
    (exists cD, c0 -[ tm_TNF ]->* cD /\ halted tm_TNF cD /\ ones cD ND) /\
    NA < ND.
Proof.
  exists (snd nFIN + 3 + fst nFIN), (snd nFIN_D + 3 + fst nFIN_D).
  split; [exact score_exact |].
  split; [exact C4D_TNF_score_exact |].
  exact score_A_lt_D.
Qed.

(** ** Section 6: Step-count comparison — C4@D strictly beats C4@A in steps *)

(** Part 6A: Lower bound on steps of any TM run from blank tape: ones <= steps. *)

Lemma count1_cons : forall x xs, count1 (x :: xs) = sym_val x + count1 xs.
Proof. reflexivity. Qed.

Lemma ones_step_exists : forall (M : TM) c c' N,
  c -[ M ]-> c' -> ones c N -> exists N', ones c' N' /\ N' <= N + 1.
Proof.
  intros M c c' N Hstep [q [L [R [s [Heq HN]]]]]. subst c.
  inversion Hstep; subst; unfold move_left, move_right.
  - destruct L as [| lh lt]; cbn [Str_app hd tl].
    + exists (count1 (@nil Sym) + sym_val S0 + count1 (s' :: R)).
      split; [exists q', (@nil Sym), (s' :: R), S0; split; reflexivity |].
      destruct s, s'; cbn [count1 sym_val] in *; lia.
    + exists (count1 lt + sym_val lh + count1 (s' :: R)).
      split; [exists q', lt, (s' :: R), lh; split; reflexivity |].
      destruct s, s'; cbn [count1 sym_val] in *; lia.
  - destruct R as [| rh rt]; cbn [Str_app hd tl].
    + exists (count1 (s' :: L) + sym_val S0 + count1 (@nil Sym)).
      split; [exists q', (s' :: L), (@nil Sym), S0; split; reflexivity |].
      destruct s, s'; cbn [count1 sym_val] in *; lia.
    + exists (count1 (s' :: L) + sym_val rh + count1 rt).
      split; [exists q', (s' :: L), rt, rh; split; reflexivity |].
      destruct s, s'; cbn [count1 sym_val] in *; lia.
Qed.

Lemma count1_str_nil : forall ys, ys *> const S0 = const S0 -> count1 ys = 0.
Proof.
  induction ys as [| y ys IHys]; intros HeqS; [reflexivity |].
  cbn [Str_app] in HeqS. rewrite const_unfold in HeqS at 2.
  inversion HeqS as [[Hy Htl]]. subst y.
  cbn [count1 sym_val]. apply IHys. exact Htl.
Qed.

Lemma count1_str_eq : forall xs ys, xs *> const S0 = ys *> const S0 -> count1 xs = count1 ys.
Proof.
  induction xs as [| x xs IHxs]; intros [| y ys] HeqS.
  - reflexivity.
  - symmetry. apply count1_str_nil. symmetry. exact HeqS.
  - apply count1_str_nil. exact HeqS.
  - cbn [Str_app] in HeqS. inversion HeqS as [[Hxy Htl]]. subst y.
    cbn [count1]. f_equal. apply IHxs. exact Htl.
Qed.

Lemma ones_unique : forall c N1 N2, ones c N1 -> ones c N2 -> N1 = N2.
Proof.
  intros c N1 N2 [q1 [L1 [R1 [s1 [E1 HN1]]]]] [q2 [L2 [R2 [s2 [E2 HN2]]]]].
  rewrite E1 in E2. inversion E2 as [[Hq HL Hs HR]]. subst.
  rewrite (count1_str_eq L1 L2 HL), (count1_str_eq R1 R2 HR). reflexivity.
Qed.

Lemma ones_multistep_le : forall (M : TM) n c c' N N',
  c -[ M ]->> n / c' -> ones c N -> ones c' N' -> N' <= N + n.
Proof.
  intros M n. induction n as [| n IHn]; intros c c' N N' Hrun H1 H2.
  - inversion Hrun; subst. pose proof (ones_unique c' N N' H1 H2). lia.
  - inversion Hrun as [| ? ? cm ? Hst Hrest]; subst.
    destruct (ones_step_exists M c cm N Hst H1) as [Nm [Hm Hle]].
    specialize (IHn cm c' Nm N' Hrest Hm H2). lia.
Qed.

Lemma ones_tape0 : forall q, ones (q;; tape0) 0.
Proof.
  intros q. exists q, (@nil Sym), (@nil Sym), S0. split; reflexivity.
Qed.

Lemma halts_in_unique : forall (M : TM) c n1 n2,
  halts_in M c n1 -> halts_in M c n2 -> n1 = n2.
Proof.
  intros M c n1 n2 H1 H2.
  destruct (Nat.lt_trichotomy n1 n2) as [Hlt | [Heq | Hgt]].
  - destruct H2 as [ch2 [Hrun2 _]].
    exfalso. exact (exceeds_halt M c ch2 n2 n1 H1 Hlt Hrun2).
  - exact Heq.
  - destruct H1 as [ch1 [Hrun1 _]].
    exfalso. exact (exceeds_halt M c ch1 n1 n2 H2 Hgt Hrun1).
Qed.

Lemma C4D_steps_ge_score : forall nD, halts_in tm c0_D nD ->
  snd nFIN_D + 3 + fst nFIN_D <= nD.
Proof.
  intros nD HnD.
  destruct C4D_score_exact as [c [Hrun [Hhalt Hones]]].
  destruct (with_counter Hrun) as [m Hm].
  assert (HmD : halts_in tm c0_D m) by (exists c; split; assumption).
  pose proof (halts_in_unique tm c0_D m nD HmD HnD) as Heq. subst m.
  pose proof (ones_multistep_le tm nD c0_D c 0 _ Hm (ones_tape0 D) Hones). lia.
Qed.

(** Part 6B: Elementary polynomial upper bound on the step count of C4@A. *)

Local Open Scope sym_scope.

Definition bstep (c c' : Q * tape) (B : nat) : Prop :=
  exists n, c -[ tm ]->> n / c' /\ (n <= B)%nat.

Lemma bstep_refl' : forall c c' B, c = c' -> bstep c c' B.
Proof. intros c c' B E. subst. exists 0%nat. split; [constructor | lia]. Qed.

Lemma bstep_trans : forall c c' c'' B1 B2,
  bstep c c' B1 -> bstep c' c'' B2 -> bstep c c'' (B1 + B2)%nat.
Proof.
  intros c c' c'' B1 B2 [n1 [H1 L1]] [n2 [H2 L2]].
  exists (n1 + n2)%nat. split; [eapply multistep_trans; eassumption | lia].
Qed.

Lemma bstep_weaken : forall c c' B1 B2, (B1 <= B2)%nat -> bstep c c' B1 -> bstep c c' B2.
Proof. intros c c' B1 B2 H [n [Hn Ln]]. exists n. split; [exact Hn | lia]. Qed.

Lemma multistep_refl' : forall c c', c = c' -> c -[ tm ]->> 0%nat / c'.
Proof. intros c c' E. subst. constructor. Qed.

Ltac mstep := eapply multistep_S; [prove_step | simpl_tape].
Ltac mfinish := apply multistep_refl'; norm_nat; align_tape; try reflexivity; lia_refl.
Ltac mexec := repeat (try solve [mfinish]; mstep).
Ltac mfollow H := eapply multistep_trans; [eapply H |].

Lemma cr_GR_1_1_m : forall n l r, l {{G}}> [1]^^n *> r -[ tm ]->> n / [1]^^n *> l {{G}}> r.
Proof.
  induction n as [| n IHn]; intros l r; cbn [lpow app Str_app].
  - mfinish.
  - mstep. change (1 >> [1]^^n *> l) with ([1] *> [1]^^n *> l). rewrite <- lpow_shift'. apply IHn.
Qed.

Lemma cr_IL_1_1_m : forall n l r, [1]^^n *> l <{{I}} r -[ tm ]->> n / l <{{I}} [1]^^n *> r.
Proof.
  induction n as [| n IHn]; intros l r; cbn [lpow app Str_app].
  - mfinish.
  - mstep. change (1 >> [1]^^n *> r) with ([1] *> [1]^^n *> r). rewrite <- lpow_shift'. apply IHn.
Qed.

Lemma cr_EL_1_1_m : forall n l r, [1]^^n *> l <{{E}} r -[ tm ]->> n / l <{{E}} [1]^^n *> r.
Proof.
  induction n as [| n IHn]; intros l r; cbn [lpow app Str_app].
  - mfinish.
  - mstep. change (1 >> [1]^^n *> r) with ([1] *> [1]^^n *> r). rewrite <- lpow_shift'. apply IHn.
Qed.

Lemma cr_EL_01_01_m : forall n l r, [0; 1]^^n *> l <{{E}} r -[ tm ]->> (2 * n)%nat / l <{{E}} [0; 1]^^n *> r.
Proof.
  induction n as [| n IHn]; intros l r; cbn [lpow app Str_app].
  - mfinish.
  - replace (2 * S n)%nat with (S (S (2 * n)))%nat by lia.
    mstep. mstep. change (0 >> 1 >> [0; 1]^^n *> r) with ([0; 1] *> [0; 1]^^n *> r).
    rewrite <- lpow_shift'. apply IHn.
Qed.

Lemma cr_BL_11_10_m : forall n l r, [1; 1]^^n *> l <{{B}} r -[ tm ]->> (2 * n)%nat / l <{{B}} [1; 0]^^n *> r.
Proof.
  induction n as [| n IHn]; intros l r; cbn [lpow app Str_app].
  - mfinish.
  - replace (2 * S n)%nat with (S (S (2 * n)))%nat by lia.
    mstep. mstep. change (1 >> 0 >> [1; 0]^^n *> r) with ([1; 0] *> [1; 0]^^n *> r).
    rewrite <- lpow_shift'. apply IHn.
Qed.

Lemma cr_DL_11_01_m : forall n l r, [1; 1]^^n *> l <{{D}} r -[ tm ]->> (2 * n)%nat / l <{{D}} [0; 1]^^n *> r.
Proof.
  induction n as [| n IHn]; intros l r; cbn [lpow app Str_app].
  - mfinish.
  - replace (2 * S n)%nat with (S (S (2 * n)))%nat by lia.
    mstep. mstep. change (0 >> 1 >> [0; 1]^^n *> r) with ([0; 1] *> [0; 1]^^n *> r).
    rewrite <- lpow_shift'. apply IHn.
Qed.

Lemma CA_SH_b : forall j b z, bstep (Ca j b (1 >> 0 >> z)) (Ca (S j) b z) (2 * b + 20)%nat.
Proof.
  intros j b z. unfold Ca.
  eexists; split.
  - mexec. mfollow cr_IL_1_1_m. align_tape. mexec. mfollow cr_GR_1_1_m. mfinish.
  - lia.
Qed.

Lemma CA_SH_iter_b : forall k j b z,
  bstep (Ca j b ([1; 0]^^k *> z)) (Ca (j + k) b z) (k * (2 * b + 20))%nat.
Proof.
  induction k as [| k IHk]; intros j b z; cbn [lpow app Str_app].
  - apply bstep_refl'. f_equal. lia.
  - replace (j + S k)%nat with (S j + k)%nat by lia.
    eapply bstep_weaken; [| eapply bstep_trans; [apply CA_SH_b | apply (IHk (S j) b z)]].
    lia.
Qed.

Lemma CA_EXIT_b : forall j b z, bstep (Ca j b (0 >> z)) (Y j (b + 2) z) 20%nat.
Proof.
  intros j b z. unfold Ca, Y.
  eexists; split; [mexec; mfinish | lia].
Qed.

Lemma CA_CH_b : forall j b y, bstep (Ca j b (1 >> 1 >> y)) (Ch j b (1 >> y)) (b + 20)%nat.
Proof.
  intros j b y. unfold Ca, Ch.
  eexists; split; [mexec; mfollow cr_EL_1_1_m; mfinish | lia].
Qed.

Lemma CH_0_b : forall b z, bstep (Ch 0 b z) (Ca 0 (b + 3) z) (b + 20)%nat.
Proof.
  intros b z. unfold Ch, Ca. simpl lpow.
  eexists; split; [mexec; mfollow cr_GR_1_1_m; mfinish | lia].
Qed.

Lemma CH_S_aux_b : forall j b z,
  bstep (Ch (S j) b z) (Ca 0 2 ([1; 0]^^j *> blk (S b) z)) (2 * j + 30)%nat.
Proof.
  intros j b z. unfold Ch, Ca, blk.
  eexists; split.
  - mexec. mfollow cr_EL_01_01_m. align_tape. mexec; mfinish.
  - lia.
Qed.

Lemma CH_S_b : forall j b z,
  bstep (Ch (S j) b z) (Ca j 2 (blk (S b) z)) (26 * j + 30)%nat.
Proof.
  intros j b z.
  eapply bstep_weaken; [| eapply bstep_trans; [apply CH_S_aux_b | apply (CA_SH_iter_b j 0 2 (blk (S b) z))]].
  lia.
Qed.

Lemma pow2_le_W : forall j b, (2 ^ j <= W j b)%nat.
Proof.
  intros [| [| j]] b.
  - rewrite W_0. simpl. lia.
  - rewrite W_1. simpl. lia.
  - destruct (W_bound_all j) as [_ Hx].
    pose proof (W_mono (S (S j)) 0 b ltac:(lia)) as Hm.
    rewrite W_S_0 in Hm.
    assert (Ep : (2 ^ S (S j) = 2 ^ (j + 2))%nat) by (f_equal; lia).
    rewrite Ep. nia.
Qed.

Lemma CH_CA_b_pow2 : forall j b z,
  bstep (Ch j b z) (Ca j (W j b) z) (100 * 2 ^ j * W j b * W j b)%nat.
Proof.
  induction j as [| j IHj].
  - intros b z. eapply bstep_weaken; [| apply CH_0_b].
    rewrite W_0. simpl (2 ^ 0). nia.
  - destruct j as [| j'].
    + (* j = 1 *)
      assert (Hblk0 : forall a x z,
        bstep (Ca 0 x (blk a z)) (Ca 1 (iter a (W 0) x) z) ((a + 1) * (2 * (x + 3 * a) + 40))%nat).
      { induction a as [| a IHa]; intros x z.
        - cbn [iter]. eapply bstep_weaken; [| apply CA_SH_b]. lia.
        - rewrite iter_S', W_0.
          eapply bstep_weaken; [|
            eapply bstep_trans; [apply (CA_CH_b 0 x ([1]^^a *> 0 >> z)) |
            eapply bstep_trans; [apply (CH_0_b x (blk a z)) |
            apply (IHa (x + 3) z)]]].
          nia. }
      intros b z.
      eapply bstep_weaken; [|
        rewrite W_S;
        eapply bstep_trans; [apply CH_S_b | apply (Hblk0 (S b) 2 z)]].
      rewrite W_1. simpl (2 ^ 1). nia.
    + (* S (S j'): inner level is S j' >= 1, so W (S j') x >= 3*x + 5 *)
      set (k := S j') in *.
      assert (Hgrow3 : forall x, (3 * x + 5 <= W k x)%nat).
      { intros x. pose proof (W_level_mono j' 1 x) as Hlv.
        replace (j' + 1)%nat with k in Hlv by lia.
        rewrite W_1 in Hlv. exact Hlv. }
      assert (Hblk : forall a x z, (2 <= x)%nat ->
        exists n, Ca k x (blk a z) -[ tm ]->> n / Ca (S k) (iter a (W k) x) z /\
          (n + 150 * 2 ^ k * x * x <= 150 * 2 ^ k * iter a (W k) x * iter a (W k) x + 2 * x + 20)%nat).
      { induction a as [| a IHa]; intros x z Hx.
        - cbn [iter]. destruct (CA_SH_b k x z) as [n [Hn Ln]].
          exists n. split; [exact Hn | lia].
        - rewrite iter_S'.
          destruct (CA_CH_b k x ([1]^^a *> 0 >> z)) as [n1 [H1 L1]].
          destruct (IHj x (blk a z)) as [n2 [H2 L2]].
          pose proof (Hgrow3 x) as Hg3.
          destruct (IHa (W k x) z ltac:(lia)) as [n3 [H3 L3]].
          exists (n1 + n2 + n3)%nat. split.
          + eapply multistep_trans; [eapply multistep_trans; [exact H1 | exact H2] | exact H3].
          + set (P := (2 ^ k)%nat) in *.
            assert (HP : (2 <= P)%nat).
            { unfold P, k. replace (S j') with (j' + 1)%nat by lia. pose proof (pow2_ge j'). lia. }
            set (x1 := W k x) in *.
            set (Y := iter a (W k) x1) in *.
            assert (Hsq : (9 * x * x + 30 * x + 25 <= x1 * x1)%nat) by nia.
            assert (Hlin : (x1 <= x1 * x1)%nat) by nia.
            nia. }
      intros b z.
      destruct (CH_S_b k b z) as [n1 [H1 L1]].
      destruct (Hblk (S b) 2 z ltac:(lia)) as [n2 [H2 L2]].
      exists (n1 + n2)%nat. split.
      * rewrite W_S. eapply multistep_trans; [exact H1 | exact H2].
      * rewrite W_S.
        set (Y := iter (S b) (W k) 2) in *.
        assert (HY : (11 <= Y)%nat).
        { unfold Y. cbn [iter]. pose proof (Hgrow3 2).
          pose proof (iter_lin3 (W k) (W_grow k) b 2).
          pose proof (Hgrow3 (iter b (W k) 2)). lia. }
        assert (HkP : (k <= 2 ^ k)%nat).
        { unfold k. replace (S j') with (j' + 1)%nat by lia. pose proof (pow2_ge j'). lia. }
        replace (2 ^ S k)%nat with (2 * 2 ^ k)%nat by (rewrite Nat.pow_succ_r'; lia).
        set (P := (2 ^ k)%nat) in *.
        nia.
Qed.

Lemma CH_CA_b : forall j b z,
  bstep (Ch j b z) (Ca j (W j b) z) (100 * W j b * W j b * W j b)%nat.
Proof.
  intros j b z.
  eapply bstep_weaken; [| apply CH_CA_b_pow2].
  pose proof (pow2_le_W j b). nia.
Qed.

Lemma STOCK_b : forall p m S,
  bstep (X p (2 * m + 1) ([1; 0]^^2 *> S)) (V p 0 ([1; 0]^^m *> 0 >> 0 >> S)) (2 * m + 30)%nat.
Proof.
  intros p m S. unfold X, Y, V. rewrite lpow_odd.
  eexists; split.
  - mexec. mfollow cr_BL_11_10_m. mfinish.
  - lia.
Qed.

Lemma CONV_b : forall p k y, bstep (V (S p) k y) (V p (S k) y) 20%nat.
Proof.
  intros p k y. unfold V. cbn [lpow app Str_app].
  eexists; split; [mexec | lia].
Qed.

Lemma CONV_iter_b : forall p k y, bstep (V p k y) (V 0 (p + k) y) (20 * p)%nat.
Proof.
  induction p as [| p IHp]; intros k y.
  - apply bstep_refl'. reflexivity.
  - replace (S p + k)%nat with (p + S k)%nat by lia.
    eapply bstep_weaken; [| eapply bstep_trans; [apply CONV_b | apply (IHp (S k) y)]].
    lia.
Qed.

Lemma RESTART_b : forall k y, bstep (V 0 k y) (Z 1 3 (2 * k + 1) y) 40%nat.
Proof.
  intros k y. unfold V, Z, Y. rewrite lpow_odd. cbn [lpow app Str_app].
  eexists; split; [mexec | lia].
Qed.

Lemma ZCORE_aux_b : forall j m z,
  bstep (Y (S j) (2 * m + 3) (0 >> 0 >> 0 >> z)) (Ch j 1 ([1; 0]^^(S m) *> 1 >> 1 >> 0 >> z)) (2 * m + 30)%nat.
Proof.
  intros j m z. unfold Y, Ch.
  replace (2 * m + 3)%nat with (2 * S m + 1)%nat by lia. rewrite lpow_odd.
  eexists; split.
  - mexec. mfollow cr_DL_11_01_m. mexec; mfinish.
  - lia.
Qed.

Lemma mul_le_3 : forall a b, (a <= b -> a * a * a <= b * b * b)%nat.
Proof. intros a b H. assert (a * a <= b * b)%nat by nia. nia. Qed.

Lemma pow3_le : forall a b, (a <= b -> a ^ 3 <= b ^ 3)%nat.
Proof. intros a b H. simpl. assert (a * a <= b * b)%nat by nia. nia. Qed.

Lemma pow4_le : forall a b, (a <= b -> a ^ 4 <= b ^ 4)%nat.
Proof.
  intros a b H. assert (H3 : (a ^ 3 <= b ^ 3)%nat) by (apply pow3_le; exact H).
  change (a ^ 4)%nat with (a * a ^ 3)%nat.
  change (b ^ 4)%nat with (b * b ^ 3)%nat. nia.
Qed.

Lemma pow5_le : forall a b, (a <= b -> a ^ 5 <= b ^ 5)%nat.
Proof.
  intros a b H. assert (H4 : (a ^ 4 <= b ^ 4)%nat) by (apply pow4_le; exact H).
  change (a ^ 5)%nat with (a * a ^ 4)%nat.
  change (b ^ 5)%nat with (b * b ^ 4)%nat. nia.
Qed.

Lemma ZCORE_b : forall j m z,
  bstep (Y (S j) (2 * m + 3) (0 >> 0 >> 0 >> z))
        (Ca (j + m + 2) (W (j + m + 1) (W j 1)) z)
        (250 * W (j + m + 1) (W j 1) * W (j + m + 1) (W j 1) * W (j + m + 1) (W j 1))%nat.
Proof.
  intros j m z.
  replace (j + m + 2)%nat with (S (j + S m)) by lia.
  replace (j + m + 1)%nat with (j + S m)%nat by lia.
  eapply bstep_weaken; [|
    eapply bstep_trans; [apply ZCORE_aux_b |
    eapply bstep_trans; [apply CH_CA_b |
    eapply bstep_trans; [apply (CA_SH_iter_b (S m) j (W j 1) (1 >> 1 >> 0 >> z)) |
    eapply bstep_trans; [apply CA_CH_b |
    eapply bstep_trans; [apply CH_CA_b |
    apply CA_SH_b]]]]]].
  set (w := W j 1) in *.
  set (B := W (j + S m) w) in *.
  assert (Hw : (4 <= w)%nat) by (unfold w; pose proof (W_grow j 1); lia).
  assert (HwB : (w + 3 <= B)%nat) by (unfold B; pose proof (W_grow (j + S m) w); lia).
  assert (HmB : (S m <= B)%nat).
  { pose proof (pow2_le_W (j + S m) w) as Hp.
    pose proof (pow2_ge (j + m)) as Hpg.
    replace (j + m + 1)%nat with (j + S m)%nat in Hpg by lia.
    unfold B. lia. }
  pose proof (mul_le_3 w B ltac:(lia)) as Hw3.
  assert (Hmw : (S m * (2 * w + 20) <= 10 * B * B)%nat) by nia.
  assert (HB2 : (B * B <= B * B * B)%nat) by nia.
  assert (HB1 : (B <= B * B * B)%nat) by nia.
  nia.
Qed.

Lemma ZSTEP_b : forall j b k y, (1 <= j)%nat -> (b mod 2 = 1)%nat ->
  bstep (Z j b (4 + k) y) (Z (fst (Zs (j, b))) (snd (Zs (j, b))) k y)
        (260 * snd (Zs (j, b)) * snd (Zs (j, b)) * snd (Zs (j, b)))%nat.
Proof.
  intros j b k y Hj Hb. destruct j as [| j]; [lia |].
  rewrite Zs_unfold. cbn [fst snd].
  assert (Hb2 : b = (2 * (b / 2) + 1)%nat) by (mods; lia).
  set (m := (b / 2)%nat) in *. clearbody m. subst b.
  replace (S j - 1)%nat with j by lia.
  replace (S j + m + 1)%nat with (j + m + 2)%nat by lia.
  replace (S j + m)%nat with (j + m + 1)%nat by lia.
  unfold Z. replace (2 * m + 1 + 2)%nat with (2 * m + 3)%nat by lia.
  cbn [lpow app Str_app Nat.add].
  eapply bstep_weaken; [| eapply bstep_trans; [apply ZCORE_b | unfold Y; apply CA_EXIT_b]].
  pose proof (W_grow (j + m + 1) (W j 1)). nia.
Qed.

Lemma ZEND_b : forall j b m w, (1 <= j)%nat -> (b mod 2 = 1)%nat ->
  bstep (Z j b 3 ([1; 0]^^m *> 0 >> w))
        (Y (fst (Zs (j, b)) + m) (snd (Zs (j, b)) + 2) w)
        (300 * (fst (Zs (j, b)) + m + snd (Zs (j, b)) + 2) ^ 3)%nat.
Proof.
  intros j b m w Hj Hb. destruct j as [| j]; [lia |].
  rewrite Zs_unfold. cbn [fst snd].
  assert (Hb2 : b = (2 * (b / 2) + 1)%nat) by (mods; lia).
  set (n := (b / 2)%nat) in *. clearbody n. subst b.
  replace (S j - 1)%nat with j by lia.
  replace (S j + n + 1 + m)%nat with (j + n + 2 + m)%nat by lia.
  replace (S j + n)%nat with (j + n + 1)%nat by lia.
  unfold Z. replace (2 * n + 1 + 2)%nat with (2 * n + 3)%nat by lia.
  cbn [lpow app Str_app].
  eapply bstep_weaken; [|
    eapply bstep_trans; [apply ZCORE_b |
    eapply bstep_trans; [apply (CA_SH_iter_b m (j + n + 2) (W (j + n + 1) (W j 1)) (0 >> w)) |
    unfold Y; apply CA_EXIT_b]]].
  set (B := W (j + n + 1) (W j 1)) in *.
  set (S_ := (j + n + 2 + m + B + 2)%nat) in *.
  assert (HB : (4 <= B)%nat) by (unfold B; pose proof (W_grow j 1); pose proof (W_grow (j + n + 1) (W j 1)); lia).
  assert (HBS : (B <= S_)%nat) by (unfold S_; lia).
  assert (HmS : (m <= S_)%nat) by (unfold S_; lia).
  assert (HB3 : (B * B * B <= S_ ^ 3)%nat) by (pose proof (pow3_le B S_ HBS); simpl in *; nia).
  assert (H2S : (S_ * S_ <= S_ ^ 3)%nat) by (simpl (S_ ^ 3); nia).
  assert (H1S : (S_ <= S_ ^ 3)%nat) by (simpl (S_ ^ 3); nia).
  assert (HmB : (m * (2 * B + 20) <= 10 * S_ * S_)%nat) by nia.
  assert (EB3 : (250 * B * B * B = 250 * (B * B * B))%nat) by ring.
  assert (ES2 : (10 * S_ * S_ = 10 * (S_ * S_))%nat) by ring.
  lia.
Qed.

Lemma ZLOOP_b : forall t r y,
  bstep (Z 1 3 (4 * t + r) y)
        (Z (fst (iter t Zs (1, 3)%nat)) (snd (iter t Zs (1, 3)%nat)) r y)
        (260 * t * snd (iter t Zs (1, 3)%nat) ^ 3)%nat.
Proof.
  induction t as [| t IHt]; intros r y.
  - cbn [iter fst snd]. apply bstep_refl'. reflexivity.
  - replace (4 * S t + r)%nat with (4 * t + (4 + r))%nat by lia.
    destruct (iter_Zs_inv t) as [H1 H2].
    cbn [iter].
    set (jb := iter t Zs (1, 3)%nat) in *.
    destruct jb as [j b] eqn:Ejb. cbn [fst snd] in *.
    eapply bstep_weaken; [|
      eapply bstep_trans; [apply (IHt (4 + r) y) |
      apply ZSTEP_b; mods; lia]].
    destruct (Zs_strict (j, b) ltac:(cbn; mods; lia)) as [_ Hs]. cbn [snd] in Hs.
    set (B2 := snd (Zs (j, b))) in *.
    pose proof (pow3_le b B2 ltac:(lia)) as H3.
    assert (E3' : (260 * B2 * B2 * B2 = 260 * B2 ^ 3)%nat) by (simpl; ring).
    rewrite E3'. nia.
Qed.

Lemma ROUND_b : forall p u w, (p mod 2 = 1)%nat -> (u mod 2 = 1)%nat ->
  bstep (X p u (1 >> 0 >> 1 >> 0 >> w))
        (X (fst (Rnd (p, u))) (snd (Rnd (p, u))) w)
        (600 * (fst (Rnd (p, u)) + snd (Rnd (p, u))) ^ 4)%nat.
Proof.
  intros p u w Hp Hu. rewrite Rnd_unfold. cbn [fst snd].
  assert (Hu2 : u = (2 * (u / 2) + 1)%nat) by (mods; lia).
  assert (Hp2 : p = (2 * (p / 2) + 1)%nat) by (mods; lia).
  set (m := (u / 2)%nat) in *. set (t := (p / 2)%nat) in *. clearbody m t. subst u p.
  change (1 >> 0 >> 1 >> 0 >> w) with ([1; 0]^^2 *> w).
  replace (t + 1)%nat with (S t) by lia. cbn [iter].
  destruct (iter_Zs_inv t) as [H1 H2].
  pose proof (ZLOOP_b t 3 ([1; 0]^^m *> 0 >> 0 >> w)) as HZt.
  set (jb := iter t Zs (1, 3)%nat) in *.
  pose proof (iter_Zs_fst_2t (S t) ltac:(lia)) as H2t'.
  change (iter (S t) Zs (1, 3)%nat) with (Zs jb) in H2t'.
  destruct jb as [j b]. cbn [fst snd] in *.
  eapply bstep_weaken; [|
    eapply bstep_trans; [apply STOCK_b |
    eapply bstep_trans; [apply CONV_iter_b |
    eapply bstep_trans; [apply RESTART_b |
    replace (2 * (2 * t + 1 + 0) + 1)%nat with (4 * t + 3)%nat by lia;
    eapply bstep_trans; [exact HZt |
    unfold X; apply ZEND_b; mods; lia]]]]].
  destruct (Zs_strict (j, b) ltac:(cbn; mods; lia)) as [Hs1 Hs2]. cbn [fst snd] in Hs1, Hs2.
  set (J := fst (Zs (j, b))) in *. set (B := snd (Zs (j, b))) in *.
  set (S_ := (J + m + (B + 2))%nat) in *.
  assert (HtS : (t <= S_)%nat) by (unfold S_; lia).
  assert (HmS : (m <= S_)%nat) by (unfold S_; lia).
  assert (HS5 : (5 <= S_)%nat) by (unfold S_; lia).
  assert (HbS : (b <= S_)%nat) by (unfold S_; lia).
  assert (HjmS : (J + m + B + 2 = S_)%nat) by (unfold S_; lia).
  rewrite HjmS.
  pose proof (pow3_le b S_ HbS) as Hb3.
  assert (HS4 : (S_ ^ 4 = S_ * S_ ^ 3)%nat) by (simpl; ring).
  assert (HS3 : (S_ <= S_ ^ 3)%nat) by (simpl (S_ ^ 3); nia).
  assert (HS1 : (1 <= S_ ^ 3)%nat) by (simpl (S_ ^ 3); nia).
  rewrite HS4. nia.
Qed.

Lemma ROUNDS_b : forall a pu w,
  okR pu -> (fst pu mod 2 = 1)%nat -> (snd pu mod 4 = 1)%nat ->
  bstep (X (fst pu) (snd pu) ([1; 0; 1; 0]^^a *> w))
        (X (fst (iter a Rnd pu)) (snd (iter a Rnd pu)) w)
        (600 * a * (fst (iter a Rnd pu) + snd (iter a Rnd pu)) ^ 4)%nat.
Proof.
  induction a as [| a IHa]; intros pu w Hok Hp Hu; cbn [iter].
  - cbn [lpow app Str_app]. apply bstep_refl'. reflexivity.
  - destruct pu as [p u]. cbn [fst snd] in *.
    destruct (iter_Rnd_inv a p u Hp Hu) as [Ha1 Ha2].
    destruct (iter_Rnd_okR a (p, u) Hok) as [Hoka _].
    destruct (Rnd_okR_step _ Hoka) as [_ [G1 G2]].
    replace ([1; 0; 1; 0]^^(S a) *> w) with ([1; 0; 1; 0]^^a *> 1 >> 0 >> 1 >> 0 >> w).
    2:{ change (1 >> 0 >> 1 >> 0 >> w) with ([1; 0; 1; 0] *> w).
        rewrite <- Str_app_assoc, lpow_shift. reflexivity. }
    pose proof (IHa (p, u) (1 >> 0 >> 1 >> 0 >> w) Hok Hp Hu) as HIHa.
    cbn [fst snd] in HIHa.
    set (pu' := iter a Rnd (p, u)) in *.
    destruct pu' as [p' u']. cbn [fst snd] in *.
    eapply bstep_weaken; [|
      eapply bstep_trans; [exact HIHa |
      apply ROUND_b; mods; lia]].
    set (S1 := (p' + u')%nat) in *.
    set (S2 := (fst (Rnd (p', u')) + snd (Rnd (p', u')))%nat) in *.
    pose proof (pow4_le S1 S2 ltac:(unfold S1, S2; lia)) as H4.
    nia.
Qed.

Lemma ROUNDS_b' : forall a p u w,
  okR (p, u) -> (p mod 2 = 1)%nat -> (u mod 4 = 1)%nat ->
  bstep (X p u ([1; 0; 1; 0]^^a *> w))
        (X (fst (iter a Rnd (p, u))) (snd (iter a Rnd (p, u))) w)
        (600 * a * (fst (iter a Rnd (p, u)) + snd (iter a Rnd (p, u))) ^ 4)%nat.
Proof. intros a p u w Hok Hp Hu. exact (ROUNDS_b a (p, u) w Hok Hp Hu). Qed.

Lemma JPH0_b : forall p m,
  bstep (Y p (2 * m + 4) (const 0)) (V p 0 ([1; 0]^^m *> 1 >> 1 >> const 0)) (2 * m + 30)%nat.
Proof.
  intros p m. unfold Y, V.
  replace (2 * m + 4)%nat with (2 * S m + 2)%nat by lia. rewrite lpow_even2.
  eexists; split.
  - mexec. mfollow cr_DL_11_01_m. mexec; mfinish.
  - lia.
Qed.

Lemma T2_b : forall p m,
  bstep (X p (2 * m + 1) (1 >> 1 >> const 0)) (V p 0 ([1; 0]^^(S m) *> 0 >> 1 >> const 0)) (2 * m + 40)%nat.
Proof.
  intros p m. unfold X, Y, V. rewrite lpow_odd'.
  eexists; split.
  - mexec. mfollow cr_DL_11_01_m. mexec; mfinish.
  - lia.
Qed.

Lemma T3_b : forall p m,
  bstep (Y p (2 * m + 5) (1 >> const 0)) (V p 0 ([1; 0]^^(S m) *> const 0)) (2 * m + 30)%nat.
Proof.
  intros p m. unfold Y, V.
  replace (2 * m + 5)%nat with (2 * (m + 2) + 1)%nat by lia. rewrite lpow_odd'.
  eexists; split.
  - mexec. mfollow cr_DL_11_01_m. mexec; mfinish.
  - lia.
Qed.

Lemma HALT_b : forall p u, bstep (X p u (1 >> 0 >> const 0)) (c_end p u) 20%nat.
Proof.
  intros p u. unfold X, Y, c_end.
  eexists; split; [mexec; mfinish | lia].
Qed.

Lemma boot_ca_b : bstep c0 (Ca 5 (W 5 (W 2 4)) (1 >> const 0)) (300 * W 5 (W 2 4) ^ 3)%nat.
Proof.
  assert (H150 : bstep c0 (Ch 2 4 (1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> 1 >> const 0)) 150%nat).
  { unfold Ch. cbn [lpow Str_app app]. exists 150%nat. split; [do 150 mstep; constructor | lia]. }
  eapply bstep_weaken; [|
    eapply bstep_trans; [exact H150 |
    eapply bstep_trans; [apply (CH_CA_b 2 4) |
    eapply bstep_trans; [apply (CA_SH_iter_b 3 2 (W 2 4) (1 >> 1 >> const 0)) |
    replace (2 + 3)%nat with 5%nat by reflexivity;
    eapply bstep_trans; [apply CA_CH_b |
    apply CH_CA_b]]]]].
  pose proof (W_grow 2 4) as Hg1.
  pose proof (W_grow 5 (W 2 4)) as Hg2.
  set (w1 := W 2 4) in *. set (w2 := W 5 w1) in *.
  pose proof (mul_le_3 w1 w2 ltac:(lia)) as H3.
  assert (Ew : (w2 * w2 * w2 = w2 ^ 3)%nat) by (simpl; ring).
  assert (Ew1 : (w2 <= w2 ^ 3)%nat) by (simpl (w2 ^ 3); nia).
  assert (Ew0 : (1 <= w2 ^ 3)%nat) by (simpl (w2 ^ 3); nia).
  lia.
Qed.

Lemma boot_gen_b : forall a,
  bstep (Ca 5 (4 * a + 2) (1 >> const 0))
        (X (fst nT3) (snd nT3 + 2) ([1; 0; 1; 0]^^a *> 1 >> 1 >> const 0))
        (1000 * (a + snd nT3 + 10) ^ 4)%nat.
Proof.
  intros a.
  assert (E1 : Ca 5 (4 * a + 2) (1 >> const 0) = Ca 5 (4 * a + 2) (1 >> 0 >> const 0))
    by (f_equal; f_equal; apply const_unfold).
  rewrite E1.
  eapply bstep_weaken; [|
    eapply bstep_trans; [apply CA_SH_b |
    assert (E2 : Ca 6 (4 * a + 2) (const 0) = Ca 6 (4 * a + 2) (0 >> const 0))
      by (f_equal; apply const_unfold);
    rewrite E2;
    eapply bstep_trans; [apply CA_EXIT_b |
    replace (4 * a + 2 + 2)%nat with (2 * (2 * a) + 4)%nat by lia;
    eapply bstep_trans; [apply (JPH0_b 6 (2 * a)) |
    eapply bstep_trans; [apply CONV_iter_b |
    eapply bstep_trans; [apply RESTART_b |
    replace (2 * (6 + 0) + 1)%nat with (4 * 3 + 1)%nat by reflexivity;
    rewrite (lpow_double [1; 0] a); unfold X; apply (ZLOOP_b 3 1 _)]]]]]].
  set (B := snd nT3) in *.
  set (S_ := (a + B + 10)%nat) in *.
  pose proof (pow3_le B S_ ltac:(unfold S_; lia)) as HB3.
  assert (HS4 : (S_ ^ 4 = S_ * S_ ^ 3)%nat) by (simpl; ring).
  assert (HS3 : (S_ <= S_ ^ 3)%nat) by (simpl (S_ ^ 3); nia).
  assert (HS1 : (1 <= S_ ^ 3)%nat) by (simpl (S_ ^ 3); nia).
  rewrite HS4. nia.
Qed.

Lemma MID_b : forall p u, (p mod 2 = 1)%nat -> (u mod 4 = 1)%nat ->
  let M := iter (p / 2 + 1) Zs (1, 3)%nat in
  let s := ((fst M + u / 2 + 1) / 2)%nat in
  let T := iter s Zs (1, 3)%nat in
  bstep (X p u (1 >> 1 >> const 0))
        (X (fst T) (snd T + 2) ([1; 0; 1; 0]^^(snd M / 4) *> 1 >> 0 >> const 0))
        (1000 * (fst T + snd T + u + p + 10) ^ 4)%nat.
Proof.
  intros p u Hp Hu M s T.
  assert (Hu2 : u = (2 * (u / 2) + 1)%nat) by (mods; lia).
  assert (Hm : ((u / 2) mod 2 = 0)%nat) by (mods; lia).
  assert (Hp2 : p = (2 * (p / 2) + 1)%nat) by (mods; lia).
  set (m := (u / 2)%nat) in *. set (t := (p / 2)%nat) in *.
  assert (EM : M = Zs (iter t Zs (1, 3)%nat)).
  { unfold M. replace (t + 1)%nat with (S t) by lia. reflexivity. }
  destruct (iter_Zs_inv t) as [H1 H2].
  destruct (iter_Zs_inv (S t)) as [H3 H4]. cbn [iter] in H3, H4.
  pose proof (ZLOOP_b t 3 ([1; 0]^^(S m) *> 0 >> 1 >> const 0)) as HZt.
  set (jb := iter t Zs (1, 3)%nat) in *.
  set (J := fst M) in *. set (B := snd M) in *.
  assert (HB : (B + 2 = 2 * (2 * (B / 4)) + 5)%nat) by (unfold B; rewrite EM; mods; lia).
  assert (HP : (J + S m = 2 * s)%nat) by (unfold s, J, m; rewrite EM; mods; lia).
  assert (Hst : (t + 1 <= s)%nat).
  { unfold s, J. rewrite EM.
    pose proof (iter_Zs_fst_2t (S t) ltac:(lia)) as H2t. cbn [iter] in H2t.
    unfold jb in *. mods; lia. }
  assert (HMT : (J <= fst T /\ B <= snd T)%nat).
  { destruct (iter_Zs_mono (S t) s ltac:(lia)) as [L1 L2].
    cbn [iter] in L1, L2. unfold J, B, T. rewrite EM. unfold jb in *. split; assumption. }
  assert (HjbT : (snd jb <= B)%nat).
  { unfold B. rewrite EM. destruct (Zs_strict jb (iter_Zs_fst_ge1 t)). lia. }
  assert (HsT : (s <= fst T)%nat) by (unfold T; pose proof (iter_Zs_fst_2t s ltac:(lia)); lia).
  assert (Hbm : (B / 4 <= snd T)%nat) by (mods; lia).
  destruct jb as [j b]. cbn [fst snd] in *.
  assert (Ej1 : fst (Zs (j, b)) = J) by (unfold J; rewrite EM; reflexivity).
  assert (Eb1 : snd (Zs (j, b)) = B) by (unfold B; rewrite EM; reflexivity).
  eapply bstep_weaken; [|
    rewrite Hu2;
    eapply bstep_trans; [apply T2_b |
    eapply bstep_trans; [apply CONV_iter_b |
    eapply bstep_trans; [apply RESTART_b |
    replace (2 * (p + 0) + 1)%nat with (4 * t + 3)%nat by lia;
    eapply bstep_trans; [exact HZt |
    eapply bstep_trans; [apply ZEND_b; mods; lia |
    rewrite Ej1, HP, Eb1, HB;
    eapply bstep_trans; [apply T3_b |
    eapply bstep_trans; [apply CONV_iter_b |
    eapply bstep_trans; [apply RESTART_b |
    replace (2 * (2 * s + 0) + 1)%nat with (4 * s + 1)%nat by lia;
    rewrite (lpow_S_double (B / 4) (const 0)); unfold X; apply (ZLOOP_b s 1 _)]]]]]]]]].
  set (S_ := (fst T + snd T + u + p + 10)%nat) in *.
  rewrite Ej1, Eb1.
  assert (Hle1 : (J + S m + B + 2 <= S_)%nat) by (unfold S_; lia).
  assert (Hle2 : (b <= S_)%nat) by (unfold S_; lia).
  assert (Hle3 : (snd T <= S_)%nat) by (unfold S_; lia).
  assert (Hle4 : (s <= S_)%nat) by (unfold S_; lia).
  assert (Hle5 : (t <= S_)%nat) by (unfold S_; lia).
  assert (Hle6 : (B <= S_)%nat) by (unfold S_; lia).
  pose proof (pow3_le (J + S m + B + 2) S_ Hle1) as P1.
  pose proof (pow3_le b S_ Hle2) as P2.
  pose proof (pow3_le (snd T) S_ Hle3) as P3.
  assert (HS4 : (S_ ^ 4 = S_ * S_ ^ 3)%nat) by (simpl; ring).
  assert (HS10 : (10 <= S_)%nat) by (unfold S_; lia).
  assert (HS3 : (S_ <= S_ ^ 3)%nat) by (clear - HS10; simpl (S_ ^ 3); nia).
  assert (HS1 : (1 <= S_ ^ 3)%nat) by (clear - HS10; simpl (S_ ^ 3); nia).
  assert (HS34 : (10 * S_ ^ 3 <= S_ * S_ ^ 3)%nat) by (clear - HS10; nia).
  assert (Htb : (260 * t * b ^ 3 <= 260 * (S_ * S_ ^ 3))%nat)
    by (rewrite <- Nat.mul_assoc; apply Nat.mul_le_mono_l; apply Nat.mul_le_mono; [exact Hle5 | exact P2]).
  assert (HsT3 : (260 * s * snd T ^ 3 <= 260 * (S_ * S_ ^ 3))%nat)
    by (rewrite <- Nat.mul_assoc; apply Nat.mul_le_mono_l; apply Nat.mul_le_mono; [exact Hle4 | exact P3]).
  assert (HuS : (u <= S_)%nat) by (unfold S_; lia).
  assert (HpS : (p <= S_)%nat) by (unfold S_; lia).
  change (iter s Zs (1, 3)%nat) with T.
  rewrite HS4.
  clear - Hle1 Hle3 Hle4 Hle5 Hle6 Hbm P1 Htb HsT3 HS3 HS1 HS10 HS34 Hu2 Hp2 HuS HpS.
  lia.
Qed.

Lemma mul_swap_4 : forall a b c d : nat, (a * c * (b * d) = a * b * (c * d))%nat.
Proof. intros; ring. Qed.

Lemma distr6 : forall a b c d e f z : nat,
  ((a + b + c + d + e + f) * z = a * z + b * z + c * z + d * z + e * z + f * z)%nat.
Proof. intros; ring. Qed.

Lemma C4A_arith_bound : forall w5 sB sQ sM sF a1_ c2_ X,
  (10 <= X -> w5 <= 16 * X -> sB <= 9 * X -> sQ <= 8 * X -> sM <= 9 * X ->
   sF <= X -> a1_ <= 4 * X -> c2_ <= X ->
   300 * w5 ^ 3 + (1000 * sB ^ 4 + (600 * a1_ * sQ ^ 4 +
   (1000 * sM ^ 4 + (600 * c2_ * sF ^ 4 + 20)))) <= 100 * 1000 * 1000 * X ^ 5)%nat.
Proof.
  intros w5 sB sQ sM sF a1_ c2_ X HX10 L1 L2 L3 L4 L5 L6 L7.
  pose proof (pow3_le w5 (16 * X) L1) as P1.
  pose proof (pow4_le sB (9 * X) L2) as P2.
  pose proof (pow4_le sQ (8 * X) L3) as P3.
  pose proof (pow4_le sM (9 * X) L4) as P4.
  pose proof (pow4_le sF X L5) as P5.
  rewrite Nat.pow_mul_l in P1, P2, P3, P4.
  assert (C16 : (16 ^ 3 <= 5 * 1000)%nat) by (change (16 ^ 3)%nat with (16 * (16 * (16 * 1)))%nat; lia).
  assert (C9 : (9 ^ 4 <= 7 * 1000)%nat) by (change (9 ^ 4)%nat with (9 * (9 * (9 * (9 * 1))))%nat; lia).
  assert (C8 : (8 ^ 4 <= 5 * 1000)%nat) by (change (8 ^ 4)%nat with (8 * (8 * (8 * (8 * 1))))%nat; lia).
  assert (P1' : (w5 ^ 3 <= (5 * 1000) * X ^ 3)%nat) by (eapply Nat.le_trans; [exact P1 | apply Nat.mul_le_mono_r; exact C16]).
  assert (P2' : (sB ^ 4 <= (7 * 1000) * X ^ 4)%nat) by (eapply Nat.le_trans; [exact P2 | apply Nat.mul_le_mono_r; exact C9]).
  assert (P3' : (sQ ^ 4 <= (5 * 1000) * X ^ 4)%nat) by (eapply Nat.le_trans; [exact P3 | apply Nat.mul_le_mono_r; exact C8]).
  assert (P4' : (sM ^ 4 <= (7 * 1000) * X ^ 4)%nat) by (eapply Nat.le_trans; [exact P4 | apply Nat.mul_le_mono_r; exact C9]).
  assert (EX34 : (X ^ 3 <= X ^ 4)%nat) by (clear - HX10; change (X ^ 4)%nat with (X * X ^ 3)%nat; nia).
  assert (EX04 : (1 <= X ^ 4)%nat) by (clear - HX10; simpl (X ^ 4); nia).
  assert (EX45 : (X ^ 4 <= X * X ^ 4)%nat) by (clear - HX10; nia).
  change (X ^ 5)%nat with (X * X ^ 4)%nat.
  set (Z5 := (X * X ^ 4)%nat) in *.
  assert (T1 : (300 * w5 ^ 3 <= (300 * (5 * 1000)) * Z5)%nat).
  { rewrite <- Nat.mul_assoc. apply Nat.mul_le_mono_l.
    eapply Nat.le_trans; [exact P1' | apply Nat.mul_le_mono_l; lia]. }
  assert (T2 : (1000 * sB ^ 4 <= (1000 * (7 * 1000)) * Z5)%nat).
  { rewrite <- Nat.mul_assoc. apply Nat.mul_le_mono_l.
    eapply Nat.le_trans; [exact P2' | apply Nat.mul_le_mono_l; exact EX45]. }
  assert (T3 : (600 * a1_ * sQ ^ 4 <= (2400 * (5 * 1000)) * Z5)%nat).
  { assert (H1 : (600 * a1_ <= 2400 * X)%nat) by lia.
    eapply Nat.le_trans; [apply Nat.mul_le_mono; [exact H1 | exact P3'] |].
    unfold Z5. rewrite mul_swap_4. apply Nat.le_refl. }
  assert (T4 : (1000 * sM ^ 4 <= (1000 * (7 * 1000)) * Z5)%nat).
  { rewrite <- Nat.mul_assoc. apply Nat.mul_le_mono_l.
    eapply Nat.le_trans; [exact P4' | apply Nat.mul_le_mono_l; exact EX45]. }
  assert (T5 : (600 * c2_ * sF ^ 4 <= 600 * Z5)%nat).
  { assert (H1 : (600 * c2_ <= 600 * X)%nat) by lia.
    eapply Nat.le_trans; [apply Nat.mul_le_mono; [exact H1 | exact P5] |].
    unfold Z5. rewrite Nat.mul_assoc. apply Nat.le_refl. }
  assert (T6 : (20 <= 20 * Z5)%nat) by (clear - EX04 EX45; lia).
  assert (Hsum : (300 * (5 * 1000) + 1000 * (7 * 1000) + 2400 * (5 * 1000) + 1000 * (7 * 1000) + 600 + 20 <= 100 * 1000 * 1000)%nat) by lia.
  pose proof (Nat.mul_le_mono_r _ _ Z5 Hsum) as Htot.
  rewrite distr6 in Htot.
  clear - T1 T2 T3 T4 T5 T6 Htot. lia.
Qed.

Lemma C4A_steps_upper_gen : forall X,
  (fst nFIN + snd nFIN + 10 <= X)%nat ->
  bstep c0 (c_end (fst nFIN) (snd nFIN)) (100 * 1000 * 1000 * X ^ 5)%nat.
Proof.
  intros X HX.
  destruct (iter_Zs_inv 3) as [H1 H2].
  pose proof (plus2_mod4 _ H2) as H3.
  destruct (iter_Rnd_inv na1 (fst nT3) (snd nT3 + 2) H1 H3) as [HQ1 HQ2].
  destruct (iter_Zs_inv ns2) as [H4 H5].
  pose proof (plus2_mod4 _ H5) as H6.
  eapply bstep_weaken; [|
    eapply bstep_trans; [apply boot_ca_b |
    rewrite W5_mod at 1;
    eapply bstep_trans; [apply boot_gen_b |
    eapply bstep_trans; [apply (ROUNDS_b' na1 (fst nT3) (snd nT3 + 2) (1 >> 1 >> const 0)
                                  (okR_from_Zs 3 ltac:(lia)) H1 H3) |
    eapply bstep_trans; [apply (MID_b (fst nQ1) (snd nQ1) HQ1 HQ2) |
    eapply bstep_trans; [apply (ROUNDS_b' nc2 (fst nT4) (snd nT4 + 2) (1 >> 0 >> const 0)
                                  (okR_from_Zs ns2 ns2_A_pos) H4 H6) |
    apply HALT_b]]]]]].
  destruct (iter_Rnd_okR nc2 (fst nT4, snd nT4 + 2) (okR_from_Zs ns2 ns2_A_pos)) as [_ [HT4f HT4s]].
  rewrite fst_pair in HT4f. rewrite snd_pair in HT4s.
  destruct (iter_Rnd_okR na1 (fst nT3, snd nT3 + 2) (okR_from_Zs 3 ltac:(lia))) as [_ [HT3f HT3s]].
  rewrite fst_pair in HT3f. rewrite snd_pair in HT3s.
  pose proof (iter_Zs_fst_2t ns2 ns2_A_pos) as Hns2.
  pose proof (iter_Zs_fst_2t (fst nQ1 / 2 + 1) ltac:(lia)) as HnM1.
  assert (HQ1f : (fst nQ1 <= 4 * fst nT4)%nat) by (mods; lia).
  assert (HQ1s : (snd nQ1 <= 4 * fst nT4)%nat) by (mods; lia).
  assert (Hna1 : (na1 <= fst nQ1)%nat) by lia.
  assert (Hnc2 : (nc2 <= fst nFIN)%nat) by lia.
  assert (HW5 : (W 5 (W 2 4) <= 4 * na1 + 3)%nat) by (mods; lia).
  assert (HsT3 : (snd nT3 <= snd nQ1)%nat) by lia.
  exact (C4A_arith_bound
           (W 5 (W 2 4)) (na1 + snd nT3 + 10) (fst nQ1 + snd nQ1)
           (fst nT4 + snd nT4 + snd nQ1 + fst nQ1 + 10) (fst nFIN + snd nFIN)
           na1 nc2 X
           ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.

(** Part 6C: Two extra Rnd steps dwarf 10^7 * (p + u + 10)^5. *)

Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma x_le_pow2 : forall x, x <= 2 ^ x.
Proof.
  induction x as [| x IHx]; [simpl; lia |].
  destruct x; [simpl; lia | rewrite Nat.pow_succ_r'; lia].
Qed.

Lemma sq_le_f2 : forall x, x * x <= f 2 x.
Proof. intros x. rewrite f2_eq. pose proof (x_le_pow2 x). nia. Qed.

Lemma pow16_le_f3 : forall x, 4 <= x -> x ^ 16 <= f 3 x.
Proof.
  intros x Hx. rewrite f_S.
  pose proof (iter_mono_n (f 2) (f_id 2) 4 x x Hx) as H1.
  cbn [iter] in H1.
  pose proof (sq_le_f2 x) as A1.
  pose proof (sq_le_f2 (f 2 x)) as A2.
  pose proof (sq_le_f2 (f 2 (f 2 x))) as A3.
  pose proof (sq_le_f2 (f 2 (f 2 (f 2 x)))) as A4.
  assert (E16 : x ^ 16 = ((x * x) * (x * x)) * ((x * x) * (x * x)) * (((x * x) * (x * x)) * ((x * x) * (x * x))))
    by (simpl; ring).
  rewrite E16.
  set (x2 := x * x) in *.
  set (x4 := x2 * x2) in *.
  set (x8 := x4 * x4) in *.
  set (y1 := f 2 x) in *.
  set (y2 := f 2 y1) in *.
  set (y3 := f 2 y2) in *.
  set (y4 := f 2 y3) in *.
  assert (B2 : x4 <= y2) by (unfold x4; nia).
  assert (B3 : x8 <= y3) by (unfold x8; nia).
  assert (B4 : x8 * x8 <= y4) by nia.
  lia.
Qed.

Lemma Rnd2_dwarfs_poly : forall pu, okR pu -> 500 <= fst pu ->
  100 * 1000 * 1000 * (fst pu + snd pu + 10) ^ 5 < fst (Rnd (Rnd pu)).
Proof.
  intros [p u] Hok Hp. cbn [fst snd] in *.
  destruct (Rnd_okR_step (p, u) Hok) as [_ [G1 _]]. cbn [fst] in G1.
  set (p1 := fst (Rnd (p, u))) in *.
  assert (Hp1_u : u / 2 <= p1).
  { unfold p1. rewrite Rnd_unfold. cbn [fst]. lia. }
  assert (Hp1_sum : p + u + 10 <= 3 * p1 + 10).
  { generalize p u p1 Hp G1 Hp1_u. intros a b c Ha Hg Hu. mods; lia. }
  assert (Hp1_500 : 500 <= p1) by lia.
  (* Second Rnd: fst (Rnd (p1, u1)) >= fst (iter (p1/2 + 1) Zs (1, 3)) *)
  assert (H2 : fst (iter (p1 / 2 + 1) Zs (1, 3)) <= fst (Rnd (Rnd (p, u)))).
  { unfold p1. destruct (Rnd (p, u)) as [q1 v1]. cbn [fst]. rewrite Rnd_unfold. cbn [fst]. lia. }
  (* Z_any gives okZ (iter (p1/2 + 1) Zs (1, 3)), and even simpler:
     fst (iter (p1/2 + 1) Zs (1, 3)) >= iter (p1/2 - 1) f_omega 546 >= f_omega (p1/2 + 544) *)
  destruct (Z_any (p1 / 2 + 1) ltac:(mods; lia)) as [_ [_ HZ]].
  set (k := p1 / 2 + 1 - 2) in *.
  assert (Hk : 2 <= k) by (unfold k; mods; lia).
  assert (Hfo : f_omega (546 + (k - 1)) <= iter k f_omega 546).
  { replace (iter k f_omega 546) with (iter (1 + (k - 1)) f_omega 546) by (f_equal; lia).
    rewrite iter_add. cbn [iter].
    apply f_omega_mono.
    apply (iter_lin1 f_omega f_omega_lin1 (k - 1) 546 ltac:(lia)). }
  set (Y := 546 + (k - 1)) in *.
  assert (HY_500 : 500 <= Y) by (unfold Y; lia).
  assert (HY_p1 : 3 * p1 + 10 <= 6 * Y) by (unfold Y, k; mods; lia).
  assert (Hfo_f3 : f 3 Y <= f_omega Y).
  { Transparent f_omega. unfold f_omega. Opaque f_omega.
    pose proof (f_level_mono (Y - 3) 3 Y ltac:(lia)) as Hl.
    replace (Y - 3 + 3) with Y in Hl by lia. exact Hl. }
  pose proof (pow16_le_f3 Y ltac:(lia)) as Hp16.
  (* Now compare 10000000 * (p + u + 10)^5 <= 10000000 * (6 * Y)^5 = 77760000000 * Y^5 < Y^16 *)
  assert (H6Y : p + u + 10 <= 6 * Y) by lia.
  pose proof (pow5_le (p + u + 10) (6 * Y) H6Y) as Hpow5.
  assert (H65 : 100 * 1000 * 1000 * (6 * Y) ^ 5 < Y ^ 16).
  { rewrite Nat.pow_mul_l.
    assert (C6 : 6 ^ 5 <= 8 * 1000) by (change (6 ^ 5) with (6 * (6 * (6 * (6 * (6 * 1))))); lia).
    assert (E16 : Y ^ 16 = Y ^ 5 * (Y ^ 5 * (Y ^ 5 * Y)))
      by (replace (Y ^ 5 * Y) with (Y ^ 5 * Y ^ 1) by (rewrite Nat.pow_1_r; reflexivity);
          rewrite <- !Nat.pow_add_r; reflexivity).
    rewrite E16.
    assert (HY1 : 100 <= Y) by lia.
    assert (HY5 : 100 ^ 5 <= Y ^ 5) by (apply pow5_le; exact HY1).
    assert (H100_5 : 100 * 1000 * 1000 * 100 <= 100 ^ 5).
    { change (100 ^ 5) with (100 * (100 * (100 * (100 * (100 * 1))))). lia. }
    assert (HY5_big : 100 * 1000 * 1000 * 100 <= Y ^ 5) by lia.
    assert (Hcoeff : 100 * 1000 * 1000 * 6 ^ 5 < Y ^ 5 * Y ^ 5).
    { assert (A : 100 * 1000 * 1000 <= Y ^ 5) by lia.
      assert (B : 6 ^ 5 < Y ^ 5) by lia.
      assert (H0 : 0 < 100 * 1000 * 1000) by lia.
      eapply Nat.lt_le_trans.
      - apply Nat.mul_lt_mono_pos_l; [exact H0 | exact B].
      - apply Nat.mul_le_mono_r; exact A. }
    assert (HY5_pos : 0 < Y ^ 5) by lia.
    rewrite Nat.mul_assoc.
    eapply Nat.lt_le_trans.
    - apply Nat.mul_lt_mono_pos_r; [exact HY5_pos | exact Hcoeff].
    - rewrite <- Nat.mul_assoc. apply Nat.mul_le_mono_l. apply Nat.mul_le_mono_l.
      clear - HY1 HY5_pos. nia. }
  pose proof (Nat.mul_le_mono_l _ _ (100 * 1000 * 1000) Hpow5) as Hpow5'.
  lia.
Qed.

Lemma fst_nFIN_ge_500 : 500 <= fst nFIN.
Proof.
  destruct (iter_Rnd_okR nc2 (fst nT4, snd nT4 + 2) (okR_from_Zs ns2 ns2_A_pos)) as [_ [H1 _]].
  rewrite fst_pair in H1.
  pose proof fst_iter3 as Ht3.
  destruct (iter_Rnd_okR na1 (fst nT3, snd nT3 + 2) (okR_from_Zs 3 ltac:(lia))) as [_ [HQ _]].
  rewrite fst_pair in HQ.
  pose proof (iter_Zs_fst_2t (fst nQ1 / 2 + 1) ltac:(lia)) as HM.
  assert (Hns2_2 : 2 <= ns2) by (mods; lia).
  destruct (Z_any ns2 Hns2_2) as [_ [HT4 _]].
  lia.
Qed.

Theorem C4D_beats_C4A_steps :
  exists nA nD, halts_in tm c0 nA /\ halts_in tm c0_D nD /\ nA < nD.
Proof.
  destruct (C4A_steps_upper_gen (fst nFIN + snd nFIN + 10) ltac:(lia)) as [nA [HnA LnA]].
  destruct C4D_halts as [nD HnD].
  exists nA, nD.
  split; [exists (c_end (fst nFIN) (snd nFIN)); split; [exact HnA | apply c_end_halted] |].
  split; [exact HnD |].
  pose proof (C4D_steps_ge_score nD HnD) as HD_ge.
  pose proof (Rnd2_dwarfs_poly nFIN nFIN_okR fst_nFIN_ge_500) as Hdwarf.
  destruct nFIN_A_le_D_plus2 as [Hle _].
  lia.
Qed.

Theorem C4D_TNF_beats_C4A_steps :
  exists nA nD, halts_in tm c0 nA /\ halts_in tm_TNF c0 nD /\ nA < nD.
Proof.
  destruct C4D_beats_C4A_steps as [nA [nD [HA [HD Hlt]]]].
  exists nA, nD.
  split; [exact HA |].
  split; [apply C4D_TNF_halts_in_iff; exact HD |].
  exact Hlt.
Qed.
