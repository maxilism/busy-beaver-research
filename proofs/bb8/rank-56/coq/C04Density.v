(* Copyright 2026 maxilism
   SPDX-License-Identifier: CC-BY-4.0 *)

(** Terminal word length for Ketchersid's C04. The far-side word is a witness
    in the physical run. All statements about its density preserve that witness. *)
From BB8 Require Import Individual92.
From Coq Require Import Lia PeanoNat List Bool.
Import ListNotations.
Set Default Goal Selector "!".
From Dev Require Import Base Abs Lift Orbit Chain Cascade Step Fin CBtail Endgame.
From K31 Require Import K31_Abs K31_Mach K31_End.
From Fgh Require Import Uniq CascU EndU Exact.
Opaque U arrow Bx.

Definition dense (w : list Sym) := length w <= 2 * count1 w.

Lemma length_lpow : forall (w : list Sym) k, length (w ^^ k) = k * length w.
Proof.
  intros w k. induction k as [|k IH]; [reflexivity |].
  cbn [lpow]. rewrite length_app, IH. lia.
Qed.

(** The far-side updates consist of 01 pairs and singleton ones. *)
Ltac density_arith :=
  unfold dense in *;
  rewrite ?length_app, ?length_lpow, ?count1_app, ?count1_pow;
  cbn [length count1 sym_val Nat.add]; unfold Sym in *; lia.

Lemma dense_encl : forall G, dense (encl G).
Proof.
  induction G as [|d G IH]; [apply le_n |].
  change (dense ([1] ++ ([0;1] ^^ d) ++ encl G)). density_arith.
Qed.

Definition dense_reach (x : cst) : Prop :=
  exists Ll, dense Ll /\
    c0 -->* D0f (ct x) (S (cL x)) (cP x) (cs x) (cy x) (Ll *> const 0).

Lemma no_ones_blank : forall (w : list Sym), count1 w = 0%nat -> w *> const 0 = const 0.
Proof.
  induction w as [|[|] w IH]; cbn [count1 sym_val Str_app Nat.add]; intro E.
  - reflexivity.
  - rewrite (IH E). symmetry. apply const_unfold.
  - discriminate.
Qed.

Lemma top_dense : dense_reach top.
Proof.
  destruct top_ok as [Ll [HR [Hm _]]].
  change (count1 Ll = 0%nat) in Hm.
  pose proof (no_ones_blank _ Hm) as E. unfold Sym in E. rewrite E in HR.
  exists (@nil Sym). split; [apply le_n | exact HR].
Qed.

(** Ketchersid's [Exact.gnext] gives the five residue updates.
    We track the dense witness using [CascU.step_stopX] and
    [Step.AbsSUB2] through [Step.AbsSUB5].  Each far-side update
    prepends runs of 01 followed by a one. *)
Lemma gnext_dense : forall x, 60 <= cL x -> reachE x -> dense_reach x ->
  dense_reach (gnext x).
Proof.
  intros [t L P s y m] HL [_ [_ [_ [Hy [HP [_ Hmod]]]]]] [w [Hw Hrun]].
  cbn [ct cL cP cs cy cm] in *.
  set (prefix := fun (k : nat) (v : list Sym) => [0;1] ^^ k ++ [1] ++ v).
  assert (grow : forall k v, dense v -> dense (prefix k v)).
  { unfold prefix. intros k v Hv. density_arith. }
  assert (pack : forall k v, [0;1] ^^ k *> 1 >> (v *> const 0) =
                              prefix k v *> const 0).
  { intros. unfold prefix. rewrite Str_app_assoc. reflexivity. }
  set (q := L / 5).
  pose proof (Nat.div_mod L 5 ltac:(lia)) as Hdiv. fold q in Hdiv.
  pose proof (Nat.mod_upper_bound L 5 ltac:(lia)) as Hbound.
  unfold gnext, dense_reach. cbn [ct cL]. fold q.
  destruct (L mod 5) as [|[|[|[|[|r]]]]]; try lia; cbn [ct cL cP cs cy];
    [ pose proof (step_stopX ((q - 8) / 3) P s t y (w *> const 0) ltac:(lia) Hy) as Hstep
    | pose proof (AbsSUB2 (q - 8) P s t y (w *> const 0) ltac:(lia)) as Hstep
    | pose proof (AbsSUB3 (q - 3) P s t y (w *> const 0) ltac:(lia)) as Hstep
    | pose proof (AbsSUB4 (q - 4) P s t y (w *> const 0) ltac:(lia)) as Hstep
    | pose proof (AbsSUB5 (q - 3) P s t y (w *> const 0) ltac:(lia)) as Hstep ].
  (* When L = 5q and L mod 3 = 1, q - 8 is divisible by 3. *)
  1: pose proof (Nat.div_mod L 3 ltac:(lia));
     pose proof (Nat.div_mod (q - 8) 3 ltac:(lia));
     pose proof (Nat.mod_upper_bound (q - 8) 3 ltac:(lia)).
  all: repeat rewrite pack in Hstep.
  all: lazymatch type of Hstep with
       | D0f _ ?a _ _ _ _ -->+ D0f _ ?b _ _ _ (?v *> const 0) =>
         exists v; split; [repeat apply grow; exact Hw |];
         replace (S L) with a in Hrun by lia;
         eapply evstep_trans; [exact Hrun | apply progress_evstep];
         lazymatch goal with |- _ -->+ D0f _ ?n _ _ _ _ =>
           replace n with b by lia; exact Hstep end
       end.
Qed.

Lemma run_dense : forall n x, reachE x -> dense_reach x -> dense_reach (run n x).
Proof.
  induction n as [|n IH]; intros x HE HD; [exact HD |].
  cbn [run]. destruct (60 <=? cL x) eqn:E; [|exact HD].
  apply Nat.leb_le in E. apply IH; [apply gnext_ok | apply gnext_dense]; assumption.
Qed.

Definition dense_end : Prop :=
  exists d s G Ll R n t, c0 -->* Hc d s G (Ll *> const 0) R n t /\ dense Ll.

Lemma at_end : forall d s G Ll R n t,
  c0 -->* Hc d s G (Ll *> const 0) R n t -> dense Ll -> dense_end.
Proof. intros. exists d, s, G, Ll. exists R, n, t. auto. Qed.

(** These are the same 31/37/43/49/55 cases as Exact.keyE. In key 31
    all five routes leave Ll in place. The remaining keys construct Ll'. *)
Lemma key31_dense : forall t P s y Ll, 35 <= P -> dense Ll ->
  c0 -->* D0f t 32 P s y (Ll *> const 0) -> dense_end.
Proof.
  intros t P s y Ll HP Hd HR.
  pose proof (k31_esc P s t y (Ll *> const 0) ltac:(lia)) as HE.
  destruct (split_mod (P - 35) 5 ltac:(lia)) as [w [rho [Hrho Hw]]].
  replace (P - 20) with (5 * w + (15 + rho)) in HE by lia.
  destruct rho as [|[|[|[|[|rho]]]]]; [| | | | | lia].
  all: eapply at_end; [eapply evstep_trans; [exact HR | eapply evstep_trans; [exact HE |]]
                      |exact Hd].
  - exact (route0 w (RE P) (9 + t) [5;4;y;s]%nat (Ll *> const 0)).
  - exact (route1 w (RE P) (9 + t) [4;y;s]%nat (Ll *> const 0)).
  - exact (route2 w (RE P) (9 + t) [5;4;y;s]%nat (Ll *> const 0)).
  - exact (route3 w (RE P) (9 + t) [4;y;s]%nat (Ll *> const 0)).
  - exact (route4 w (RE P) (9 + t) [5;4;y;s]%nat (Ll *> const 0)).
Qed.

Lemma key_dense : forall x, reachE x -> dense_reach x -> in_keys (cL x) = true -> dense_end.
Proof.
  intros [t L P s y m] [_ [_ [_ [Hy [HP _]]]]] [Ll [Hd HR]] HK.
  cbn [ct cL cP cs cy cm] in *. pose proof Pm_ge.
  unfold in_keys in HK. repeat (apply orb_true_iff in HK; destruct HK as [HK|HK]);
    apply Nat.eqb_eq in HK; subst L.
  - eapply key31_dense; [|exact Hd|exact HR]. lia.
  - set (Ll' := [0;1]^^y ++ [1] ++ [0;1]^^s ++ [1] ++ Ll).
    assert (HS : D0f t 38 P s y (Ll *> const 0) -->+ D0f (3+t) 14 (P-4) 2 (S 7) (Ll' *> const 0)).
    { unfold Ll'. rewrite !Str_app_assoc. apply (AbsSUB3 4). lia. }
    eapply at_end; [eapply evstep_trans; [exact HR | apply progress_evstep;
      eapply progress_trans; [exact HS | apply D0f14_exact; lia]] |unfold Ll'; density_arith].
  - set (Ll' := [0;1]^^y ++ [1] ++ [0;1]^^s ++ [1] ++ Ll).
    assert (HS : D0f t 44 P s y (Ll *> const 0) -->+ D0f (3+t) 14 (P-6) 6 (S 9) (Ll' *> const 0)).
    { unfold Ll'. rewrite !Str_app_assoc. apply (AbsSUB4 4). lia. }
    eapply at_end; [eapply evstep_trans; [exact HR | apply progress_evstep;
      eapply progress_trans; [exact HS | apply D0f14_exact; lia]] |unfold Ll'; density_arith].
  - set (Ll' := [0;1]^^y ++ [1] ++ [0;1]^^s ++ [1] ++ Ll).
    assert (HS : D0f t 50 P s y (Ll *> const 0) -->+ D0f (3+t) 20 (P-6) 4 12 (Ll' *> const 0)).
    { unfold Ll'. rewrite !Str_app_assoc. apply (AbsSUB5 6). lia. }
    eapply at_end; [eapply evstep_trans; [exact HR | apply progress_evstep;
      eapply progress_trans; [exact HS | apply D0f20_exact; lia]] |unfold Ll'; density_arith].
  - set (Ll' := [0;1]^^s ++ [1] ++ Ll).
    set (Rs := iter 4 (U 5) O).
    assert (HS : D0f t 56 P s y (Ll *> const 0) -->+ D0f (3+t) 14 (P-3) y (S (8+6*Rs)) (Ll' *> const 0)).
    { unfold Ll'. rewrite !Str_app_assoc. replace (S (8 + 6 * Rs)) with (9 + 6 * Rs) by lia.
      exact (step_stopX 1 P s t y (Ll *> const 0) ltac:(lia) Hy). }
    eapply at_end; [eapply evstep_trans; [exact HR | apply progress_evstep;
      eapply progress_trans; [exact HS | apply D0f14_exact; lia]] |unfold Ll'; density_arith].
Qed.

Theorem c04_reached_dense_end : dense_end.
Proof.
  destruct L1_props as [H60 _].
  destruct (run_ok L1 top top_ok H60 (le_n _)) as [HE HK].
  apply (key_dense _ HE (run_dense L1 top top_ok top_dense) HK).
Qed.

(** The same two words as Uniq.Hc_ones_exact, counting the head cell once. *)
Definition bounded9 (c : Q * tape) (N : nat) : Prop :=
  exists Lw Rw : list Sym,
    c = (H, (Lw *> const 0, 1, Rw *> const 0)) /\
    N = count1 Lw + 1 + count1 Rw /\
    length Lw + 1 + length Rw <= 2 * N.

Lemma Hc_bounded : forall d s G Ll R n t, dense Ll ->
  bounded9 (Hc d s G (Ll *> const 0) R n t) (Hc_N d s G Ll R n t).
Proof.
  intros d s G Ll R n t HD. pose proof (dense_encl G) as HG.
  set (Lw := [0;1]^^d ++ [1] ++ [0;1]^^s ++ encl G ++ [1] ++ Ll).
  set (Rw := [1;1;1;1;0;1;0;1;0] ++ [1;0;1;0;1;0;1;0;1;0;1;0]^^R ++
     [0;1;0;1;1;0;1;1] ++ [0;1;1]^^n ++ [1;1;0;0;1;0;0;1]^^t ++ [0;1]).
  exists Lw, Rw. split.
  - unfold Hc, HR, Lw, Rw. rewrite lftx_encl, !Str_app_assoc. reflexivity.
  - unfold Hc_N, Lw, Rw. split; density_arith.
Qed.

Theorem c04_terminal_word : exists c,
  c0 -->* c /\ halted tm c /\ bounded9 c sigma_c04.
Proof.
  destruct c04_reached_dense_end as [d [s [G [Ll [R [n [t [HR Hd]]]]]]]].
  eexists. split; [exact HR |]. split; [apply Hc_halted |].
  pose proof (c04_score_exact _ _ HR (Hc_halted _ _ _ _ _ _ _) (Hc_ones_exact _ _ _ _ _ _ _)) as E.
  rewrite <- E. apply Hc_bounded, Hd.
Qed.
