(* Copyright 2026 maxilism
   SPDX-License-Identifier: CC-BY-4.0 *)

(** Compose the pinned density witness and count inside BusyCoq. *)
From Coq Require Import Lia PeanoNat.
From M8 Require Import Individual82 Tm8.
From Dev Require Abs.
From Score Require Score.
From Fgh Require FArith Exact.
From Density Require M8Density.
From TimeCount Require M8StreamCount.
Local Open Scope nat_scope.
Local Notation W := Score.f_omega.
Local Notation f := Score.f.
Lemma published_scale (a n : nat) : n < W (W (W a)) ->
    n < Defs.f_omega (Defs.f_omega (Defs.f_omega a)).
Proof. exact (fun h => h). Qed.

Local Opaque Score.f_omega Score.f Abs.Bx Abs.U Exact.sigma_c04.

(** Three applications of f_x suffice to absorb the single exponential. *)
Lemma W_next x : 4 <= x -> 2^(4*W x) <= W (S x).
Proof.
  intro Hx. set (a := f x (S x)). set (b := f x a).
  assert (Ha : W x <= a).
  { unfold a. rewrite FArith.fomega_eq. apply FArith.f_mono. lia. }
  assert (age : 4 <= a) by (pose proof (FArith.fomega_ge x); lia).
  assert (ab : 4*a <= b).
  { unfold b. eapply Nat.le_trans; [|apply (FArith.f_mono2 2 x a a); lia].
    rewrite FArith.f2_eq. apply Nat.mul_le_mono_r.
    change (2^2 <= 2^a). apply Nat.pow_le_mono_r; lia. }
  assert (fb : 2^b <= f x b).
  { eapply Nat.le_trans; [|apply (FArith.f_mono2 2 x b b); lia].
    rewrite FArith.f2_eq. replace (2^b) with (2^b*1) at 1 by lia.
    apply Nat.mul_le_mono_l; lia. }
  eapply Nat.le_trans; [apply (Nat.pow_le_mono_r 2 (4*W x) b); lia|].
  eapply Nat.le_trans; [exact fb|].
  rewrite FArith.fomega_eq, Score.f_S.
  exact (FArith.iter_count_mono (f x) (FArith.f_ge x) 3 (S x) (S x) ltac:(lia)).
Qed.

Lemma budget_power N : 3 <= N -> 16*N*2^(2*N) < 2^(4*N).
Proof.
  intro HN. assert (factor : forall k, 16*(3+k) < 2^(2*(3+k))).
  { induction k; [cbn; lia|].
    replace (2*(3+S k)) with (2*(3+k)+2) by lia. rewrite Nat.pow_add_r. cbn [Nat.pow]. lia. }
  specialize (factor (N-3)). replace (3+(N-3)) with N in factor by lia.
  replace (4*N) with (2*N + 2*N) by lia. rewrite Nat.pow_add_r.
  apply Nat.mul_lt_mono_pos_r; [apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia|exact factor].
Qed.

(** Strengthen the index inequality by one using the 64*Bx margin in the
    proof of Headline.Bx_le_fomega13. *)
Lemma index_gap : S (12*Abs.Bx+27) <= W 13.
Proof.
  pose proof Abs.Bx_def. pose proof (Score.sc_U_lin 10 (Abs.U 10 0)).
  pose proof (FArith.U64 10 (Abs.U 10 0)). pose proof (FArith.U_iter3 10).
  pose proof (FArith.U_lt_f 11 1) as A. change (2*1+4) with 6 in A.
  pose proof (FArith.f_mono 13 6 13 ltac:(lia)). pose proof (FArith.fomega_eq 13). lia.
Qed.

Lemma score_budget_upper : 16*Exact.sigma_c04*2^(2*Exact.sigma_c04) < W (W (W 13)).
Proof.
  set (d := 12*Abs.Bx+27). set (N := Exact.sigma_c04).
  destruct Exact.c04_sigma_bracket as [lower upper].
  change (N < W (W d)) in upper.
  assert (big : 3 <= N).
  { pose proof (FArith.fomega_ge (12*Abs.Bx+26)).
    pose proof (FArith.fomega_ge (W (12*Abs.Bx+26))). unfold N. lia. }
  assert (hd : 4 <= d) by (unfold d; lia).
  assert (wd : 4 <= W d) by (pose proof (FArith.fomega_ge d); lia).
  assert (strict : W d < W (S d)).
  { pose proof (W_next d hd). pose proof (Nat.pow_gt_lin_r 2 (4*W d) ltac:(lia)). lia. }
  assert (gap : S (W d) <= W (W 13)).
  { pose proof (FArith.fomega_mono (S d) (W 13) ltac:(lia) index_gap). lia. }
  eapply Nat.lt_le_trans; [apply budget_power, big|].
  eapply Nat.le_trans; [apply (Nat.pow_le_mono_r 2 (4*N) (4*W (W d))); lia|].
  eapply Nat.le_trans; [exact (W_next (W d) wd)|]. apply FArith.fomega_mono; lia.
Qed.

(** An actual k-step blank run ends on the paper's first H1. Counting 1RZ
    gives S k. N is the exact score of this very tape. *)
Theorem m8_reached_time :
  exists k z, multistep tm8 k c0 z /\ halted tm8 z /\ ones z Exact.sigma_c04 /\
    S k <= 16*Exact.sigma_c04*2^(2*Exact.sigma_c04) /\ S k < W (W (W 13)).
Proof.
  destruct M8Density.m8_reached_terminal_density as [k [l [r [run [stop [score [_ dense]]]]]]].
  pose proof (M8StreamCount.m8_stream_budget _ _ _ _ _ _ run stop dense) as bound.
  exists k, (H, (l *> const S0, S1, r *> const S0)).
  split; [exact run|]. split; [exact stop|]. split; [exact score|].
  split; [exact bound|]. exact (Nat.le_lt_trans _ _ _ bound score_budget_upper).
Qed.

(** Every prefix from blank has length at most the exact halting time.
    Express the comparison on the M8 statement's own hierarchy. *)
Theorem m8_time_upper k z : multistep tm8 k c0 z ->
  S k <= 16*Exact.sigma_c04*2^(2*Exact.sigma_c04) /\
  S k < Defs.f_omega (Defs.f_omega (Defs.f_omega 13)).
Proof.
  intro run.
  destruct m8_reached_time as [k' [z' [run' [stop' [_ [bound strict]]]]]].
  pose proof (within_halt tm8 c0 z k k' (ex_intro _ z' (conj run' stop')) run) as hle.
  split.
  - exact (Nat.le_trans _ _ _ (le_n_S _ _ hle) bound).
  - apply published_scale. exact (Nat.le_lt_trans _ _ _ (le_n_S _ _ hle) strict).
Qed.
