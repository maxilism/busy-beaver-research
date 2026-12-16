(* maxilism | CC BY 4.0 *)
(** A level-only lower bound on pulse depth. No comparison of epochs or
    allowances is needed once the producing level dominates the old depth. *)
From G12 Require Import GResidue GSeed.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target.

Lemma K_second_floor j v : 4<=j -> ginput v -> big (j-2) 2<=K j v.
Proof.
 intros J V. set (w:=prior (j-1) v).
 assert (E:K j v=K (j-1) w).
 { unfold K. replace (j-2) with (S (j-3)) by lia.
   cbn [descend]. replace (j-3+2) with (j-1) by lia.
   replace (j-1-2) with (j-3) by lia. reflexivity. }
 assert (H:6<=hd 4 w).
 { pose proof (prior_floor (j-1) v ltac:(lia) V) as P.
   pose proof (top_lb (j-1) (hd 4 v/2-1) ltac:(lia)). unfold w. lia. }
 rewrite E. eapply Nat.le_trans.
 2:{ apply K_floor;[lia|apply valid_input,prior_valid,V]. }
 replace (j-1-1) with (j-2) by lia.
 pose proof (half (hd 4 w)). apply top_big;lia.
Qed.

Theorem K_level j v : 4<=j -> ginput v -> 4*j+2<=K j v.
Proof.
 intros J V. pose proof (K_second_floor _ _ J V).
 pose proof (big_head (j-2) ltac:(lia)). lia.
Qed.

Theorem K_after k j v : 7<=k -> k<j -> ginput v -> k+23<=K j v.
Proof. intros A J V. pose proof (K_level j v ltac:(lia) V). lia. Qed.

Theorem K_after_raw H w j v :
 4<=H -> ginput w -> raw H w<j -> ginput v -> K H w+180<=K j v.
Proof.
 intros B W L V. pose proof (K_level H w B W).
 pose proof (pulse_exp H w ltac:(lia) W).
 destruct (raw_pulse H w ltac:(lia) W) as [_ [_ D]].
 pose proof (Nat.pow_gt_lin_r 2 (Nat.iter (K H w/2) pulse (Y H w)) ltac:(lia)).
 unfold raw in L. pose proof (K_level j v ltac:(lia) V). lia.
Qed.

(** A fallback for the count when the seed is directly bounded by
    a funded wallet instead of by the 37-link explicit chain. *)
Theorem depth_count_level H r v n :
 3<=H -> ginput v -> margin r<=hd 4 v ->
 Nat.iter 37 omega 38+3<=H -> K H v=36*n+42 -> diagonal 38<n.
Proof.
 intros J V M G E. pose proof (it_up _ omega_steep 37 38 ltac:(lia)).
 pose proof (K_big H r v J V M).
 pose proof (big_exp (H-1) (Nat.iter 37 omega 38) ltac:(lia) ltac:(lia)).
 unfold diagonal. rewrite its. lia.
Qed.

Theorem wallet_level i H : 37<=i -> target i+3<=H -> Nat.iter 37 omega 38+3<=H.
Proof.
 intros I L.
 assert (B:38<=GSeed.seed).
 { pose proof (Nat.pow_le_mono_r 2 6 (tower 3) ltac:(lia) ltac:(rewrite tower3;lia)) as X.
   rewrite <- (tower_s 3) in X. change (64<=tower 4) in X.
   pose proof (tower_inc 4). pose proof (tower_lb (tower 5)).
   change (38<=tower (tower 5)). lia. }
 pose proof (it_base _ omega_steep omega_mono 37 38 GSeed.seed ltac:(lia) B).
 pose proof (it_mono _ omega_steep 37 i GSeed.seed ltac:(lia) I).
 change (Nat.iter i omega GSeed.seed+3<=H) in L. lia.
Qed.
