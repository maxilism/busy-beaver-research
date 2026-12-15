(* maxilism | CC BY 4.0 *)
(** The descent to level two and the depth gap between raw powers. *)
From G12 Require Import GResidue.
From GCert Require Import Frame.
Set Default Goal Selector "!".
Open Scope nat_scope.

Lemma input_ok w : ginput w -> ok2 w.
Proof.
 intros [[_ X] Y]. split; [exact X|].
 unfold above. eapply Forall_impl;[|exact Y]. intros a [_ L]. exact L.
Qed.

(** After two lower calls the whole vector is large enough to start at 6. *)
Lemma two_fat j v : 1<=j -> ok2 v -> fat (f j (evalR j v 12)) 6.
Proof.
 intros J V. rewrite <- fpos by lia.
 pose proof (big_tail j J v V) as T. pose proof (f_length j v) as L.
 pose proof (big_grows j J (hd 4 v) (proj1 V)) as R.
 assert (H:rich (f j v) 2 6).
 { split;[lia|]. split.
   - rewrite first_f by lia. pose proof (ok2_hd _ V);lia.
   - exact (above_cut 8 (big j (hd 4 v)+2) _ ltac:(lia) T). }
 pose proof (rich_next j J (big_tail j J) _ 2 6 ltac:(lia) ltac:(lia) H).
 unfold fat. eapply rich_down;[apply Nat.le_refl| |eassumption].
 pose proof (big_grows j J 2 ltac:(lia));lia.
Qed.

Lemma prior_floor j v : 2<=j -> ginput v ->
 top j (hd 4 v/2-1) <= hd 4 (prior j v).
Proof.
 intros J V. set (a:=hd 4 v).
 assert (A:2<=a) by exact (proj2 (proj1 V)).
 pose proof (two_fat j (tl (tl v)) ltac:(lia) (ok2_tl v (input_ok v V))) as S0.
 pose proof (half a).
 pose proof (fat_it j ltac:(lia) (big_tail j ltac:(lia))
     (a/2-1) (a-2) _ 6 ltac:(lia) ltac:(lia) S0) as T.
 unfold prior. fold a. replace (a-1) with (S (a-2)) by lia. rewrite itr.
 destruct T as [D [U _]]. rewrite head4_same by exact D.
 exact U.
Qed.

Fixpoint descend (n:nat) (v:list nat) : list nat :=
 match n with 0 => v | S k => descend k (prior (k+2) v) end.
Definition K (j:nat) v := hd 4 (descend (j-2) v).
Lemma descend_mono n v : ginput v -> hd 4 v <= hd 4 (descend n v).
Proof.
 revert v. induction n as [|n I]; intros v V.
 - apply Nat.le_refl.
 - cbn [descend]. eapply Nat.le_trans;[|exact (I _ (valid_input _ (prior_valid (n+2) v V)))].
   eapply Nat.le_trans;[|exact (prior_floor (n+2) v ltac:(lia) V)].
   pose proof (top_lb (n+2) (hd 4 v/2-1) ltac:(lia)).
   pose proof (half (hd 4 v)). lia.
Qed.

Theorem K_floor j v : 3<=j -> ginput v ->
 top (j-1) (hd 4 v/2-1) <= K j v.
Proof.
 intros J V. unfold K. replace (j-2) with (S (j-3)) by lia.
 cbn [descend]. replace (j-3+2) with (j-1) by lia.
 eapply Nat.le_trans;[exact (prior_floor (j-1) v ltac:(lia) V)|].
 apply descend_mono,valid_input,prior_valid,V.
Qed.

Theorem age_gap H r0 K0 j r v :
  4<=H -> K0<=top H r0 -> H<j -> r0<=r ->
  ginput v -> margin r<=hd 4 v -> gap K0+2<=K j v.
Proof.
 intros HL X J R V M. eapply Nat.le_trans;[|apply K_floor;[lia|exact V]].
 eapply Nat.le_trans;[|apply (top_up H (j-1) _ _ ltac:(lia) ltac:(lia) (Nat.le_refl _))].
 pose proof (gap_inc _ _ X).
 pose proof (half (hd 4 v)). unfold margin in M.
 pose proof (gap_top H r0 (hd 4 v/2-1) ltac:(lia) ltac:(lia)). lia.
Qed.

(** The descent used by K is exactly the one in [prior_rule]. *)
Lemma descend_eq n v : ginput v ->
 GTwo.second (f (n+2) v) + 2*n = GTwo.second (f 2 (descend n v)).
Proof.
 revert v. induction n as [|n I];intros v V.
 - cbn [descend]. rewrite Nat.add_0_r. reflexivity.
 - change (GTwo.second (f (S (n+2)) v)+2*S n =
           GTwo.second (f 2 (descend n (prior (n+2) v)))).
   pose proof (prior_valid (n+2) v V) as U.
   rewrite prior_rule by (assumption || lia).
   specialize (I _ (valid_input _ U)).
   pose proof (second_min (n+2) _ ltac:(lia) U). lia.
Qed.
Lemma descend_input n v : ginput v -> ginput (descend n v).
Proof.
 revert v. induction n as [|n I]; intros v V; [exact V|].
 cbn [descend]. apply I,valid_input,prior_valid,V.
Qed.
Definition Y j v := hd 4 (tl (tl (descend (j-2) v))).
Theorem raw_pulse j v : 3<=j -> ginput v ->
  2<=Y j v /\ Nat.even (K j v)=true /\
  GTwo.second (f j v)+2*j+4 =
    40 * 2^(Nat.iter (K j v/2) pulse (Y j v)).
Proof.
 intros J V. pose proof (descend_input (j-2) v V) as U.
 set (w:=descend (j-2) v) in *.
 assert (Y0:2<=Y j v) by exact (proj2 (proj1 (ginput_tl _ (ginput_tl _ U)))).
 assert (E:Nat.even (K j v)=true) by exact (proj1 (proj1 U)).
 split; [exact Y0|]. split; [exact E|].
 apply Nat.even_spec in E. destruct E as [k E].
 assert (T:K j v/2=k) by (pose proof (half (K j v));lia).
 rewrite T. pose proof (descend_eq (j-2) v V) as D.
 replace (j-2+2) with j in D by lia. fold w in D.
 rewrite (f_positive 2 w ltac:(lia)),(evalR_two w k E) in D.
 unfold GTwo.second at 2 in D. cbn [tl hd] in D.
 unfold Y in Y0 |- *. fold w in Y0 |- *. rewrite Nat.iter_succ in D.
 set (y:=Nat.iter k pulse (hd 4 (tl (tl w)))) in *.
 unfold pulse at 1 in D. pose proof (Nat.pow_nonzero 2 y ltac:(lia)). lia.
Qed.

Lemma pulse_exp j v : 3<=j -> ginput v ->
 50*K j v<=Nat.iter (K j v/2) pulse (Y j v).
Proof.
 intros J V. destruct (raw_pulse j v J V) as [Y0 [E _]].
 apply Nat.even_spec in E. destruct E as [k E].
 pose proof (half (K j v)).
 pose proof (pulse_iters (K j v/2) (Y j v) Y0). lia.
Qed.

Lemma top_big j r : 1<=j -> 1<=r -> big j 2<=top j r.
Proof.
 intros J R. eapply Nat.le_trans;[|apply (top_up j j 1 r J ltac:(lia) R)].
 change (big j 2<=big j 6). apply big_inc;lia.
Qed.
Lemma K_big j r v : 3<=j -> ginput v -> margin r<=hd 4 v ->
 big (j-1) 2<=K j v.
Proof.
 intros J V M. eapply Nat.le_trans;[|apply K_floor;assumption].
 pose proof (margin_lb r). pose proof (half (hd 4 v)). apply top_big;lia.
Qed.
Theorem seed_ceiling j r v : 3<=j -> ginput v -> margin r<=hd 4 v ->
 K j v<=GTwo.second (f j v).
Proof.
 intros J V M. pose proof (K_big j r v J V M).
 pose proof (big_head (j-1) ltac:(lia)).
 pose proof (pulse_exp j v J V).
 destruct (raw_pulse j v J V) as [_ [_ D]].
 pose proof (Nat.pow_gt_lin_r 2 (Nat.iter (K j v/2) pulse (Y j v)) ltac:(lia)).
 lia.
Qed.

(** Structural pulse inputs for the residue calculation. *)

Definition deep x :=
  exists a n, 2<=a /\ 220<=n /\ x=Nat.iter n pulse a.
Definition third (v:list nat) := hd 4 (tl (tl v)).

Lemma f2_input v : ginput v -> ginput (f 2 v).
Proof.
  intros V. apply valid_input. rewrite f_positive by lia. apply evalR_ready,V.
Qed.

Lemma f2_second v : ginput v -> 1024<=GTwo.second (f 2 v).
Proof.
  intros V. pose proof (ginput_tl _ (ginput_tl _ V)) as [[_ Y0] _].
  destruct V as [[E H] _]. apply Nat.even_spec in E. destruct E as [k E].
  rewrite f_positive by lia. rewrite (evalR_two v k E).
  unfold GTwo.second. cbn [tl hd]. rewrite Nat.iter_succ.
  pose proof (pulse_iters k _ Y0).
  pose proof (Nat.pow_gt_lin_r 2 (Nat.iter k pulse (hd 4 (tl (tl v)))) ltac:(lia)).
  unfold pulse at 1. lia.
Qed.

Lemma f2_head v : ginput v -> 1022<=hd 4 (f 2 (f 2 v)).
Proof.
  intros V. pose proof (f2_second v V) as H.
  rewrite head4_same by (rewrite f_length;lia).
  rewrite f_head by (rewrite ?f_length;lia). lia.
Qed.

Lemma f2_deep v : ginput v -> 1022<=hd 4 v ->
  deep (GTwo.second (f 2 v)) /\ deep (third (f 2 v)-2).
Proof.
  intros V H. pose proof (ginput_tl _ (ginput_tl _ V)) as [[_ Y0] T].
  pose proof (good_hd _ T) as [_ F].
  destruct V as [[E _] _]. apply Nat.even_spec in E. destruct E as [k E].
  rewrite f_positive by lia. rewrite (evalR_two v k E).
  unfold GTwo.second,third. cbn [tl hd].
  split.
  - exists (hd 4 (tl (tl v))), (S k). repeat split;lia.
  - exists (hd 4 (tl (tl (tl v)))-2), (S k). repeat split;lia.
Qed.

Lemma prior2_deep w : ginput w -> 6<=hd 4 w ->
  deep (hd 4 (prior 2 w)+2) /\ deep (third (prior 2 w)-2).
Proof.
  intros W H. unfold prior.
  replace (hd 4 w-1) with (S (S (S (S (hd 4 w-5))))) by lia.
  rewrite !Nat.iter_succ.
  set (v:=Nat.iter (hd 4 w-5) (f 2) (evalR 2 (tl (tl w)) 12)).
  assert (V:ginput v).
  { apply valid_input,iter_f_valid,evalR_ready,ginput_tl,ginput_tl,W. }
  pose proof (f2_input v V) as V1.
  pose proof (f2_input _ V1) as V2.
  pose proof (f2_input _ V2) as V3.
  pose proof (f2_deep _ V2 (f2_head v V)) as [A _].
  pose proof (f2_deep _ V3 (f2_head _ V1)) as [_ B].
  split;[|exact B].
  rewrite head4_same by (rewrite f_length;lia).
  rewrite f_head by (rewrite ?f_length;lia).
  rewrite Nat.sub_add by (pose proof (f2_second _ V2);lia).
  exact A.
Qed.

Lemma descend_two n v : ginput v ->
  exists w, ginput w /\ descend (n+2) v=prior 2 (prior 3 w).
Proof.
  revert v. induction n as [|n I]; intros v V.
  - exists v. split;[exact V|reflexivity].
  - change (exists w, ginput w /\ descend (n+2) (prior (n+2+2) v)=prior 2 (prior 3 w)).
    apply I,valid_input,prior_valid,V.
Qed.

Theorem stabilized_inputs j v : 4<=j -> ginput v ->
  deep (K j v+2) /\ deep (Y j v-2).
Proof.
  intros J V. unfold K,Y.
  replace (j-2) with (j-4+2) by lia.
  destruct (descend_two (j-4) v V) as [w [W T]]. rewrite T.
  apply prior2_deep.
  - apply valid_input,prior_valid,W.
  - pose proof (prior_floor 3 w ltac:(lia) W).
    pose proof (top_lb 3 (hd 4 w/2-1) ltac:(lia)). lia.
Qed.

Lemma pulse_even x : exists a, pulse x=2*a.
Proof.
  exists (20*2^x-4). unfold pulse.
  pose proof (Nat.pow_nonzero 2 x ltac:(lia)). lia.
Qed.

Lemma power_two a : exists b, 2^(2*a)=3*b+1.
Proof.
  induction a as [|a [b H]].
  - exists 0. reflexivity.
  - exists (4*b+1). replace (2*S a) with (2*a+2) by lia.
    rewrite Nat.pow_add_r,H. change (2^2) with 4. lia.
Qed.

Lemma pulse_six a : exists b, pulse (2*a)=6*b+2.
Proof.
  destruct (power_two a) as [b H]. exists (20*b+5). unfold pulse. lia.
Qed.

Lemma power_six a : exists b, 2^(6*a+2)=18*b+4.
Proof.
  induction a as [|a [b H]].
  - exists 0. reflexivity.
  - exists (64*b+14). replace (6*S a+2) with (6*a+2+6) by lia.
    rewrite Nat.pow_add_r,H. change (2^6) with 64. lia.
Qed.

Lemma pulse_class a : exists b, pulse (6*a+2)=144*(b+1)+8.
Proof.
  destruct (power_six a) as [b H]. exists (5*b). unfold pulse. lia.
Qed.

Theorem phase_class j v : 4<=j -> ginput v ->
  exists b, K j v=144*(b+1)+6 /\ K j v-42=36*(4*b+3).
Proof.
  intros J V.
  destruct (stabilized_inputs j v J V) as [[x [m [_ [M E]]]] _].
  replace m with (S (S (S (m-3)))) in E by lia.
  rewrite !Nat.iter_succ in E.
  destruct (pulse_even (Nat.iter (m-3) pulse x)) as [a A].
  destruct (pulse_six a) as [c C].
  destruct (pulse_class c) as [b B].
  rewrite A,C,B in E. exists b. split;lia.
Qed.

(** A finite exact valuation argument. No p-adic types are required. *)
From Coq Require Import Ring ArithRing.

Lemma pulse_identity x : pulse x+8=40*2^x.
Proof. unfold pulse. pose proof (Nat.pow_nonzero 2 x ltac:(lia)). lia. Qed.
Lemma pulse_four x : exists a, pulse x=4*a.
Proof.
  exists (10*2^x-2). pose proof (pulse_identity x).
  pose proof (Nat.pow_nonzero 2 x ltac:(lia)). lia.
Qed.
Lemma power_four a : exists b, 2^(4*a)=5*b+1.
Proof.
  induction a as [|a [b H]].
  - exists 0. reflexivity.
  - exists (16*b+3). replace (4*S a) with (4*a+4) by lia.
    rewrite Nat.pow_add_r,H. change (2^4) with 16. lia.
Qed.

Definition lift m z := 2*m*z^2 + 10*m^2*z^3 + 25*m^3*z^4 + 25*m^4*z^5.

Lemma binom m z : (1+5*m*z)^5=1+25*m*(z+5*lift m z).
Proof. unfold lift. rewrite !Nat.pow_succ_r', !Nat.pow_0_r. ring. Qed.

Lemma power16_five n : exists b,
    16^(5^n)=1+5*(5^n)*(5*b+3).
Proof.
  induction n as [|n [b H]].
  - exists 0. reflexivity.
  - exists (b+lift (5^n) (5*b+3)).
    replace (5^S n) with (5^n*5) by (rewrite Nat.pow_succ_r';ring).
    rewrite Nat.pow_mul_r,H,binom. ring.
Qed.

Lemma pow_unit m z b : exists w,
    (1+5*m*(5*z+3))^(5*b+1)=1+5*m*(5*w+3).
Proof.
  induction b as [|b [u U]].
  - exists z. change (5*0+1) with 1. rewrite Nat.pow_1_r. reflexivity.
  - set (c:=5*z+3+5*lift m (5*z+3)).
    exists (u+c+5*m*c*(5*u+3)).
    replace (5*S b+1) with (5*b+1+5) by lia.
    rewrite Nat.pow_add_r,U,binom. fold c. ring.
Qed.

Lemma pow_unit2 k b : exists w,
    2^(4*5^k*(5*b+1))=1+5*5^k*(5*w+3).
Proof.
  destruct (power16_five k) as [z H].
  rewrite !Nat.pow_mul_r. change (2^4) with 16.
  rewrite H. apply pow_unit.
Qed.

Lemma later_pulse y k b : (exists t,y=4*t) ->
  exists d, pulse (y+4*5^k*(5*b+1)) = pulse y + 4*5^(k+2)*(5*d+1).
Proof.
  intros [t T]. destruct (power_four t) as [s S0].
  destruct (pow_unit2 k b) as [w W].
  exists (10*s*w+6*s+2*w+1).
  apply Nat.add_cancel_r with (p:=8).
  rewrite Nat.add_shuffle0, !pulse_identity.
  rewrite Nat.pow_add_r,W,T,S0,Nat.pow_add_r. change (5^2) with 25. ring.
Qed.

Lemma pulse_defect n y : (exists t,y=4*t) ->
  exists b, Nat.iter (S n) pulse (y+2) =
    Nat.iter (S n) pulse y + 4*5^(2*n+1)*(5*b+1).
Proof.
  intros Y0. induction n as [|n [b B]].
  - destruct Y0 as [t T]. destruct (power_four t) as [s S0].
    exists (6*s+1).
    change (pulse (y+2) = pulse y + 4*5*(5*(6*s+1)+1)).
    apply Nat.add_cancel_r with (p:=8).
    rewrite Nat.add_shuffle0, !pulse_identity.
    rewrite Nat.pow_add_r,T,S0. change (2^2) with 4. ring.
  - rewrite Nat.iter_succ, B. rewrite (Nat.iter_succ (S n) nat pulse y).
    replace (2*S n+1) with (2*n+1+2) by lia.
    apply later_pulse. rewrite Nat.iter_succ. apply pulse_four.
Qed.

Theorem exact_defect j v : 4<=j -> ginput v ->
  exists b, GTwo.second (f j v)+2*j+4 =
    Nat.iter (S (K j v/2)) pulse (Y j v-2) + 8 + 5^(K j v+1)*(20*b+4).
Proof.
  intros J V.
  destruct (raw_pulse j v ltac:(lia) V) as [Y0 [E H]].
  destruct (stabilized_inputs j v J V) as [_ [x [m [_ [M C]]]]].
  assert (Y4:exists t,Y j v-2=4*t).
  { rewrite C. destruct m;[lia|]. rewrite Nat.iter_succ. apply pulse_four. }
  destruct (pulse_defect (K j v/2) _ Y4) as [b B].
  rewrite Nat.sub_add in B by exact Y0.
  apply Nat.even_spec in E. destruct E as [k E].
  pose proof (half (K j v)).
  replace (2*(K j v/2)+1) with (K j v+1) in B by lia.
  exists b. rewrite H, <-pulse_identity, <-Nat.iter_succ, B. ring.
Qed.

(** All sufficiently deep centers agree, independently of the starting value. *)
Lemma scaled_binom a u n : exists d, (1+a*u)^n=1+a*d.
Proof.
  induction n as [|n [b B]].
  - exists 0. rewrite Nat.pow_0_r. ring.
  - exists (u+b+a*b*u). rewrite Nat.pow_succ_r',B. ring.
Qed.

Lemma power4_scaled k b : exists w,
    2^(4*5^k*b)=1+5*5^k*w.
Proof.
  destruct (power16_five k) as [z H].
  rewrite !Nat.pow_mul_r. change (2^4) with 16.
  rewrite H. apply scaled_binom.
Qed.

Lemma pulse_contract y k b :
  exists d, pulse (y+4*5^k*b)=pulse y+4*5^(k+2)*d.
Proof.
  destruct (power4_scaled k b) as [w W].
  exists (2*2^y*w). apply Nat.add_cancel_r with (p:=8).
  rewrite Nat.add_shuffle0,!pulse_identity.
  rewrite Nat.pow_add_r,W,Nat.pow_add_r. change (5^2) with 25. ring.
Qed.

Lemma pulse_uniform n x :
  exists b, Nat.iter (S n) pulse x = Nat.iter (S n) pulse 0 + 4*5^(2*n)*b.
Proof.
  induction n as [|n [b B]].
  - exists (10*(2^x-1)). change (pulse x=32+4*1*(10*(2^x-1))).
    pose proof (pulse_identity x).
    pose proof (Nat.pow_nonzero 2 x ltac:(lia)). lia.
  - rewrite Nat.iter_succ,B. rewrite (Nat.iter_succ (S n) nat pulse 0).
    replace (2*S n) with (2*n+2) by lia. apply pulse_contract.
Qed.

Theorem pulse_center n m x : S n<=m ->
  exists b, Nat.iter m pulse x = Nat.iter (S n) pulse 0 + 4*5^(2*n)*b.
Proof.
  intros H. replace m with (S n+(m-S n)) by lia.
  rewrite Nat.iter_add. apply pulse_uniform.
Qed.

Theorem seed_center j v : 4<=j -> ginput v ->
  exists a b, K j v+2=Nat.iter 220 pulse 0 + 4*5^438*a /\
              Y j v-2=Nat.iter 220 pulse 0 + 4*5^438*b.
Proof.
  intros J V.
  destruct (stabilized_inputs j v J V) as
      [[x [n [_ [N E]]]] [y [m [_ [M F]]]]].
  destruct (pulse_center 219 n x N) as [a A].
  destruct (pulse_center 219 m y M) as [b B].
  exists a,b. rewrite E,F. split;[exact A|exact B].
Qed.

Theorem valuation_center j v : 4<=j -> ginput v ->
  exists b d, GTwo.second (f j v)+2*j+4 =
    Nat.iter (S (K j v/2+220)) pulse 0 + 8 +
    5^(K j v+1)*(20*b+4) + 4*5^(K j v+440)*d.
Proof.
  intros J V.
  destruct (exact_defect j v J V) as [b B].
  destruct (stabilized_inputs j v J V) as [_ [y [m [_ [M F]]]]].
  destruct (raw_pulse j v ltac:(lia) V) as [_ [E _]].
  apply Nat.even_spec in E. destruct E as [k E].
  pose proof (half (K j v)).
  rewrite F, <-Nat.iter_add in B.
  destruct (pulse_center (K j v/2+220) (S (K j v/2)+m) y ltac:(lia)) as [d D].
  replace (2*(K j v/2+220)) with (K j v+440) in D by lia.
  exists b,d. rewrite B,D. ring.
Qed.

(** Once sufficient pulse depth is reached, normalized defects evolve by
    multiplication by a constant, to the stated precision. *)
From Coq Require Import Ring ArithRing.

Fixpoint deriv (k:nat) :=
  match k with
  | O => 3
  | S m => deriv m + 5*lift (5^m) (deriv m)
  end.

Lemma deriv_pow k : 16^(5^k)=1+5*5^k*deriv k.
Proof.
  induction k as [|k I].
  - reflexivity.
  - change (16^(5^S k)=1+5*5^S k*(deriv k+5*lift (5^k) (deriv k))).
    replace (5^S k) with (5^k*5) by (rewrite Nat.pow_succ_r';ring).
    rewrite Nat.pow_mul_r,I,binom. ring.
Qed.

Lemma deriv_one k : exists b, deriv k=3+5*b.
Proof.
  induction k as [|k [b B]].
  - exists 0. reflexivity.
  - exists (b+lift (5^k) (deriv k)).
    cbn [deriv].
    rewrite B. ring.
Qed.

Lemma deriv_step k : exists b, deriv (S k)=deriv k+5^k*b.
Proof.
  set (x:=deriv k).
  exists (5*(2*x^2+10*5^k*x^3+25*(5^k)^2*x^4+25*(5^k)^3*x^5)).
  cbn [deriv]. fold x. unfold lift.
  set (m:=5^k). rewrite !Nat.pow_succ_r',!Nat.pow_0_r. ring.
Qed.

Lemma deriv_tail k m : k<=m -> exists b, deriv m=deriv k+5^k*b.
Proof.
  intros H. induction H as [|u H [a A]].
  - exists 0. ring.
  - destruct (deriv_step u) as [b B]. exists (a+5^(u-k)*b).
    rewrite B,A. replace (5^u) with (5^k*5^(u-k)) by (rewrite <-Nat.pow_add_r;f_equal;lia).
    ring.
Qed.

Lemma first_order s z n : exists r,
  (1+s*z)^n=1+s*(z*n+s*r).
Proof.
  induction n as [|n [r R]].
  - exists 0. rewrite Nat.pow_0_r. ring.
  - exists (r+z*(z*n+s*r)).
    rewrite Nat.pow_succ_r',R. replace (S n) with (n+1) by lia. ring.
Qed.

Lemma first_order_two m n : exists r,
  2^(4*5^m*n)=1+(5*5^m)*(deriv m*n+5*5^m*r).
Proof.
  rewrite !Nat.pow_mul_r. change (2^4) with 16. rewrite deriv_pow.
  apply first_order.
Qed.

Definition slope t := 2*2^(Nat.iter (S t) pulse 0)*deriv (2*t+1).

Lemma slope_one t : exists w, slope t=1+5*w.
Proof.
  destruct (deriv_one (2*t+1)) as [b B].
  destruct (pulse_four (Nat.iter t pulse 0)) as [a A].
  destruct (power_four a) as [s S0].
  exists (1+6*s+2*b+10*s*b). unfold slope.
  rewrite B,Nat.iter_succ,A,S0. ring.
Qed.

Lemma slope_constant t n y : t<=n -> exists u,
  2*2^(Nat.iter (S n) pulse y)*deriv (2*n+1) = slope t+5^(2*t+1)*u.
Proof.
  intros T.
  destruct (pulse_center t (S n) y ltac:(lia)) as [d D].
  destruct (power4_scaled (2*t) d) as [w W].
  destruct (deriv_tail (2*t+1) (2*n+1) ltac:(lia)) as [z Z].
  exists (2*2^(Nat.iter (S t) pulse 0)*(z+w*(deriv (2*t+1)+5^(2*t+1)*z))).
  unfold slope. rewrite D,Nat.pow_add_r,W,Z.
  rewrite (Nat.pow_add_r 5 (2*t) 1),Nat.pow_1_r. ring.
Qed.

Definition defect n y u :=
   Nat.iter (S n) pulse (y+2) = Nat.iter (S n) pulse y + 4*5^(2*n+1)*u.

Lemma next_defect n y u : defect n y u ->
  exists r, defect (S n) y
    (2*2^(Nat.iter (S n) pulse y)*deriv (2*n+1)*u+5^(2*n+1)*r).
Proof.
  unfold defect. intros U.
  destruct (first_order_two (2*n+1) u) as [b B].
  exists (10*2^(Nat.iter (S n) pulse y)*b).
  rewrite Nat.iter_succ,U,(Nat.iter_succ (S n) nat pulse y).
  replace (2*S n+1) with (2*n+1+2) by lia.
  apply Nat.add_cancel_r with (p:=8).
  rewrite Nat.add_shuffle0,!pulse_identity.
  rewrite Nat.pow_add_r,B,(Nat.pow_add_r 5 (2*n+1) 2).
  change (5^2) with 25. ring.
Qed.

Theorem linear_tail t k y u : defect t y u ->
  exists r, defect (t+k) y ((slope t)^k*u+5^(2*t+1)*r).
Proof.
  intros U. induction k as [|k [b B]].
  - exists 0. rewrite Nat.add_0_r,Nat.pow_0_r,Nat.mul_0_r,Nat.add_0_r,Nat.mul_1_l. exact U.
  - destruct (next_defect _ _ _ B) as [c C].
    destruct (slope_constant t (t+k) y ltac:(lia)) as [a A].
    exists ((slope t)*b+a*(slope t^k*u+5^(2*t+1)*b)+5^(2*k)*c).
    rewrite Nat.add_succ_r,Nat.pow_succ_r'.
    rewrite A in C.
    replace (5^(2*(t+k)+1)) with (5^(2*t+1)*5^(2*k)) in C
      by (rewrite <-Nat.pow_add_r;f_equal;lia).
    match type of C with defect _ _ ?rhs => replace rhs with
      (slope t*slope t^k*u + 5^(2*t+1)*(slope t*b+a*(slope t^k*u+5^(2*t+1)*b)+5^(2*k)*c)) in C by ring end.
    exact C.
Qed.

Lemma slope_cycle t m : exists b, slope t ^ (5^m) = 1 + 5*5^m*b.
Proof.
  induction m as [|m [a A]].
  - destruct (slope_one t) as [w W]. exists w.
    rewrite Nat.pow_0_r,Nat.pow_1_r,W. ring.
  - exists (a+5*lift (5^m) a).
    replace (5^S m) with (5^m*5) by (rewrite Nat.pow_succ_r';ring).
    rewrite Nat.pow_mul_r,A,binom. ring.
Qed.

Theorem truncated_tail t h e y u : defect t y u ->
  exists r, defect (t+(e+5^(2*t)*h)) y ((slope t)^e*u+5^(2*t+1)*r).
Proof.
  intros U.
  destruct (linear_tail t (e+5^(2*t)*h) y u U) as [r R].
  destruct (slope_cycle t (2*t)) as [b B].
  destruct (scaled_binom (5*5^(2*t)) b h) as [a A].
  exists (slope t^e*a*u+r).
  rewrite (Nat.pow_add_r (slope t) e (5^(2*t)*h)),(Nat.pow_mul_r (slope t) (5^(2*t)) h),B,A in R.
  replace (slope t^e*(1+5*5^(2*t)*a)*u+5^(2*t+1)*r) with
    (slope t^e*u+5^(2*t+1)*(slope t^e*a*u+r)) in R
    by (rewrite (Nat.pow_add_r 5 (2*t) 1),Nat.pow_1_r;ring).
  exact R.
Qed.

Theorem finite_formula j v t e h u :
  4<=j -> ginput v -> K j v/2=t+(e+5^(2*t)*h) ->
  defect t (Y j v-2) u ->
  exists r d, GTwo.second (f j v)+2*j+4 =
    Nat.iter (S (K j v/2+220)) pulse 0 + 8 +
    5^(K j v+1)*(4*(slope t^e*u+5^(2*t+1)*r)) + 4*5^(K j v+440)*d.
Proof.
  intros J V T U.
  destruct (truncated_tail t h e (Y j v-2) u U) as [r R].
  rewrite <-T in R. unfold defect in R.
  destruct (raw_pulse j v ltac:(lia) V) as [Y0 [E H]].
  rewrite Nat.sub_add in R by exact Y0.
  destruct (stabilized_inputs j v J V) as [_ [y [m [_ [M F]]]]].
  apply Nat.even_spec in E. destruct E as [k E].
  pose proof (half (K j v)).
  rewrite F, <-Nat.iter_add in R.
  destruct (pulse_center (K j v/2+220) (S (K j v/2)+m) y ltac:(lia)) as [d D].
  replace (2*(K j v/2+220)) with (K j v+440) in D by lia.
  replace (2*(K j v/2)+1) with (K j v+1) in R by lia.
  exists r,d. rewrite H,<-pulse_identity,<-Nat.iter_succ,R,D. ring.
Qed.

(** The finite rows and choice of exponents are checked separately.
    Integer leading coefficients are those after multiplication by M.
    D permits a rational constant c/D in a lifted comparison. *)
From Coq Require Import ZArith Lia List.
Import ListNotations.
Open Scope Z_scope.

Definition rows := list (Z*Z).
Fixpoint mass (r:rows) : Z :=
  match r with [] => 0 | (b,x)::u => Z.abs b + mass u end.
Fixpoint total (r:rows) : Z :=
  match r with [] => 0 | (b,x)::u => b*x + total u end.

Lemma envelope (r:rows) q T :
  0<=q -> Forall (fun bx => q*Z.abs(snd bx)<=T) r ->
  q*Z.abs(total r) <= mass r*T.
Proof.
  intros Q R. induction R as [|[b x] u L _ I].
  - cbn. rewrite Z.mul_0_r. lia.
  - cbn [snd] in L. cbn [mass total].
    eapply Z.le_trans.
    + apply Z.mul_le_mono_nonneg_l; [exact Q|apply Z.abs_triangle].
    + rewrite Z.abs_mul.
      pose proof (Z.mul_le_mono_nonneg_l _ _ (Z.abs b) (Z.abs_nonneg b) L).
      nia.
Qed.

Theorem old_coordinate u v y :
    0<=u -> 2^2047*u<=v -> Z.abs y<=2^34*u ->
    2^2013*Z.abs y<=v.
Proof. intros. lia. Qed.

Theorem output_bound (r:rows) U D M c y :
    1<=U -> 0<D -> 0<M ->
    Forall (fun bx => Z.abs (snd bx)<=U) r ->
    Z.abs c + D*mass r <= D*M*2^32 ->
    D*M*y = c + D*total r ->
    Z.abs y <= 2^32 * U.
Proof.
  intros H J K R W E.
  assert (T: Z.abs (total r)<=mass r*U).
  { pose proof (envelope r 1 U ltac:(lia)) as T.
    rewrite Z.mul_1_l in T. apply T.
    eapply Forall_impl; [|exact R]. intros [b x] A. lia. }
  apply (Z.mul_le_mono_pos_l _ _ (D*M) ltac:(nia)).
  replace (D*M*Z.abs y) with (Z.abs (D*M*y))
    by (rewrite Z.abs_mul, (Z.abs_eq (D*M) ltac:(nia));reflexivity).
  rewrite E. eapply Z.le_trans; [apply Z.abs_triangle|].
  rewrite Z.abs_mul, (Z.abs_eq D ltac:(lia)).
  pose proof (Z.abs_nonneg c). nia.
Qed.

Lemma leading (r:rows) q T D c k :
    0<q -> q<=T -> 0<D -> k<>0 ->
    Forall (fun bx => q*Z.abs(snd bx)<=T) r ->
    Z.abs c + D*mass r < D*q ->
    (0 < k -> 0 < D*k*T + c + D*total r) /\
    (k < 0 -> D*k*T + c + D*total r < 0).
Proof.
  intros Q L J K R W.
  pose proof (envelope r q T ltac:(lia) R) as H.
  assert (B: Z.abs(c + D*total r) < D*T).
  { apply (Z.mul_lt_mono_pos_l q _ _ Q).
    eapply Z.le_lt_trans.
    - apply Z.mul_le_mono_nonneg_l; [lia|apply Z.abs_triangle].
    - rewrite Z.abs_mul,(Z.abs_eq D ltac:(lia)).
      pose proof (Z.abs_nonneg c). nia. }
  pose proof (Z.abs_le (c + D*total r) (D*T-1)) as A.
  assert (B0: -(D*T-1)<=c+D*total r<=D*T-1) by (apply A;lia).
  split;intros;nia.
Qed.

Theorem phase_sign (r:rows) T D c k :
    2^2013<=T -> 0<D -> k<>0 ->
    Forall (fun bx => 2^2013*Z.abs(snd bx)<=T) r ->
    Z.abs c + D*mass r < D*2^1460 ->
    (0 < k -> 0 < D*k*T + c + D*total r) /\
    (k < 0 -> D*k*T + c + D*total r < 0).
Proof. intros. apply (leading r (2^2013));lia || assumption. Qed.

Theorem surge_threshold A qold q r :
   0<=r -> 16*r+8*2048+128<=A -> A>=8*qold -> 8*q>=7*A ->
   q-2>=2*(r+2*qold+4)+2*2048+32.
Proof. intros. lia. Qed.

Close Scope Z_scope.

Print Assumptions age_gap.
Print Assumptions raw_pulse.
Print Assumptions seed_ceiling.
Print Assumptions stabilized_inputs.
Print Assumptions phase_class.
Print Assumptions exact_defect.
Print Assumptions valuation_center.
Print Assumptions linear_tail.
Print Assumptions finite_formula.
Print Assumptions old_coordinate.
Print Assumptions output_bound.
Print Assumptions phase_sign.
Print Assumptions surge_threshold.
