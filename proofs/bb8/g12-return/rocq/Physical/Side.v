(* maxilism | CC BY 4.0 *)
(** The two remaining primes of the chart modulus.  Keep the denominator
    in each signed row explicit.  The low rows only need a fixed
    precision.  Only the scalar loses binary digits at each step. *)
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
From Physical Require Export SideInit.
From Residue Require Import Active Connect Projections.
Set Default Goal Selector "!".
Open Scope Z_scope.

Definition side_fixed k x y :=
  exists r, deep_row k r /\ (2^96*3^2)*(x-y)=total r.
Definition side_low k u :=
  forall i, exists r, shallow k r /\
    (2^96*3^2)*(5^35*(aden*Active.offset k u i-anum i*projection k u))=total r.
Definition side_bits k i := 4*Z.of_nat k-76*Z.of_nat i.
Definition side_state k i u :=
  C (2^side_bits k i) (projection k u) 0 /\ C (3^8) (projection k u) 0.

Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table Qz Mz
  prefixPlans ordinaryPlans exitPlans firstPlans dispatch
  f K Y pulse.
Lemma side_finite k : (150<=k)%nat ->
  exists t, center_for k = 40*(Qz+Mz*t).
Proof.
  intros L. pose proof (half k) as H.
  unfold center_for. rewrite Nat.iter_succ.
  replace (k/2+220)%nat with (258 + (k/2+220-258))%nat by lia.
  rewrite Nat.iter_add.
  destruct (pulse258 (Nat.iter (k/2+220-258) pulse 0%nat)) as [t T].
  exists t. rewrite T. ring.
Qed.
Lemma side_raw k j v : (150<=k)%nat -> (4<=j)%nat -> ginput v ->
  C (40*Mz) (Digits.raw j v - center_for k) 0.
Proof.
  intros L J V. destruct (side_finite _ L) as [t T].
  destruct (residue_upper j v ltac:(lia) V) as [s S].
  exists (s-t). unfold Digits.raw. rewrite T,!Nat2Z.inj_add,Nat2Z.inj_mul,S.
  change (Z.of_nat 4) with 4. change (Z.of_nat 2) with 2. ring.
Qed.
Lemma side_sum m r : Forall (fun bx => C m (snd bx) 0) r -> C m (total r) 0.
Proof.
  intros T. induction T as [|[a x] l [q E] _ [p F]].
  - apply reflC.
  - cbn [snd] in E. cbn [total]. exists (a*q+p). rewrite E,F. ring.
Qed.
Lemma side_shallow k r : (150<=k)%nat -> shallow k r -> C (40*Mz) (total r) 0.
Proof.
  intros L R. apply side_sum. eapply Forall_impl;[|exact R].
  intros z (j & v & J & V & E). rewrite E. exact (side_raw _ _ _ L J V).
Qed.
Lemma side_reduce a b x y : 0<=a<=b -> C (2^b) x y -> C (2^a) x y.
Proof.
  intros L. replace b with (b-a+a) by lia. rewrite Z.pow_add_r by lia. apply thinC.
Qed.
Lemma side_power t b : 0<=b<=Z.of_nat t -> C (2^b) (40*2^Z.of_nat t) 0.
Proof.
  intro H. apply (side_reduce _ (Z.of_nat t));[exact H|]. exists 40. ring.
Qed.
Lemma side_binary_center k : C (2^(50*Z.of_nat k)) (center_for k) 0.
Proof.
  unfold center_for. rewrite Nat.iter_succ.
  rewrite <- (Nat2Z.inj_add _ 8),pulse_identity,Nat2Z.inj_mul,Nat2Z.inj_pow.
  apply side_power.
  replace (k/2+220)%nat with (k/2+219+1)%nat by lia.
  rewrite Nat.iter_add.
  change (Nat.iter 1 pulse 0%nat) with 32%nat.
  pose proof (pulse_iters (k/2+219) 32 ltac:(lia)).
  pose proof (half k). lia.
Qed.
Lemma side_binary_raw k j v : (4<=j)%nat -> ginput v -> (k<=K j v)%nat ->
  C (2^(50*Z.of_nat k)) (Digits.raw j v - center_for k) 0.
Proof.
  intros J V L. unfold Digits.raw.
  destruct (raw_pulse j v ltac:(lia) V) as [_ [_ T]].
  rewrite T,Nat2Z.inj_mul,Nat2Z.inj_pow.
  replace 0 with (0-0) by ring. apply subC;[|apply side_binary_center].
  apply side_power. pose proof (pulse_exp j v ltac:(lia) V). lia.
Qed.
Lemma side_deep k r : deep_row k r -> C (2^(50*Z.of_nat k)) (total r) 0.
Proof.
  intros R. apply side_sum. eapply Forall_impl;[|exact R].
  intros z (j & v & J & V & L & E). rewrite E. apply side_binary_raw;auto;lia.
Qed.
Lemma side_odd k d x y : 0<=k -> Z.gcd 2 d=1 ->
  C (2^k) (d*x) (d*y) -> C (2^k) x y.
Proof.
  intros K0 D. revert k K0 x y.
  apply (Z.le_ind (fun k=>forall x y,C (2^k) (d*x) (d*y) -> C (2^k) x y)).
  - intros ? ? ->. reflexivity.
  - intros x y _. exists (x-y). rewrite Z.pow_0_r. ring.
  - intros k K0 IHk x y [q E]. rewrite Z.pow_succ_r in E |- * by assumption.
    assert (G:C 2 (d*x) (d*y)) by (exists (2^k*q);rewrite E;ring).
    destruct (coprimeC _ _ _ _ D G) as [p P].
    assert (H:C (2^k) (d*p) (d*0)).
    { exists q. apply (Z.mul_cancel_l _ _ 2 ltac:(lia)).
      rewrite P in E. replace (2*(d*p)) with (d*(y+2*p)-d*y) by ring. rewrite E. ring. }
    destruct (IHk _ _ H) as [t T]. exists t. rewrite P,T. ring.
Qed.

(** Dropping the fixed row denominator consumes 96 binary digits and
    two ternary ones. *)
Lemma side_uniform k x y r : (150<=k)%nat -> shallow k r ->
  (2^96*3^2)*(x-y)=total r -> C (8*sideMod) x y.
Proof.
  intros L S E.
  pose proof (side_shallow _ _ L S) as A.
  rewrite <-E in A.
  replace (40*Mz) with ((2^210*3^6*5^241)*((2^96*3^2)*(8*sideMod))) in A
    by (rewrite modulus_actual;unfold sideMod;vm_compute;reflexivity).
  destruct (thinC _ _ _ _ A) as [q Q].
  apply (cancelC (2^96*3^2));[lia|]. exists q.
  rewrite Z.add_0_l,Z.mul_sub_distr_l in Q. lia.
Qed.

Lemma side_fixedC k x y : (150<=k)%nat -> side_fixed k x y ->
  C (2^(50*Z.of_nat k-96)) x y /\ C (3^8) x y.
Proof.
  intros L (r & R & E). split.
  - pose proof (side_deep _ _ R) as A. rewrite <-E in A.
    replace (50*Z.of_nat k) with (96+(50*Z.of_nat k-96)) in A by lia.
    rewrite Z.pow_add_r in A by lia.
    apply (side_odd _ (3^2));[lia|reflexivity|].
    apply (cancelC (2^96));[lia|].
    destruct A as [q Q]. exists q. rewrite <-!Z.mul_assoc in Q |- *.
    rewrite Z.mul_sub_distr_l,Z.mul_sub_distr_l,Z.add_0_l in Q. lia.
  - assert (S: shallow k r).
    { eapply Forall_impl;[|exact R].
      intros z (j & v & J & V & _ & E0). exists j,v. auto. }
    apply (thinC (8*2^118)). replace (8*2^118*3^8) with (8*sideMod)
      by (unfold sideMod;ring). exact (side_uniform _ _ _ _ L S E).
Qed.

Lemma side_zero m a x : C m x 0 -> C m (a*x) 0.
Proof. intros [q E]. exists (a*q). rewrite E. ring. Qed.
Lemma side_carry k i u d a y :
  (150<=k)%nat -> 0<=d -> 0<=side_bits k i ->
  d+side_bits k i<=50*Z.of_nat k-96 ->
  Z.gcd 2 a=1 -> Z.gcd (3^8) (a*2^d)=1 ->
  side_fixed k (a*(2^d*projection k u)) y ->
  C (2^(d+side_bits k i)) y 0 -> C (3^8) y 0 ->
  side_state k i u.
Proof.
  intros L D B T A G R P Q.
  destruct (side_fixedC _ _ _ L R) as [F H]. split.
  - apply (cancelC (2^d));[apply Z.pow_nonzero;lia|].
    rewrite <-Z.pow_add_r by lia.
    apply (side_odd _ a);[lia|exact A|].
    rewrite !Z.mul_0_r. eapply transC;[|exact P].
    apply (side_reduce _ (50*Z.of_nat k-96));[lia|exact F].
  - apply (coprimeC _ (a*2^d));[exact G|].
    rewrite Z.mul_0_r,<-Z.mul_assoc.
    exact (transC _ _ _ _ H Q).
Qed.

Theorem side_start H v u : (4<=H)%nat -> ginput v ->
  let k:=K H v in
  side_fixed k (5^26*(2^56*projection k u)) (dnum*(Digits.raw H v-center_for k)) ->
  side_state k 0%nat u.
Proof.
  intros J V k R.
  destruct (phase_class _ _ J V) as [b [T _]]. fold k in T.
  apply (side_carry k 0%nat u 56 (5^26) _ ltac:(lia) ltac:(lia)
    ltac:(unfold side_bits;lia) ltac:(unfold side_bits;lia)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) R).
  - apply side_zero. apply (side_reduce _ (50*Z.of_nat k));
      [unfold side_bits;lia|apply side_binary_raw;auto;unfold k;lia].
  - apply side_zero. apply (thinC (40*2^424*5^240*3^8)).
    replace (40*2^424*5^240*3^8*3^8) with (40*Mz) by
      (rewrite modulus_actual;vm_compute;reflexivity).
    apply side_raw;auto;lia.
Qed.

Theorem side_step H v i b c : (4<=H)%nat -> ginput v -> (i<turns H v)%nat ->
  let k:=K H v in side_state k i b ->
  side_fixed k (5^36*(2^76*projection k c)) (lnum*projection k b) ->
  side_state k (S i) c.
Proof.
  intros J V I k [P Q] R.
  destruct (phase_period _ _ J V) as [T [N _]]. fold k in T.
  change (i<passes H v)%nat in I.
  apply (side_carry k (S i) c 76 (5^36) _ ltac:(lia) ltac:(lia)
    ltac:(unfold side_bits;lia) ltac:(unfold side_bits;lia)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) R).
  - replace (76+side_bits k (S i)) with (side_bits k i) by
      (unfold side_bits;lia). apply side_zero;exact P.
  - apply side_zero;exact Q.
Qed.


(** One extra factor of eight is sufficient to cancel aden. *)
Lemma side_join x : C (2^121) x 0 -> C (3^8) x 0 -> C (8*sideMod) x 0.
Proof.
  intros [a A] B. rewrite Z.add_0_l in A. rewrite A in B.
  assert (T:C (3^8) a 0).
  { apply (coprimeC _ (2^121));[vm_compute;reflexivity|].
    rewrite Z.mul_0_r. exact B. }
  destruct T as [b T]. exists b. rewrite A,T.
  replace (8*sideMod) with (2^121*3^8) by (unfold sideMod;vm_compute;reflexivity).
  ring.
Qed.

Lemma side_coord k u : (150<=k)%nat -> C (8*sideMod) (projection k u) 0 ->
  side_low k u -> forall i, C sideMod (Active.offset k u i) 0.
Proof.
  intros L P R i. destruct (R i) as (r & S & E).
  pose proof (side_uniform _ _ 0 _ L S
    ltac:(rewrite Z.sub_0_r;exact E)) as A.
  assert (T:C (8*sideMod) (aden*Active.offset k u i) (anum i*projection k u)).
  { apply (coprimeC _ (5^35));[vm_compute;reflexivity|].
    destruct A as [q Q]. exists q. rewrite Z.mul_sub_distr_l in Q. lia. }
  pose proof (transC _ _ _ _ T (side_zero _ _ _ P)) as B.
  apply (coprimeC _ 3500060323963);[vm_compute;reflexivity|].
  apply (cancelC 8);[lia|].
  rewrite !Z.mul_0_r,Z.mul_assoc.
  exact B.
Qed.

Lemma side_finish k u : (150<=k)%nat ->
  (forall i, C sideMod (Active.offset k u i) 0) -> other_primes u.
Proof.
  intros L T.
  destruct (T cx) as [x X0],(T ch) as [h H0],(T cj) as [j J0].
  unfold Active.offset in X0,H0,J0. unfold other_primes,xinput,hinput,jinput.
  split;[exists x;lia|]. split;[exists h;lia|].
  destruct (side_finite _ L) as [t F].
  assert (A:center_for k/2=20*(Qz+Mz*t)).
  { rewrite F. replace (40*(Qz+Mz*t)) with (20*(Qz+Mz*t)*2) by ring.
    rewrite Z.div_mul by lia. reflexivity. }
  assert (B:Mz=sideMod*(2^306*3^8*5^240)).
  { rewrite modulus_actual. unfold sideMod. vm_compute;reflexivity. }
  exists (j+20*(2^306*3^8*5^240)*t).
  rewrite A,B in J0. rewrite !Z.mul_add_distr_l in J0 |- *. lia.
Qed.

Theorem side_other H v i u : (4<=H)%nat -> ginput v -> (i<=turns H v)%nat ->
  let k:=K H v in side_state k i u -> side_low k u -> other_primes u.
Proof.
  intros J V I k [P Q] R.
  destruct (phase_period _ _ J V) as [T [N _]]. fold k in T.
  change (i<=passes H v)%nat in I.
  apply (side_finish k);[lia|]. apply side_coord;[lia| |exact R].
  apply side_join;[|exact Q].
  apply (side_reduce _ (side_bits k i));[unfold side_bits;lia|exact P].
Qed.
