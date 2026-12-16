(* maxilism | CC BY 4.0 *)
(** Soundness of the finite signed checks. *)
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses.
From Physical Require Export RowsCalc.
From Residue Require Import Active Connect Projections.
Set Default Goal Selector "!".
Open Scope Z_scope.

Definition err1RB k := center_for k/2 - 20*Qz.
Lemma center1RB k : 2*(center_for k/2) = center_for k.
Proof.
  unfold center_for. rewrite Nat.iter_succ.
  destruct (pulse_even (Nat.iter (k/2+220) pulse 0%nat)) as [a A].
  rewrite A,Nat2Z.inj_mul. change (Z.of_nat 2) with 2.
  replace (2*Z.of_nat a+8) with ((Z.of_nat a+4)*2) by ring.
  rewrite Z.div_mul by lia. ring.
Qed.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans dispatch launch
  Qz Mz scale1RB center_for aden anum dnum lnum.

Lemma slot1RB k t : raw1RB t - center_for k = denom1RB*t - 2*err1RB k.
Proof.
  unfold raw1RB,denom1RB,err1RB. pose proof (center1RB k). lia.
Qed.
Lemma read1RB k y x l b : output1RB y x l b ->
  number l (scalar1RB y x) + 15*err1RB k = projection k b.
Proof.
  intros (X0 & H0 & J0 & A). unfold scalar1RB,linear1RB.
  rewrite offset_ok,!ladd_ok,!scale_ok,X0,H0,J0,A.
  unfold err1RB,xinput,hinput,jinput,projection. ring.
Qed.
Lemma read_axis1RB k y x l b i : output1RB y x l b ->
  number l (axis1RB y x i) + slope1RB i *err1RB k = Active.offset k b i.
Proof.
  intros (X0 & H0 & J0 & A). destruct i; cbn [axis1RB slope1RB];
  rewrite offset_ok; rewrite ?X0,?H0,?J0,?A;
  unfold err1RB,xinput,hinput,jinput,Active.offset; ring.
Qed.
Lemma read_delay1RB l z f : number (l++z) (delay1RB (length l) f) = number z f.
Proof.
  induction l as [|a l I];[reflexivity|]. cbn [app length delay1RB].
  rewrite lift_ok. exact I.
Qed.

Lemma expand1RB (P:Z->Prop) k q l z : (length q<=length l)%nat ->
  Forall (fun t => P (raw1RB t-center_for k)) l ->
  exists r, Forall (fun a => P (snd a)) r /\
     dot (map (Z.mul denom1RB) q) (l++z) +
       (-2*fold_right Z.add 0 q)*err1RB k = total r.
Proof.
  revert l. induction q as [|a q I]; intros l B F.
  - exists ([]:rows). split;[constructor|].
    change (0 + -2*0*err1RB k = 0). ring.
  - destruct l as [|t l];[inversion B|].
    inversion F as [|? ? A C0];subst.
    destruct (I l (le_S_n _ _ B) C0) as (r & G & E).
    exists ((a, raw1RB t-center_for k)::r). split;[constructor;assumption|].
    cbn [map app fold_right total]. rewrite dot_cons,slot1RB,<-E. ring.
Qed.

Theorem checked1RB (P:Z->Prop) k n f e l z :
  check1RB n f e = true -> length l = n ->
  Forall (fun t => P (raw1RB t-center_for k)) l ->
  exists r, Forall (fun a => P (snd a)) r /\
    scale1RB*(number (l++z) f + e*err1RB k)=total r.
Proof.
  intros B L G. unfold check1RB in B. apply andb_true_iff in B as [A D0].
  apply Z.eqb_eq in D0. pose proof (agrees_ok _ _ A (l++z)) as E.
  rewrite scale_ok, (number_dot _ (Lin _ _)) in E.
  cbn [free coef] in E. rewrite Z.add_0_l in E.
  assert (U:(length (coeffs1RB n f) <= length l)%nat).
  { unfold coeffs1RB. rewrite length_map,length_firstn,L. apply Nat.le_min_l. }
  destruct (expand1RB P k _ _ z U G) as (r & V & R).
  exists r. split;[exact V|]. rewrite Z.mul_add_distr_l,E,Z.mul_assoc,D0. exact R.
Qed.

Definition shallow1RB t := exists j v, (4<=j)%nat /\ ginput v /\ raw1RB t=Digits.raw j v.
Lemma weaken1RB k l : Forall (slots1RB k) l -> Forall shallow1RB l.
Proof.
  apply Forall_impl. intros t (j & v & J & V & _ & E). exists j,v. auto.
Qed.
Lemma checked_deep1RB k n f e l z :
  check1RB n f e=true -> length l=n -> Forall (slots1RB k) l ->
  exists r, deep_row k r /\ scale1RB*(number (l++z) f + e*err1RB k)=total r.
Proof.
  intros B L F.
  apply (checked1RB (fun x=>exists j v, (4<=j)%nat /\ ginput v /\ (k+23<=K j v)%nat /\
              x=Digits.raw j v-center_for k) k n f e l z B L).
  eapply Forall_impl;[|exact F]. intros t (j & v & J & V & R & E).
  exists j,v. rewrite E. auto.
Qed.
Lemma checked_low1RB n y x l z b k :
  forallb (low1RB n y x) [cx;ch;cj;ca]=true -> length l=n ->
  Forall shallow1RB l -> output1RB y x (l++z) b -> fixed_low k b.
Proof.
  intros T L F O0 i.
  assert (A:low1RB n y x i=true).
  { rewrite forallb_forall in T. apply T. destruct i;cbn;tauto. }
  unfold low1RB in A.
  assert (U:Forall (fun t=>exists j v, (4<=j)%nat /\ ginput v /\
              raw1RB t-center_for k=Digits.raw j v-center_for k) l).
  { eapply Forall_impl;[|exact F]. intros t (j & v & J & V & E). exists j,v. rewrite E. auto. }
  destruct (checked1RB (fun w=>exists j v, (4<=j)%nat /\ ginput v /\
              w=Digits.raw j v-center_for k) k _ _ _ _ z A L U) as (r & G & E).
  exists r. split;[exact G|]. rewrite <-E,scale_ok,lsub_ok,!scale_ok.
  rewrite <- (read1RB _ _ _ _ _ O0), <- (read_axis1RB _ _ _ _ _ i O0). ring.
Qed.

Lemma test_entry1RB y p x : launch=Some (y,[p;x]) ->
  entry1RB y x=true /\ forallb (low1RB 40 y x) [cx;ch;cj;ca]=true.
Proof.
  intro E. pose proof launch1RB_ok as C0. rewrite E in C0.
  cbn [test1RB] in C0. exact (proj1 (andb_true_iff _ _) C0).
Qed.
Lemma test_return1RB y p x : dispatch false=Some (y,[p;x]) ->
  return1RB y x=true /\ forallb (low1RB 55 y x) [cx;ch;cj;ca]=true.
Proof.
  intro E. pose proof loop1RB_ok as C0. rewrite E in C0.
  cbn [test1RB] in C0. exact (proj1 (andb_true_iff _ _) C0).
Qed.
Theorem entry_signed1RB H v u : (4<=H)%nat -> ginput v -> seed1RB H v u ->
  let k:=K H v in
  fixed_projected k (5^26*(2^56*projection k u)) (dnum*(Digits.raw H v-center_for k)) /\ fixed_low k u.
Proof.
  intros H0 V (y & p & x & l & t & z & D0 & Y & L & S0 & T) k.
  destruct (test_entry1RB _ _ _ D0) as [A B].
  split.
  - unfold entry1RB in A.
    destruct (checked_deep1RB k _ _ _ _ (t::z) A L S0) as (r & F & R).
    exists r. split;[exact F|].
    rewrite <-R,lsub_ok,!scale_ok,<-L,read_delay1RB.
    change (number (t::z) (Lin 0 [denom1RB])) with (0+(denom1RB*t+0)).
    rewrite <- (read1RB k _ _ _ _ Y),<-T,slot1RB. ring.
  - apply (checked_low1RB _ _ _ (l++[t]) z _ _ B).
    + rewrite length_app,L. reflexivity.
    + apply Forall_app. split;[exact (weaken1RB _ _ S0)|].
      constructor;[exists H,v;auto|constructor].
    + rewrite <-app_assoc. exact Y.
Qed.
Theorem return_signed1RB k b c : batch1RB k b c ->
  fixed_projected k (5^36*(2^76*projection k c)) (lnum*projection k b) /\ fixed_low k c.
Proof.
  intros (y & p & x & l & z & D0 & Y & L & S0 & X0).
  destruct (test_return1RB _ _ _ D0) as [A B].
  split.
  - unfold return1RB in A.
    destruct (checked_deep1RB k _ _ _ _ z A L S0) as (r & F & R).
    exists r. split;[exact F|].
    rewrite <-R,lsub_ok,!scale_ok,<-L,read_delay1RB.
    rewrite <- (read1RB k _ _ _ _ Y), <- (read1RB k _ _ _ _ X0). ring.
  - exact (checked_low1RB _ _ _ _ _ _ k B L (weaken1RB _ _ S0) Y).
Qed.
