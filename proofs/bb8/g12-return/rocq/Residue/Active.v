(* maxilism | CC BY 4.0 *)
(** Control the other four coordinates modulo 5^40 without assuming
    high precision on all the labels in the newest batch. *)
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
From Physical Require Import Bridge.
From Residue Require Import Connect Projections.
Set Default Goal Selector "!".
Open Scope Z_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans.

Lemma uniform k j v : (75<=k)%nat -> (4<=j)%nat -> ginput v ->
    C (5^75) (Digits.raw j v - center_for k) 0.
Proof.
  intros L J V. destruct (phase_class _ _ J V) as [b [A _]].
  assert (R:C (5^75) (center_for (K j v)) (center_for k)).
  { destruct (Nat.le_ge_cases k (K j v)) as [B|B].
    - apply (reduceC _ (Z.of_nat k+24));[lia|apply centers_agree;exact B].
    - apply symC, (reduceC _ (Z.of_nat (K j v)+24));[lia|apply centers_agree;exact B]. }
  pose proof (raw_digits _ _ J V) as T.
  replace (Digits.raw j v-center_for k) with
    ((Digits.raw j v-center_for (K j v)) + (center_for (K j v)-center_for k)) by ring.
  rewrite <- (Z.add_0_r 0). apply addC.
  - eapply transC;[apply (reduceC _ (Z.of_nat (K j v)+1+23));[lia|exact T]|].
    apply (reduceC _ (Z.of_nat (K j v)+1));[lia|exists PU;ring].
  - destruct R as [q Q]. exists q. rewrite Q. ring.
Qed.
Definition shallow k (r:rows) :=
  Forall (fun bx => exists j v, (4<=j)%nat /\ ginput v /\
                     snd bx = Digits.raw j v - center_for k) r.
Lemma shallow_total k r : (75<=k)%nat -> shallow k r -> C (5^75) (total r) 0.
Proof.
  intros K0 H. induction H as [|[a x] l B _ I].
  - apply reflC.
  - destruct B as (j & v & J & V & F). cbn [snd] in F. cbn [total].
    subst x. rewrite <- (Z.add_0_l 0). apply addC;[|exact I].
    destruct (uniform _ _ _ K0 J V) as [q Q]. exists (a*q). rewrite Q. ring.
Qed.
Inductive coord := cx | ch | cj | ca.
Definition offset k (b:boundary) i :=
  match i with
  | cx => Z.of_nat (xB b) - 3
  | ch => Z.of_nat (hB b) + 30
  | cj => Z.of_nat (vlevel false (vB b)) - 11 - center_for k / 2
  | ca => Z.of_nat (levB b) - 6 - center_for k / 2
  end.
Definition aden := 28000482591704.
Definition anum i :=
  match i with
  | cx => -384092920831 | ch => 3625793707395
  | cj => -298629529368*8 | ca => -810425196641*2
  end.
Lemma scalar_offset k u : projection k u =
    -24*offset k u cx -10*offset k u ch -40*offset k u cj +25*offset k u ca.
Proof. unfold projection,offset. ring. Qed.
Lemma alpha_ok : Z.gcd 5 aden=1 /\
  -24*anum cx -10*anum ch -40*anum cj +25*anum ca=aden.
Proof. vm_compute. split;reflexivity. Qed.

(** The low-precision rows can be obtained from (I-alpha*s)B on entry
    and (I-alpha*s)G for each fresh batch. No old labels are needed in
    the latter equation, since (I-alpha*s)A is zero on active rows. *)
Definition low_rows k u := forall i, exists d r, Z.gcd 5 d=1 /\ shallow k r /\
  d*(5^35*(aden*offset k u i - anum i*projection k u))=total r.
Definition regular k u := forall i, C (5^40) (offset k u i) 0.
Definition translated k u := forall i, C (5^40) (aden*offset k u i) (anum i*(5^17*ExitU)).
Lemma recover k u : (75<=k)%nat -> low_rows k u ->
    forall i, C (5^40) (aden*offset k u i) (anum i*projection k u).
Proof.
  intros K0 H i. destruct (H i) as (d & r & G & S & E).
  destruct (shallow_total _ _ K0 S) as [q Q].
  apply (cancelC (5^35));[lia|].
  change (5^35*5^40) with (5^75).
  apply (unitC _ d);[lia|exact G|]. exists q. rewrite <-E in Q.
  rewrite Z.mul_sub_distr_l,Z.mul_sub_distr_l in Q. lia.
Qed.
Lemma regular_ok k u : (75<=k)%nat -> low_rows k u -> ordinary (projection k u) -> regular k u.
Proof.
  intros K0 H R i. apply (unitC _ aden);[lia|exact (proj1 alpha_ok)|].
  eapply transC;[exact (recover _ _ K0 H i)|]. rewrite !Z.mul_0_r.
  destruct (reduceC 40 53 _ _ ltac:(lia) R) as [q Q].
  exists (anum i*q). rewrite Q. ring.
Qed.
Lemma translated_ok k u : (75<=k)%nat -> low_rows k u -> shifted (projection k u) -> translated k u.
Proof.
  intros K0 H R i. eapply transC;[exact (recover _ _ K0 H i)|].
  apply mulC;[apply reflC|exact R].
Qed.

Open Scope nat_scope.
Definition active_cycle H v u :=
  let k := K H v in let n := turns H v in let f := projection k in
  initial_row k (Digits.raw H v - center_for k) (f u) /\ low_rows k u /\
  exists I : nat->boundary->Prop,
    I 0 u /\
    (forall i b, i<n -> I i b -> regular k b ->
       exists c, I (S i) c /\ ordinary_step b c /\ fresh_row k (f b) (f c) /\ low_rows k c) /\
    (forall b, I n b -> translated k b -> exit_step b).
Theorem active_returns H v u : 4<=H -> ginput v -> active_cycle H v u -> returns (turns H v) u.
Proof.
  intros J V [E [U [I [A [B T]]]]].
  destruct (phase_class _ _ J V) as [a [L _]].
  assert (K0:75<=K H v) by lia.
  apply projected_returns;[exact J|exact V|]. split;[exact E|].
  exists (fun i b => I i b /\ low_rows (K H v) b).
  split;[exact (conj A U)|]. split.
  - intros i b P [M D] R.
    destruct (B i b P M (regular_ok _ _ K0 D R)) as (c & G & W & F & Q).
    exists c. exact (conj (conj G Q) (conj W F)).
  - intros b [M D] R. exact (T _ M (translated_ok _ _ K0 D R)).
Qed.

Definition active_certificate :=
  exists a b k h t H r x v u,
    Origin.initial a b k h t /\ opening a b k h t H r x v u /\ active_cycle H v u.
Theorem active_bound : active_certificate ->
  exists T S, run_Z table1RB T S /\ diagonal (diagonal 38)<S<T.
Proof.
  intros (a & b & k & h & t & H & r & x & v & u & Init & O & R).
  apply scalar_bound. exists a,b,k,h,t. exists H,r,x,v,u. split;[exact Init|]. split;[exact O|].
  destruct O as (_ & V & _ & C0 & L & _).
  apply (active_returns H v u);[|exact V|exact R].
  pose proof (opening_size x H C0 L).
  pose proof (it_up _ omega_steep 37 38 ltac:(lia)). lia.
Qed.

Open Scope Z_scope.
Lemma regular_projection k b : regular k b -> C (5^40) (projection k b) 0.
Proof.
  intros H. destruct (H cx) as [x X0], (H ch) as [h H0], (H cj) as [j J0], (H ca) as [a A0].
  exists (-24*x-10*h-40*j+25*a). rewrite scalar_offset. lia.
Qed.
Lemma translated_projection k b : translated k b -> shifted (projection k b).
Proof.
  intros H. destruct (H cx) as [x X0], (H ch) as [h H0], (H cj) as [j J0], (H ca) as [a A0].
  unfold shifted. apply (unitC _ aden);[lia|exact (proj1 alpha_ok)|].
  exists (-24*x-10*h-40*j+25*a). rewrite scalar_offset. unfold anum,aden,ExitU in *. lia.
Qed.
Lemma guard99_regular c h : C (5^40) c 0 -> guard99 c h ->
    h mod 20=16 /\ (h-24) mod 20=12.
Proof.
  intros Q [[r R] S].
  assert (T:C (5^18) (3276800000000000000000*(h-16)) (3276800000000000000000*0)).
  { eapply transC; [exact S|]. eapply transC.
    - apply mulC; [apply reflC|exact (reduceC 18 40 _ _ ltac:(lia) Q)].
    - calcC. }
  change (C (5^17*5) (5^17*2^32*(h-16)) (5^17*2^32*0)) in T.
  rewrite <-!Z.mul_assoc in T.
  pose proof (cancelC (5^17) 5 _ _ ltac:(lia) T) as H.
  destruct (coprimeC 5 (2^32) _ _ ltac:(vm_compute;reflexivity) H) as [t A].
  replace h with (16+(r-4-t)*20) at 1 by lia.
  replace (h-24) with (12+(r-5-t)*20) by lia.
  rewrite !Z_mod_plus_full. split;reflexivity.
Qed.
Theorem guard99_split k b h : guard99 (projection k b) h ->
    (regular k b -> h mod 20=16 /\ (h-24) mod 20=12) /\
    (translated k b -> h mod 20=12 /\ (h-24) mod 20=8).
Proof.
  intros G. split;intros H.
  - exact (guard99_regular _ _ (regular_projection _ _ H) G).
  - exact (jump99 _ _ (translated_projection _ _ H) G).
Qed.
