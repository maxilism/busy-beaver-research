(* maxilism | CC BY 4.0 *)
(** Use the seed and tracked suffix to discharge the launch row
    obligation, including the twin origins needed by all later passes. *)
From Physical Require Export RowsSuffix SideDip SeedEnd Batch Join.
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
From Residue Require Import Digits.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans dispatch launch
  Qz Mz seed_at seed_rest seed_early delay1RB suffix1RB.

Lemma finish_read1RB x m : seed_at=Some (x,m) ->
  exists y p q y' p' q' w,
    suffix1RB x m=Some (y,[p;q]) /\ launch=Some (y',[p';q']) /\
    size y=114 /\ peeks y=twin w /\ agrees w (high y)=true /\
    seed_eq y q raw_marker1RB y' q'=true.
Proof.
  intro E. pose proof finish_test1RB_ok as C0.
  unfold finish_test1RB in C0. rewrite E in C0.
  destruct launch as [[y' [|p' [|q' [|u' t']]]]|] eqn:D;try discriminate C0.
  destruct (suffix1RB x m) as [[y [|p [|q [|u t]]]]|] eqn:F;try discriminate C0.
  apply andb_true_iff in C0 as [B A]. apply andb_true_iff in B as [L M].
  apply Nat.eqb_eq in L.
  unfold matched in M. destruct (peeks y) as [|w|] eqn:P;try discriminate M.
  exists y,p,q. exists y',p',q',w. repeat split;assumption.
Qed.
Lemma read_raw1RB f z : length f=39 ->
  number (f++z) raw_marker1RB=raw1RB (hd 0%Z z).
Proof.
  intro L. unfold raw_marker1RB. rewrite <-L,read_delay1RB.
  destruct z as [|t z].
  - change (40*Qz+0=raw1RB 0)%Z. unfold raw1RB. ring.
  - change (40*Qz+(denom1RB*t+0)=raw1RB t)%Z. unfold raw1RB,denom1RB. ring.
Qed.
Lemma entry_pair1RB y q z y' q' w l b floor bound :
  seed_eq y q z y' q'=true -> peeks y=twin w -> agrees w (high y)=true ->
  output1RB y' q' l b -> front1RB floor bound y l (stateB b) -> pair1RB b.
Proof.
  intros E P A (X0 & H0 & J0 & U) F.
  unfold seed_eq in E. repeat rewrite andb_true_iff in E.
  destruct E as [[[[[[[X1 H1] J1] V] _] _] _] _].
  apply (paired_output1RB floor bound y l b q w P A);[|exact F].
  unfold output1RB. rewrite (agrees_ok _ _ X1 l),(agrees_ok _ _ H1 l),
    (agrees_ok _ _ J1 l),(agrees_ok _ _ V l). auto.
Qed.
Lemma entry_tag1RB H d v z :
  4<=H -> ginput v -> K H v<=top H (d+2) ->
  tag1RB (S H) (d+2) z -> slots1RB (K H v) z.
Proof.
  intros J V T (j & w & Source & E).
  pose proof (seed_deeper _ _ _ _ _ J V T Source) as Q.
  destruct Source as (A & _ & B & _).
  exists j,w. split;[exact A|]. split;[exact B|]. split;[lia|exact E].
Qed.
Theorem start_segment1RB a b k h t u H d x v y n l r :
  guard_ok1RB -> phase0 a b k h t u -> ready u ->
  seed_segment a b k h t H d x v y n l r ->
  Bound.raw H v<levB u /\ seed1RB H v u /\ pair1RB u.
Proof.
  intros Guard I R
   (H0 & V & _ & _ & _ & _ & T & E & W & S0 & P & Raw & _ & Hi & Len).
  destruct (finish_read1RB _ _ E) as
   (z & p & q & z' & p' & q' & w & D & F & L & Pe & A & Eq).
  destruct (suffix1RB_run _ _ _ _ _ _ _ _ Guard dip_track1RB Len Hi W S0 D)
    as (f & s & (Y & (xs & X0 & Tags) & Front & _) & Run).
  destruct (honest_info _ _ _ Y) as (_ & N & _).
  subst f. rewrite length_app in N.
  assert (Lx:length xs=39) by lia.
  pose proof (eq_trans (read_raw1RB xs l Lx) Raw) as Value.
  destruct (seed_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I R P Run Y Eq F Value)
    as (Low & Out & S). subst s.
  split;[exact Low|]. split;[|exact (entry_pair1RB _ _ _ _ _ _ _ _ _ _ Eq Pe A Out Front)].
  destruct l as [|u0 l];[discriminate Len|].
  exists z',p',q',xs,u0,l. split;[exact F|]. split;[exact Out|]. split;[exact Lx|].
  split;[|exact Raw]. eapply Forall_impl;[|exact Tags].
  intros a0 Q. exact (entry_tag1RB _ _ _ _ H0 V T Q).
Qed.

Theorem start_rows1RB : guard_ok1RB ->
  (forall a b k h t, Origin.initial a b k h t ->
    exists H d x v y n l r, seed_segment a b k h t H d x v y n l r) ->
  start1RB_obligation.
Proof.
  intros Guard Cut a b k h t u I R _.
  destruct (Cut _ _ _ _ _ (proj1 I)) as (H & d & x & v & y & n & l & r & A).
  pose proof (start_segment1RB _ _ _ _ _ _ _ _ _ _ _ _ _ _ Guard I R A) as B.
  destruct A as (J & V & M & C0 & L & _).
  exists H,d,x,v. split;[lia|]. exact (conj V (conj M (conj C0 (conj L B)))).
Qed.
