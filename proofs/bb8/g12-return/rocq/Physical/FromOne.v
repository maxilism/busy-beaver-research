(* maxilism | CC BY 4.0 *)
(** Stronger reduction using the actual first completed ordinary return.
    The two long finite scalar traces are inputs TO, not outputs OF, the
    remaining arithmetic obligation. *)
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
From Physical Require Export Advance Bridge.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans.

Lemma split_plans ps qs m r n s : runPlans (ps++qs) m r n s ->
  exists b t, runPlans ps m r b t /\ runPlans qs b t n s.
Proof.
  revert m r. induction ps as [|a ps IH]; intros m r T.
  - exists m,r. split; [constructor|exact T].
  - inversion T as [|? ? ? ? c u ? ? S0' K];subst.
    destruct (IH c u K) as (b & t & L & R). exists b,t. split; [|exact R].
    econstructor;eassumption.
Qed.
Definition start_facts a b k h t m r n s :=
  Origin.initial a b k h t /\
  runPlans prefixPlans (markers a b k) (State (h-2) true t) m r /\
  runPlans ordinaryPlans m r n s /\
  safe n /\ length n=2 /\ flag s=false /\ target 89 < vlevel false (vec s).
Theorem known : exists a b k h t m r n s, start_facts a b k h t m r n s.
Proof.
  destruct advanced_exists as (a & b & k & h & t & y & z & l & s & D).
  pose proof (progressed_size _ _ _ _ _ _ _ _ _ D) as Size.
  destruct D as (J & _ & _ & Safe & Run).
  destruct (split_plans prefixPlans ordinaryPlans _ _ _ _ Run) as (m & r & X & Y).
  exists a,b,k,h,t. exists m,r,(vals l z),s.
  exact (conj J (conj X (conj Y (conj Safe Size)))).
Qed.

Definition after_one N w := exists I : nat->boundary->Prop,
  I 1 w /\
  (forall i b, 1<=i -> i<N -> I i b -> exists c, I (S i) c /\ ordinary_step b c) /\
  (forall b, I N b -> exit_step b).
Definition remaining := forall a b k h t m r n s,
  start_facts a b k h t m r n s ->
  exists H d x v u w,
    3<=H /\ ginput v /\ margin d<=hd 4 v /\
    chain 37 x /\ x<=4*(2*H+6) /\ raw H v<levB u /\
    m=marksB u /\ r=stateB u /\ n=marksB w /\ s=stateB w /\
    gains u w /\ after_one (turns H v) w.

Lemma add_first N u w : 0<N -> ordinary_step u w -> after_one N w -> returns N u.
Proof.
  intros L T (I & S0' & Step & End).
  exists (fun i z=>match i with 0=>z=u | S j=>I (S j) z end).
  split;[reflexivity|]. split.
  - intros [|j] b J B.
    + change (b=u) in B. subst b. exists w. exact (conj S0' T).
    + exact (Step (S j) b ltac:(lia) J B).
  - destruct N; [lia|exact End].
Qed.
Theorem reduce_from_one : remaining -> scalar_certificate.
Proof.
  intros R. destruct known as (a & b & k & h & t & m & z & n & s & Facts).
  destruct (R _ _ _ _ _ _ _ _ _ Facts) as
    (H & d & x & v & u & w & J & V & M & C & L & B & E1 & E2 & E3 & E4 & Gain & Tail).
  subst m z n s. destruct Facts as (Init & P0 & P1 & _).
  exists a,b,k,h,t. exists H,d,x,v,u. split;[exact Init|]. split.
  - exact (conj J (conj V (conj M (conj C (conj L (conj B P0)))))).
  - destruct (proj2 (count_exact H x v V C L)) as [i E].
    exact (add_first (turns H v) u w ltac:(rewrite E;lia) (conj P1 Gain) Tail).
Qed.
Theorem from_one_middle : remaining -> middle_segment.
Proof. intro H. exact (scalar_middle (reduce_from_one H)). Qed.
Theorem from_one_bound : remaining ->
  exists T S, run_Z table1RB T S /\ diagonal (diagonal 38)<S<T.
Proof. intro H. exact (conditional_bound (from_one_middle H)). Qed.
