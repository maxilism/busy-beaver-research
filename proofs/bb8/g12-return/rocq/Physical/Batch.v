(* maxilism | CC BY 4.0 *)
(** A tracked ordinary pass carries its old twin origins into 55 signed
    slots and restores two actual origins for the next boundary. *)
From Physical Require Export BatchChart Sources.
From Branch Require Import Pulses Bound.
Set Default Goal Selector "!".
Open Scope nat_scope.

Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans dispatch launch
  Qz Mz separation modulus xChart hChart jChart aChart.

Lemma batch_start1RB b z :
 pair1RB b -> honest (chart false) z (stateB b) ->
 output1RB (chart false) (xChart false) z b ->
 tracked1RB (levB b) 0 z (chart false) z (stateB b).
Proof.
 intros T H (_ & _ & _ & E). split;[exact H|]. split.
 - exists ([]:list Z). split;[reflexivity|constructor].
 - split.
   + exists (levB b). split;[exact E|]. split;[lia|].
     exists (levB b). exact (conj E T).
   + destruct H as (J & k & r & M). exists J,k,r. split;[exact M|lia].
Qed.

Lemma batch_slot1RB k floor bound u : 7<=k -> k<floor -> tag1RB floor bound u -> slots1RB k u.
Proof.
 intros P Q (j & v & (J & L & V & _) & E).
 exists j,v. exact (conj J (conj V (conj (K_after k j v P ltac:(lia) V) E))).
Qed.

Lemma stamp_origin1RB floor bound j d x :
 stamp1RB floor bound j d x -> stamp1RB j 0 j d x.
Proof.
 intros (v & (J & _ & V & M) & E). exists v.
 split;[|exact E]. split;[exact J|]. split;[lia|]. split;[exact V|].
 eapply Nat.le_trans;[apply margin_up;lia|exact M].
Qed.

Lemma paired_output1RB floor bound y l b x w :
 peeks y=twin w -> agrees w (high y)=true ->
 output1RB y x l b -> front1RB floor bound y l (stateB b) -> pair1RB b.
Proof.
 intros P A (_ & _ & _ & E) (k & K & _ & T).
 rewrite P in T. destruct T as (j & J & X & Y).
 pose proof (agrees_ok _ _ A l) as Q.
 assert (j=levB b) by lia. assert (k=levB b) by lia. subst j k.
 exact (conj (stamp_origin1RB _ _ _ _ _ X) (stamp_origin1RB _ _ _ _ _ Y)).
Qed.

Theorem batch_from1RB :
 (forall floor base, length base=3 ->
   run1RB floor 0 base ordinaryPlans (chart false) (marksChart false) (dispatch false)) ->
 forall k b c, 7<=k -> k<levB b -> pair1RB b -> ready b -> fits false b ->
   passB b c -> ready c -> batch1RB k b c /\ pair1RB c.
Proof.
 intros D k b c K L T R F P U.
 destruct (batch_input1RB _ R F) as (z & Z & H & M & Out).
 destruct batch_dispatch1RB as (y & p & x & w & J & N & B & A & Q).
 assert (S:safe (vals z (marksChart false))) by
    (rewrite M;unfold shortB;repeat constructor;lia).
 destruct (D (levB b) z Z y _ z (stateB b) J (batch_start1RB _ _ T H Out) S)
   as (l & s & (Y & (xs & X & Tags) & Front & _) & _ & Run).
 rewrite M in Run.
 assert (G:runPlans ordinaryPlans (marksB b) (stateB b) (bump (extra b) (vals l [p;x])) s).
 { pose proof (proj1 R).
   replace (marksB b) with (bump (extra b) (shortB b)).
   - apply bumped_run;[exact Run|unfold extra;lia|apply all_independent].
   - unfold marksB,shortB,bump,extra. f_equal;lia. }
 destruct (batch_output1RB _ _ _ _ _ _ _ Q P U Y G) as [E O]. subst s.
 split;[|exact (paired_output1RB _ _ _ _ _ _ _ B A O Front)].
 destruct (honest_info _ _ _ Y) as (_ & Len & _).
 subst l. rewrite length_app in Len.
 exists y,p,x,xs,z. split;[exact J|]. split;[exact O|]. split;[lia|].
 split;[|exact Out]. eapply Forall_impl;[|exact Tags].
 intros t A0. exact (batch_slot1RB _ _ _ _ K L A0).
Qed.
