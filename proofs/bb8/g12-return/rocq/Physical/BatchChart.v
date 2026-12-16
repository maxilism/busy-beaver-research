(* maxilism | CC BY 4.0 *)
(** Identify the two sides of a signed batch with the actual ordinary
    transition. The input chart has three variables. Its output retains
    55 further entries, newest first. *)
From Physical Require Export BatchSize.
Set Default Goal Selector "!".
Open Scope nat_scope.

Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans dispatch launch
  Qz Mz separation modulus xChart hChart jChart aChart.

Lemma batch_dispatch1RB : exists y p x w,
 dispatch false = Some (y,[p;x]) /\ size y=58 /\
 peeks y=twin w /\ agrees w (high y)=true /\
 agrees (high y) (Linear.offset (lsub (indexJ y) (scale 2 x)) 1)=true.
Proof.
 destruct (profile_ok _ loop_ok) as (y & p & x & D & T).
 pose proof batch_size1RB_ok as B. unfold batch_size1RB in B. rewrite D in B.
 unfold tests in T. cbn [forallb] in T.
 repeat rewrite andb_true_iff in T. destruct T as (_ & _ & M & A & _).
 unfold matched in M. destruct (peeks y) as [|w|] eqn:E;[discriminate M| |discriminate M].
 exists y,p,x,w. exact (conj D (conj B (conj E (conj M A)))).
Qed.

Lemma batch_input1RB b : ready b -> fits false b ->
 exists z, length z=3 /\ honest (chart false) z (stateB b) /\
 vals z (marksChart false)=shortB b /\ output1RB (chart false) (xChart false) z b.
Proof.
 intros R F. destruct (encode _ _ R F) as (_ & z & Y & X & A).
 destruct (honest_info _ _ _ Y) as (_ & L & H).
 exists z. split.
 - exact L.
 - split;[exact Y|]. split;[exact X|].
   unfold vals,marksChart,shortB in X. cbn [map] in X. injection X as B.
   destruct Y as (J & k & r & C).
   exact (conj B (conj H (conj (tally C) A))).
Qed.

Lemma batch_output1RB y p x l b c s :
 agrees (high y) (Linear.offset (lsub (indexJ y) (scale 2 x)) 1)=true ->
 passB b c -> ready c -> honest y l s ->
 runPlans ordinaryPlans (marksB b) (stateB b)
          (bump (extra b) (vals l [p;x])) s ->
 s=stateB c /\ output1RB y x l c.
Proof.
 intros A P (_ & _ & J & _) (H & k & r & M) R.
 destruct (runPlans_det _ _ _ _ _ R _ _ P) as [B S]. subst s.
 unfold vals,marksB,bump in B. cbn [map] in B. injection B as _ X.
 pose proof (agrees_ok _ _ A l) as U.
 rewrite offset_ok,lsub_ok,scale_ok,X,(tally M) in U.
 split;[reflexivity|]. split;[exact X|]. split;[exact (height M)|].
 split;[exact (tally M)|]. rewrite U. symmetry. exact J.
Qed.
