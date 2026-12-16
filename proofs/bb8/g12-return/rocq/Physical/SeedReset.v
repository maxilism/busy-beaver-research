(* maxilism | CC BY 4.0 *)
(** Recover the actual producing call, including the pre-call frame and
    the post-surge budget needed to order subsequent producing calls. *)
From Physical Require Export SeedBoost.
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
From Residue Require Import Digits.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table launch
  prefixPlans ordinaryPlans exitPlans firstPlans Qz Mz f.

Lemma seed_source J H r e v p : frame J H r e 3 v -> p<=r -> source1RB H p H v.
Proof.
  intros F D. split;[exact (blevel (fbudget F))|]. split;[lia|].
  split;[exact (valid_input _ (fvalid F))|].
  destruct (flower F) as (L & M & _). rewrite head4_same by lia.
  eapply Nat.le_trans; [apply margin_up;exact D|exact M].
Qed.
Lemma seed_pair J H r e v p : frame J H r e 3 v -> length v=H+1 -> p<=r ->
  twins1RB H p H H (pairF H v).
Proof.
  intros F L D. pose proof (blevel (fbudget F)) as T.
  pose proof (frame_f _ _ _ _ _ _ F ltac:(lia)) as U.
  destruct (new_heads _ _ _ _ _ _ F ltac:(lia) L) as [Y _].
  split.
  - exists v. split;[exact (seed_source _ _ _ _ _ _ F D)|].
    unfold pairF,Bound.raw. rewrite carries by (rewrite ?f_length;lia).
    change (Frame.second (f H v)+2*H+4=Frame.second (f H v)-2+2*H+6).
    destruct (major Y). lia.
  - exists (f H v). split;[exact (seed_source _ _ _ _ _ p U ltac:(lia))|reflexivity].
Qed.

Lemma seed_produce J H r e d g c w x :
  frame J H r e (S d) (c::w) -> 1<=d -> length w=H ->
  Nat.odd g=true -> gap x<=c -> g<=x ->
  let v:=seedF H g w in let p:=r+2*(g+1) in
  exists I M s b t, frame I H p e 3 v /\ sub J M /\
    frame M H s (S e) 3 t /\ p+2<=s /\
    two M (S e) H H t /\ twins1RB H (p+2) H H t /\ length t=H+1 /\
    raised M e H 6 b /\ Bound.raw H v=b+2*H+6 /\
    follows double_reset (State g true (c::w)) (State (b-2) false t).
Proof.
  intros F D L O X G v p.
  pose proof (blevel (fbudget F)) as J4.
  pose proof (fvalid F) as [C _]. destruct (flower F) as [_ [F0 _]].
  change (margin r<=c) in F0.
  pose proof (surge_room _ _ _ _ F0 X G) as Q.
  pose proof (frame_push _ _ _ _ _ _ (frame_pop _ _ _ _ _ _ _ F)) as A.
  destruct (frame_many _ _ _ _ _ _ (g+1) A D ltac:(lia)) as (I & R & B).
  change (frame I H p e 3 v) in B.
  pose proof (seed_length H g w) as V. fold v in V.
  destruct (frame_pair _ _ _ _ _ _ B ltac:(lia) V) as (U & S0' & Z & T).
  assert (E:Bound.raw H v=hd 0 (pairF H v)+2*H+6).
  { unfold Bound.raw,pairF. rewrite carries by (rewrite ?f_length;lia).
    change (Frame.second (f H v)+2*H+4=Frame.second (f H v)-2+2*H+6).
    destruct (new_heads _ _ _ _ _ _ B ltac:(lia) V) as [Y _].
    destruct (major Y). lia. }
  pose proof (reset_run H g c w L C O) as First.
  change (follows reset (State g true (c::w)) (State (c-2) false (pairF H v))) in First.
  pose proof (pair_length H v) as N.
  destruct (pairF H v) as [|b u]; [cbn in N;lia|].
  change (Bound.raw H v=b+2*H+6) in E.
  pose proof (frame_push _ _ _ _ _ _ (frame_pop _ _ _ _ 2 _ _ Z)) as Y.
  pose proof (frame_jump _ _ _ _ _ _ _ Y ltac:(lia) Q) as Jump.
  set (s:=Surge.extra H (p+4) (c-1+1)) in *.
  set (v':=seedF H (c-1) u) in *.
  change (frame U H s (S e) 3 v') in Jump.
  pose proof (seed_length H (c-1) u) as L'. fold v' in L'.
  destruct (frame_pair _ _ _ _ _ _ Jump ltac:(lia) L') as (M & Ext & Last & Twins).
  assert (More:p+2<=s) by (unfold s,Surge.extra;lia).
  exists I,M,(s+4),b,(pairF H v'). split;[exact B|]. split.
  - eapply sub_trans;[exact R|]. eapply sub_trans;eassumption.
  - split;[exact Last|]. split;[lia|]. split;[exact Twins|]. split.
    + exact (seed_pair _ _ _ _ _ _ Jump L' More).
    + split;[apply pair_length|]. split.
      * exact (raised_sub _ _ _ _ _ _ Ext (proj1 T)).
      * split;[exact E|]. unfold double_reset.
        eapply follows_cat;[exact First|]. eapply fol_cons.
        -- apply three_lift;[pose proof (margin_lb r);lia|exact (proj1 C)].
        -- apply reset_run;[cbn [length] in N;lia|exact (proj1 (fvalid Z))|apply back_odd,C].
Qed.

(** At this reset all three level expressions coincide. The replacement
    value is the first entry of the new valuation, so its full raw
    value can be read independently of the symbolic height. *)
Lemma seed_renew s m i p y n l M H b r w d :
  funded M l s -> number l p=Z.of_nat H -> raised M i H 6 b ->
  length w=H+1 -> frame M H r (S i) 3 w -> two M (S i) H H w ->
  twins1RB H d H H w -> d<=r -> renew s m i p 6 (S i) p p=Some(y,n) ->
  exists t, tracked1RB H d t y t (State (b-2) false w) /\
    vals t n=vals l m /\ raw1RB (hd 0%Z t)=Z.of_nat (b+2*H+6) /\
    number t (seed_power y)=Z.of_nat (b+2*H+6) /\
    number t (high y)=Z.of_nat H /\ length t=length l.
Proof.
  intros W P R L F T B D E. destruct l as [|u l].
  - exfalso. apply (nonempty W). reflexivity.
  - unfold renew in E. destruct (_ && _) eqn:Test;[|discriminate].
    injection E as <- <-. repeat rewrite andb_true_iff in Test.
    destruct Test as [[[[[I U] V] _] _] Z]. apply Nat.ltb_lt in I.
    destruct (put_in_place _ _ _ _ _ _ _ _ _ W (border (fbudget F)) P R I U V)
      as (f0 & C & Heat).
    assert (Q:number (f0::l) p=Z.of_nat H) by (rewrite (indep_ok _ V l f0 u);exact P).
    set (s':=refreshed_wallet s i p 6) in *.
    set (y:=Table s' p (Linear.offset (heat s') (-2)) false p (S i) (twin p)).
    assert (A:models y (f0::l) (b-2) false w M H r).
    { constructor.
      - exact C.
      - change (number (f0::l) (Linear.offset (heat s') (-2))=Z.of_nat (b-2)).
        rewrite offset_ok,Heat. destruct (major R). lia.
      - reflexivity.
      - cbn [y indexJ vlevel flag vec]. rewrite Q,L,Nat.add_sub. reflexivity.
      - exact Q.
      - exact F.
      - exists H. exact (conj Q T). }
    exists (f0::l). fold y. split.
    + split;[exists M,H,r;exact A|]. split.
      * exists (@nil BinNums.Z). split;[reflexivity|constructor].
      * split.
        -- exists H. split;[exact Q|]. split;[lia|]. exists H. exact (conj Q B).
        -- exists M,H,r. exact (conj A D).
    + split;[apply all_indep;exact Z|]. split.
      * change (number (f0::l) (head_height p 6)=Z.of_nat b) in Heat.
        unfold head_height in Heat. rewrite offset_ok,ladd_ok,scale_ok,Q in Heat.
        change (40*Qz+(40*Mz*f0+0)+(-2)*Z.of_nat H+ -Z.of_nat 6=Z.of_nat b)%Z in Heat.
        unfold raw1RB. cbn [hd]. rewrite !Nat2Z.inj_add,Nat2Z.inj_mul.
        replace (40*(Qz+Mz*f0))%Z with (40*Qz+40*Mz*f0)%Z by ring. lia.
      * split;[|exact (conj Q eq_refl)]. change (number (f0::l) (seed_power y)=Z.of_nat (b+2*H+6)). unfold seed_power.
        rewrite offset_ok,ladd_ok,scale_ok,(height A),(tally A).
        unfold vlevel. rewrite L. destruct (major R). lia.
Qed.
