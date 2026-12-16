(* maxilism | CC BY 4.0 *)
(** Rebuild an honest table from just the boundary coordinates, discarding
    the previous history except for two stamps. *)
From Physical Require Export Ranks.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans.
Definition folded (H:history) e h : history :=
  fun i a => (i=0 /\ a=h) \/ (i=1 /\ H e a).
Lemma compress H k r e v i a h :
  frame H k r e 3 v -> two H e k k v -> H i a -> i<e -> h<=a ->
  frame (folded H e h) k r 1 3 v /\ two (folded H e h) 1 k k v.
Proof.
  intros F [U V] A I L. pose proof (fbudget F) as B. split.
  - destruct F as [_ X Y Z]. constructor;[|exact X|exact Y|exact Z].
    constructor;[exact (blevel B)|exact (bsize B)| | | |].
    + intros p x q y [[-> ->]|[-> P]] [[-> ->]|[-> Q]] R;try lia.
      eapply Nat.le_trans;[apply gap_inc;exact L|exact (border B _ _ _ _ A Q I)].
    + intros p x [[-> _]|[-> _]];lia.
    + intros p x [[_ ->]|[_ W]];[pose proof (btop B A);lia|exact (btop B W)].
    + intros p x [[_ ->]|[-> W]] D;[|lia].
      eapply Nat.le_trans;[apply gap_inc;exact L|exact (bgap B A I)].
  - split; [destruct U|destruct V];constructor;try assumption;right;auto.
Qed.
Local Transparent target.
Lemma min_target i : target 0<=target i.
Proof.
  unfold target. rewrite it0. pose proof GSeed.seed_lb.
  pose proof (it_up _ omega_steep i GSeed.seed ltac:(lia));lia.
Qed.
Local Opaque target.
Lemma at_boundary y p x l s :
  forallb (fun b=>b) (tests y p x)=true -> honest y l s ->
  exists u, ready u /\ vals l [p;x]=marksB u /\ s=stateB u /\
    number l (high y)=Z.of_nat (levB u).
Proof.
  intros C (H & k & r & M).
  destruct s as [h z v]. change (models y l h z v H k r) in M.
  unfold tests in C. cbn [forallb] in C. repeat rewrite andb_true_iff in C.
  destruct C as (F & N & T & Link & E & Upper & Lower & PP & XX & A & B & _).
  rewrite (flag_ok M) in F. destruct z;[discriminate|].
  apply Nat.leb_le in N. apply Nat.ltb_lt in E.
  pose proof (wallet_ok M) as W. pose proof (funds W) as Sp.
  pose proof (count_vars W) as L.
  pose proof (latest_level M) as K0.
  pose proof (leq_ok _ _ _ Upper _ Sp L) as U.
  pose proof (leq_ok _ _ _ Lower _ Sp L) as D.
  pose proof (leq_ok _ _ _ PP _ Sp L) as P.
  pose proof (leq_ok _ _ _ XX _ Sp L) as X.
  rewrite lit_ok in P. rewrite lit_ok,(height M) in D.
  destruct (current W) as (a & j & O & _ & Q & _). rewrite (height M),Q in U.
  assert (Data:frame H k r (epoch y) 3 v /\ two H (epoch y) k k v).
  { pose proof (fringe M) as Z. pose proof (entries M) as Pe.
    unfold matched in T. destruct (peeks y) as [|m|];[discriminate| |discriminate].
    destruct Pe as (u & J & R). pose proof (agrees_ok _ _ T l) as Y.
    rewrite K0,J in Y. apply Nat2Z.inj in Y. subst u. exact (conj Z R). }
  destruct (compress _ _ _ _ _ _ _ h (proj1 Data) (proj2 Data) O E ltac:(lia)) as [Fr Two].
  pose proof (agrees_ok _ _ Link l) as J.
  rewrite K0,offset_ok,lsub_ok,scale_ok,(tally M) in J.
  pose proof (record_best W) as Best. pose proof (min_target (ticks (purse y))) as Bound.
  set (u:=Seam k (Z.to_nat (number l p)) (Z.to_nat (number l x)) h v).
  exists u. split.
  - unfold ready,xinput,hinput,jinput,u. cbn [levB pB xB hB vB]. rewrite Z2Nat.id by lia.
    split;[lia|]. split;[lia|]. split;[exact J|]. split;[lia|]. split.
    + exists (folded H (epoch y) h),r. split;[exact Fr|]. split;[exact Two|left;auto].
    + rewrite <-(height M),<-(tally M). intros [|];apply (axis_sound _ _ _ _ _ _ N Sp L);assumption.
  - split;[|exact (conj eq_refl K0)]. unfold vals,marksB,u. cbn [map pB xB].
    rewrite !Z2Nat.id by lia. reflexivity.
Qed.
Lemma profile_ok D : passing D=true -> exists y p x, D=Some (y,[p;x]) /\ forallb (fun b=>b) (tests y p x)=true.
Proof.
  unfold passing. destruct D as [[y [|p [|x [|q t]]]]|];intro E;try discriminate E.
  exists y,p,x. auto.
Qed.
