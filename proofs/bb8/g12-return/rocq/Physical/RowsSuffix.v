(* maxilism | CC BY 4.0 *)
(** Lift the lower bound on producing levels at the first strict
    crossing. The old valuation list is still present at that point. *)
From Physical Require Export RowsPrefix.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans dispatch launch
  Qz Mz seed_rest rising1RB pre1RB post1RB transition1RB guard75.

Lemma stamp_raise1RB H d j i a : H<j ->
  stamp1RB H d j i a -> stamp1RB (S H) d j i a.
Proof.
  intros B (v & (J & _ & V & L) & E).
  exists v. exact (conj (conj J (conj B (conj V L))) E).
Qed.
Lemma tracked_raise1RB H d l x y t s :
  length l=75 -> number l (high x)=Z.of_nat H ->
  tracked1RB H d l y t s -> raise1RB x y=true ->
  tracked1RB (S H) d l y t s.
Proof.
  intros L X (M & (xs & T & _) & (k & U & _ & P) & F) R.
  destruct (honest_info _ _ _ M) as (Sp & N & _).
  unfold raise1RB in R. apply andb_true_iff in R as [B A].
  apply andb_true_iff in B as [D Y]. apply Nat.eqb_eq in D.
  assert (E:xs=[]) by (rewrite T,length_app in N; destruct xs;[reflexivity|cbn [length] in N;lia]).
  subst xs. cbn [app] in T. subst t.
  destruct (peeks y) as [|p|] eqn:Pe;try discriminate A.
  destruct P as (j & J & B1 & B2).
  pose proof (less_ok _ _ _ Y l Sp N) as Z1.
  pose proof (less_ok _ _ _ A l Sp N) as Z2.
  rewrite X,U in Z1. rewrite X,J in Z2.
  split;[exact M|]. split;[exists ([]:list Z);split;[reflexivity|constructor]|].
  split;[|exact F]. exists k. split;[exact U|]. split;[lia|].
  rewrite Pe. exists j. split;[exact J|].
  exact (conj (stamp_raise1RB H d j _ _ ltac:(lia) B1)
              (stamp_raise1RB H d k _ _ ltac:(lia) B2)).
Qed.
Lemma join_runs1RB p q m r n s o t :
  runPlans p m r n s -> runPlans q n s o t -> runPlans (p++q) m r o t.
Proof.
  intros A B. induction A;[exact B|]. cbn [app]. econstructor;eauto.
Qed.
Lemma combine1RB m r n s o t u w :
  runPlans rising1RB m r n s ->
  safe n -> follows (pre1RB++dip) s u ->
  runPlans trailing1RB n u o t ->
  w=seed_rest -> runPlans w m r o t.
Proof.
  intros B S0 F R ->. destruct layout1RB as (A & D & E).
  rewrite A. eapply join_runs1RB;[exact B|].
  unfold trailing1RB in R. inversion R as [|? ? ? ? a b ? ? Q W];subst.
  econstructor;[|exact W]. destruct Q as (_ & L & P & G).
  split;[exact S0|]. split;[exact L|]. rewrite D,E. split;[|exact G].
  rewrite app_assoc. exact (follows_cat _ _ _ _ _ F P).
Qed.

Definition dip_ok1RB :=
  forall floor bound base x m y n l r,
  tracked1RB floor bound base x l r -> dipped x m=Some (y,n) ->
  exists t s, tracked1RB floor bound base y t s /\ vals t n=vals l m /\ follows dip r s.
Definition guard_ok1RB :=
  forall floor bound base, sound (Protected.altMach (length base)) (tracked1RB floor bound base).

Theorem suffix1RB_run H d l x m r y n :
  guard_ok1RB -> dip_ok1RB ->
  length l=75 -> number l (high x)=Z.of_nat H ->
  tracked1RB H d l x l r -> safe (vals l m) ->
  suffix1RB x m=Some (y,n) ->
  exists f s, tracked1RB (S H) d l y f s /\ runPlans seed_rest (vals l m) r (vals f n) s.
Proof.
  intros Guard Dip L X M Safe D.
  assert (G:forall j, sound guard75 (tracked1RB j d l)).
  { intro j. pose proof (Guard j d l) as E. rewrite L in E. exact E. }
  unfold suffix1RB,start1RB in D.
  destruct (drive guard75 rising1RB x m) as [[a p]|] eqn:U;[|discriminate].
  destruct (raise1RB x a) eqn:B;[|discriminate].
  destruct (pass guard75 pre1RB a p) as [[b q]|] eqn:W;[|discriminate].
  destruct (dipped b q) as [[c o]|] eqn:T;[|discriminate].
  destruct (drive_scalar _ _ (G H) _ _ _ _ _ _ _ M Safe U)
    as (f & s & Y & F & R).
  pose proof (tracked_raise1RB _ _ _ _ _ _ _ L X Y B) as A.
  destruct (pass_ok _ _ (G (S H)) _ _ _ _ _ _ _ A W)
    as (g & u & Z & V & P).
  destruct (Dip _ _ _ _ _ _ _ _ _ Z T) as (i & v & C & J & Q).
  rewrite V in J.
  destruct (drive_scalar _ _ (G (S H)) _ _ _ _ _ _ _ C ltac:(rewrite J;exact F) D)
    as (j & w & N & _ & Run).
  rewrite J in Run. exists j,w. split;[exact N|].
  exact (combine1RB _ _ _ _ _ _ _ _ R F (follows_cat _ _ _ _ _ P Q) Run eq_refl).
Qed.
