(* maxilism | CC BY 4.0 *)
(** Recover the launch coordinates from any sound continuation of the cut. *)
From Physical Require Export SeedContract.
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
From Residue Require Import Digits.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table launch
  prefixPlans ordinaryPlans exitPlans firstPlans seed_early seed_plan
  seed_late seed_pre seed_post Qz Mz denom1RB delay1RB.

Lemma seed_app ps qs m r n s b g :
  runPlans ps m r n s -> runPlans qs n s b g -> runPlans (ps++qs) m r b g.
Proof.
  intro P0. induction P0;intro Q;[exact Q|].
  cbn [app]. econstructor;[eassumption|auto].
Qed.

Lemma seed_merge a b k h t m r n s : seed_prefix a b k h t m r ->
  runPlans seed_rest m r n s ->
  runPlans prefixPlans (markers a b k) (State (h-2) true t) n s.
Proof.
  intros (g & Early & First) Late.
  destruct seed_layout as (A & B & D).
  rewrite A. eapply seed_app;[exact Early|].
  unfold seed_rest in Late.
  inversion Late as [|? ? ? ? e j ? ? S0' L];subst.
  destruct S0' as (X & Y & U & V).
  eapply rp_cons;[|exact L]. unfold scalar. rewrite B,D.
  split;[exact X|]. split;[exact Y|]. split;[|exact V].
  rewrite app_assoc. eapply follows_cat;[exact First|exact U].
Qed.

Theorem seed_end a b k h t u H v m r y p q z y' p' q' f s :
  phase0 a b k h t u -> ready u -> seed_prefix a b k h t m r ->
  runPlans seed_rest m r (vals f [p;q]) s -> honest y f s ->
  seed_eq y q z y' q'=true -> launch=Some(y',[p';q']) ->
  number f z=Digits.raw H v ->
  Bound.raw H v<levB u /\ output1RB y' q' f u /\ s=stateB u.
Proof.
  intros [_ Start] (_ & _ & Link & _) Pre Post (J & g & d & M) Eq _ Value.
  destruct (runPlans_det _ _ _ _ _ (seed_merge _ _ _ _ _ _ _ _ _ Pre Post)
    _ _ Start) as [Marks E]. subst s.
  change (models y f (hB u) false (vB u) J g d) in M.
  unfold seed_eq in Eq. repeat rewrite andb_true_iff in Eq.
  destruct Eq as [[[[[[[X R] I] L] _] _] Less] High].
  change (number f p::number f q::[]=Z.of_nat (pB u)::xinput u::[]) in Marks.
  injection Marks as _ Q.
  pose proof (agrees_ok _ _ High f) as Lev.
  rewrite offset_ok,lsub_ok,scale_ok,(tally M),Q in Lev.
  unfold jinput in Link. rewrite <- Link in Lev.
  pose proof (less_ok _ _ _ Less f (funds (wallet_ok M)) (count_vars (wallet_ok M))) as B.
  rewrite Value,Lev in B. change (Z.of_nat (Bound.raw H v)<Z.of_nat (levB u))%Z in B.
  split;[lia|]. split;[|reflexivity]. unfold output1RB.
  rewrite <-(agrees_ok _ _ X f),<-(agrees_ok _ _ R f),
     <-(agrees_ok _ _ I f),<-(agrees_ok _ _ L f).
  exact (conj Q (conj (height M) (conj (tally M) Lev))).
Qed.
