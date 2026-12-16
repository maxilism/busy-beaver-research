(* maxilism | CC BY 4.0 *)
(** Every ready ordinary transition supplies both growth witnesses.
    Plan 12 exposes one sufficiently large value. The rest of the run
    propagates its affine expression to both final marker comparisons. *)
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
From Physical Require Export GrowthTest.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans dispatch
  early1RB late1RB mid1RB last1RB chart aChart marksChart.

(** The pulse witness is a small legal input with implicit padding.
    Its cap lies well below the lower bound for the actual exposure. *)
Lemma small_raw1RB j k : 2<=j -> j+2<=k ->
  raw j [4]<=big k 2.
Proof.
  intros J K0.
  pose proof (cap j ltac:(lia) [4] 12 ltac:(lia) ltac:(repeat constructor)) as C.
  pose proof (big_grows j ltac:(lia)) as G.
  pose proof (G 6 ltac:(lia)) as D.
  pose proof (big_head j J) as H.
  pose proof (big_inc j ltac:(lia) 2 96 ltac:(lia) ltac:(lia)) as U.
  pose proof (big_inc j ltac:(lia) 96 (big j 6) ltac:(lia) ltac:(lia)) as V.
  pose proof (G (big j (big j 6)) ltac:(lia)) as A.
  assert (B:GTwo.second (f j [4])<=big j 96).
  { change (below (big j 96) (f j [4])) in C.
    pose proof (below_hd4 (big j 96) _ ltac:(lia) (below_tl _ _ C)) as X.
    unfold GTwo.second. destruct (tl (f j [4]));cbn [hd] in *;lia. }
  eapply Nat.le_trans;[|exact (big2_raise (S (S j)) k ltac:(lia) ltac:(lia))].
  rewrite big2,bigS by lia.
  change (raw j [4] <= big j (big j (big j 6))-2-2). unfold raw. lia.
Qed.

Lemma run_join1RB ps qs m r n s o t :
  runPlans ps m r n s -> runPlans qs n s o t -> runPlans (ps++qs) m r o t.
Proof.
  intro R. induction R;intro Q;[exact Q|]. cbn [app]. econstructor;eauto.
Qed.
Lemma growth_data1RB : exists x a m y w p q,
  mid1RB=Some ((x,a),m) /\
  leq (size x) (offset a 5) (born (purse x))=true /\
  last1RB x m=Some ((y,w),[p;q]) /\
  leq (size y) w p=true /\
  leq (size y) w (offset (lsub (indexJ y) (scale 2 q)) 1)=true.
Proof.
  pose proof growth_test1RB_passed as T. unfold growth_test1RB in T.
  destruct mid1RB as [[[x a] m]|] eqn:E;[|discriminate].
  destruct (last1RB x m) as [[[y w] [|p [|q [|z n]]]]|] eqn:F;try discriminate T.
  injection T as A B C. exists x,a,m. exists y,w,p,q. exact (conj eq_refl (conj A (conj F (conj B C)))).
Qed.

Local Transparent mid1RB last1RB early1RB late1RB.
Theorem ordinary_exposure1RB u v : ready u -> fits false u -> passB u v -> ready v ->
  exists j d, levB u+5<=j /\ large d j /\ d<=pB v /\ d<=levB v.
Proof.
  intros R F P V.
  destruct growth_data1RB as (x & a & m & y & w & p & q & D & B & E & G & L).
  destruct (encode _ _ R F) as (U & l & H & M & A).
  assert (Y:safe (vals l (marksChart false))) by
    (rewrite M;unfold shortB;repeat constructor;lia).
  unfold mid1RB in D. unfold last1RB in E.
  destruct (drive_scalar carrying _ (carrying_sound (Z.of_nat (levB u)))
    early1RB (chart false,aChart false) _ (x,a) m l (stateB u) (conj H A) Y D)
    as (f & t & [(I & k & r & X) A1] & Safe & Run1).
  cbn [fst snd] in X,A1.
  pose proof (wallet_ok X) as W.
  pose proof (leq_ok _ _ _ B f (funds W) (count_vars W)) as Bound.
  destruct (current W) as (d & j & _ & Large & Val & Level & _).
  rewrite offset_ok,A1,Level in Bound.
  destruct (drive_scalar carrying _ (carrying_sound (Z.of_nat d))
    late1RB (x,heat (purse x)) m (y,w) [p;q] f t (conj (ex_intro _ I (ex_intro _ k (ex_intro _ r X))) Val) Safe E)
    as (g & s & [(I' & k' & r' & X') A2] & _ & Run2).
  cbn [fst snd] in X',A2.
  pose proof (run_join1RB _ _ _ _ _ _ _ _ Run1 Run2) as Run.
  unfold early1RB,late1RB in Run. rewrite firstn_skipn,M in Run.
  pose proof (bumped_run _ _ _ _ _ (extra u) Run ltac:(unfold extra;lia)
    (proj1 all_independent)) as Bump.
  assert (T:bump (extra u) (shortB u)=marksB u).
  { unfold bump,extra,shortB,marksB. f_equal;lia. }
  rewrite T in Bump.
  destruct (runPlans_det _ _ _ _ _ Bump _ _ P) as [Z0 Eq].
  subst s.
  unfold vals,bump,marksB in Z0. cbn [map] in Z0. injection Z0 as P0 Q0.
  pose proof (wallet_ok X') as W'.
  pose proof (leq_ok _ _ _ G g (funds W') (count_vars W')) as G0.
  pose proof (leq_ok _ _ _ L g (funds W') (count_vars W')) as L0.
  rewrite A2 in G0. rewrite A2,offset_ok,lsub_ok,scale_ok,(tally X'),Q0 in L0.
  cbn [stateB flag vec] in L0.
  destruct V as (_ & _ & Eq & _). unfold jinput,xinput in Eq. unfold extra in P0.
  exists j,d. split;[lia|]. split;[exact Large|lia].
Qed.

Theorem ordinary_gains u v : ready u -> fits false u -> passB u v -> ready v -> gains u v.
Proof.
  intros R F P V.
  destruct (ordinary_exposure1RB _ _ R F P V) as
    (j & d & J & [_ Big] & P0 & A0).
  pose proof (small_raw1RB (levB u+2) j ltac:(lia) ltac:(lia)).
  specialize (Big ltac:(lia)).
  assert (G:ginput [4]) by (split;[split;[reflexivity|cbn;lia]|constructor]).
  exists (levB u+2),(levB u+2),[4],[4].
  split;[lia|]. split;[lia|]. split;[exact G|]. split;[exact G|lia].
Qed.
