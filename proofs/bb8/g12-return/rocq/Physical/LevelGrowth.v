(* maxilism | CC BY 4.0 *)
(** The common 28-step estimate for both outputs can be complemented
    by a level-only estimate with one more iteration of omega. *)
From GCert Require Import Frame.
From Physical Require Export LevelTest.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans dispatch
  early1RB late1RB mid1RB extra29 chart aChart marksChart.

Lemma extra29_data : exists x a m y p q w,
  mid1RB=Some ((x,a),m) /\ test_omega1RB x (scale 16 a)=true /\
  extra29 x m=Some (y,[p;q],w,28) /\
  leq (size y) w (offset (lsub (indexJ y) (scale 2 q)) 1)=true.
Proof.
  pose proof extra29_passed as T. unfold extra29_test in T.
  destruct mid1RB as [[[x a] m]|] eqn:E;[|discriminate T].
  destruct (extra29 x m) as [[[[y [|p [|q [|z n]]]] w] i]|] eqn:F;try discriminate T.
  repeat rewrite andb_true_iff in T. destruct T as [[A B] L].
  apply Nat.eqb_eq in B. subst i.
  exists x,a,m. exists y,p,q,w. exact (conj eq_refl (conj A (conj F L))).
Qed.

Local Transparent mid1RB extra29 early1RB late1RB.
Theorem ordinary_level29 u v : ready u -> fits false u -> passB u v -> ready v ->
  16*Nat.iter 29 omega (levB u)<=levB v.
Proof.
  intros R F P V.
  destruct extra29_data as (x & a & m & y & p & q & w & D & B & E & L).
  destruct (encode _ _ R F) as (U & l & H & M & A).
  destruct R as (_ & _ & _ & _ & (J & r & Fr & _) & _).
  pose proof (blevel (fbudget Fr)) as Begin.
  assert (Y:safe (vals l (marksChart false))) by
    (rewrite M;unfold shortB;repeat constructor;lia).
  unfold mid1RB in D. unfold extra29 in E.
  destruct (drive_scalar carrying _ (carrying_sound (Z.of_nat (levB u)))
    early1RB (chart false,aChart false) _ (x,a) m l (stateB u) (conj H A) Y D)
    as (f & t & [X A1] & Safe & Run1).
  cbn [fst snd] in X,A1.
  assert (Start:power_bound1RB (levB u) 0 (number f (scale 16 a))).
  { unfold power_bound1RB. rewrite scale_ok,A1,it0. lia. }
  pose proof (power_update1RB (levB u) 0 x (scale 16 a) f t ltac:(lia) X Start B)
    as Rise.
  assert (First:power_bound1RB (omega (levB u)) 0 (number f (heat (purse x)))).
  { unfold power_bound1RB in *. rewrite its,it0 in Rise. rewrite it0. exact Rise. }
  pose proof (omega_steep (levB u) ltac:(lia)).
  destruct (power_trace1RB_ok (omega (levB u)) late1RB 0 x m (heat (purse x))
    y [p;q] w 28 f t ltac:(lia) X Safe First E)
    as (g & s & (I' & k' & r' & X') & Final & Run2).
  pose proof (run_join1RB _ _ _ _ _ _ _ _ Run1 Run2) as Run.
  unfold early1RB,late1RB in Run. rewrite firstn_skipn,M in Run.
  pose proof (bumped_run _ _ _ _ _ (extra u) Run ltac:(unfold extra;lia)
    (proj1 all_independent)) as Bump.
  assert (T:bump (extra u) (shortB u)=marksB u).
  { unfold bump,extra,shortB,marksB. f_equal;lia. }
  rewrite T in Bump.
  destruct (runPlans_det _ _ _ _ _ Bump _ _ P) as [Z0 Eq].
  subst s.
  unfold vals,bump,marksB in Z0. cbn [map] in Z0. injection Z0 as _ Q0.
  pose proof (wallet_ok X') as W'.
  pose proof (leq_ok _ _ _ L g (funds W') (count_vars W')) as L0.
  rewrite offset_ok,lsub_ok,scale_ok,(tally X'),Q0 in L0.
  cbn [stateB flag vec] in L0.
  destruct V as (_ & _ & Eq & _). unfold jinput,xinput in Eq.
  unfold power_bound1RB in Final. rewrite (itr omega 28 (levB u)). lia.
Qed.
