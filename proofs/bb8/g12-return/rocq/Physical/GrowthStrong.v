(* maxilism | CC BY 4.0 *)
(** Twenty-eight iterations of omega in each ordinary return. *)
From GCert Require Import Frame.
From Branch Require Import Bound.
From Physical Require Export GrowthPower.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans dispatch
  power_run1RB chart aChart marksChart.

Definition power_bound1RB a i w := (16*Z.of_nat (Nat.iter i omega a)<=w)%Z.

Lemma power_update1RB a i y z l s :
  2<=a -> honest y l s -> power_bound1RB a i (number l z) ->
  test_omega1RB y z=true -> power_bound1RB a (S i) (number l (heat (purse y))).
Proof.
  intros L (H & k & r & M) B T.
  pose proof (wallet_ok M) as W.
  destruct (current W) as (d & j & _ & [_ Big] & Val & Level & _).
  pose proof (leq_ok _ _ _ T l (funds W) (count_vars W)) as U.
  rewrite offset_ok,scale_ok,Level in U.
  unfold power_bound1RB in *. rewrite Val,its.
  pose proof (it_up _ omega_steep i a L).
  pose proof (big_exp j (Nat.iter i omega a) ltac:(lia) ltac:(lia)).
  specialize (Big ltac:(lia)). lia.
Qed.

Lemma power_trace1RB_ok a ps i x m w y n z j l r :
  2<=a -> honest x l r -> safe (vals l m) -> power_bound1RB a i (number l w) ->
  power_trace1RB ps i x m w=Some (y,n,z,j) ->
  exists f s, honest y f s /\ power_bound1RB a j (number f z) /\
    runPlans ps (vals l m) r (vals f n) s.
Proof.
  revert i x m w l r.
  induction ps as [|p ps IH];intros i x m w l r A H S0' B T.
  - injection T as <- <- <- <-.
    exists l,r. exact (conj H (conj B (rp_nil _ _))).
  - cbn [power_trace1RB] in T.
    destruct (advance_plan carrying p (x,w) m) as [[[b u] v]|] eqn:D;[|discriminate].
    destruct (advance_scalar carrying _ (carrying_sound (number l w))
      p (x,w) m (b,u) v l r (conj H eq_refl) S0' D)
      as (g & t & [Y E] & P).
    cbn [fst snd] in Y,E. rewrite <-E in B.
    destruct (_ && _) eqn:Q.
    + apply andb_true_iff in Q as [_ C].
      destruct (IH _ _ _ _ _ _ A Y (proj1 (proj2 P))
        (power_update1RB _ _ _ _ _ _ A Y B C) T) as (f & s & V & Z0 & R).
      exists f,s. exact (conj V (conj Z0 (rp_cons _ _ _ _ _ _ _ _ P R))).
    + destruct (IH _ _ _ _ _ _ A Y (proj1 (proj2 P)) B T)
        as (f & s & V & Z0 & R).
      exists f,s. exact (conj V (conj Z0 (rp_cons _ _ _ _ _ _ _ _ P R))).
Qed.

Lemma power_data1RB : exists y p q w, power_run1RB=Some (y,[p;q],w,28) /\
  leq (size y) w p=true /\
  leq (size y) w (offset (lsub (indexJ y) (scale 2 q)) 1)=true.
Proof.
  pose proof power_test1RB_ok as T. unfold power_test1RB in T.
  destruct power_run1RB as [[[[y [|p [|q [|z n]]]] w] i]|] eqn:E;try discriminate T.
  repeat rewrite andb_true_iff in T. destruct T as [[L P] Q].
  apply Nat.eqb_eq in L. subst i.
  exists y,p,q,w. exact (conj eq_refl (conj P Q)).
Qed.

Local Transparent power_run1RB.
Theorem ordinary_growth28 u v : ready u -> fits false u -> passB u v -> ready v ->
  16*Nat.iter 28 omega (levB u)<=pB v /\
  16*Nat.iter 28 omega (levB u)<=levB v.
Proof.
  intros R F P V.
  destruct power_data1RB as (y & p & q & w & D & G & L).
  destruct (encode _ _ R F) as (U & l & H & M & A).
  destruct R as (_ & _ & _ & _ & (J & r & Fr & _) & _).
  pose proof (blevel (fbudget Fr)) as Begin.
  assert (Y:safe (vals l (marksChart false))) by
    (rewrite M;unfold shortB;repeat constructor;lia).
  assert (Start:power_bound1RB (levB u) 0 (number l (scale 16 (aChart false)))).
  { unfold power_bound1RB. rewrite scale_ok,A,it0. lia. }
  unfold power_run1RB in D.
  destruct (power_trace1RB_ok (levB u) ordinaryPlans 0 (chart false) (marksChart false) (scale 16 (aChart false)) y [p;q] w 28 l (stateB u) ltac:(lia) H Y Start D)
    as (g & s & (I' & k' & r' & X') & B & Run).
  rewrite M in Run.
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
  rewrite offset_ok,lsub_ok,scale_ok,(tally X'),Q0 in L0.
  cbn [stateB flag vec] in L0.
  destruct V as (_ & _ & Eq & _). unfold jinput,xinput in Eq. unfold extra in P0.
  unfold power_bound1RB in B. lia.
Qed.
