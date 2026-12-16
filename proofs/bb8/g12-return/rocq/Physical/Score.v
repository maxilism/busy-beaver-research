(* maxilism | CC BY 4.0 *)
(** The level gains 29 iterations. The leading count only needs to
    dominate the previous level since we have a spare return. *)
From Coq Require Import String.
From Physical Require Export Halt SeedCount LevelGrowth.
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
From Physical Require Export GrowthStrong ChartBound.
From Residue Require Import Active Connect Projections.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans dispatch
  K f projection center_for.

Definition stage29 n i := Nat.iter (29*i) omega (29*n).
Lemma stage29_next n i b c :
  1<=n -> stage29 n i<=levB b ->
  ready b -> fits false b -> passB b c -> ready c ->
  stage29 n (S i)<=levB c /\ 16*stage29 n i<=pB c.
Proof.
  intros N B R F P V.
  destruct (ordinary_growth28 _ _ R F P V) as [A _].
  pose proof (ordinary_level29 _ _ R F P V) as D.
  assert (U:2<=stage29 n i).
  { unfold stage29. pose proof (it_up _ omega_steep (29*i) (29*n) ltac:(lia)). lia. }
  pose proof (it_base _ omega_steep omega_mono 29 _ _ U B) as T.
  replace (stage29 n (S i)) with (Nat.iter 29 omega (stage29 n i)).
  - pose proof (it_up _ omega_steep 28 (levB b) ltac:(lia)). lia.
  - unfold stage29. rewrite <-itplus. f_equal. lia.
Qed.

Theorem tail_growth29 m H v u :
  4<=H -> ginput v -> 2<=m -> m<turns H v -> 29*turns H v<=levB u ->
  arithmetic_tail H v u -> ready u -> live u ->
  exists T S, run_Z table1RB T S /\ 48*diagonal (29*m)<S<T.
Proof.
  intros J V M0 M1 U (E & L & I & Start & Other & Step) R Live.
  set (n:=turns H v) in *. set (k:=K H v) in *.
  assert (K0:75<=k) by
    (destruct (phase_class _ _ J V) as [b [A _]];unfold k;lia).
  set (P:=fun i b => I i b /\ ready b /\ live b /\ low_rows k b /\
      stage29 n i<=levB b /\ (1<=i -> 16*stage29 n (i-1)<=pB b)).
  assert (A:P 0 u).
  { unfold P. split;[exact Start|]. split;[exact R|]. split;[exact Live|].
    split;[exact L|]. split;[unfold stage29;rewrite Nat.mul_0_r,it0;exact U|lia]. }
  assert (D:forall i b, i<n -> P i b -> FirstExit.ordinary (projection k b) ->
    exists c, P (S i) c /\ step (Z.of_nat k) (projection k b) (projection k c)).
  { intros i b Q (B & Y & Z0 & Low & X0 & _) O.
    pose proof (usual_fit _ _ (Other i b ltac:(lia) Y B) (regular_ok _ _ K0 Low O)) as F.
    destruct (ordinary_ready _ Y F) as (c & Run & W & M).
    destruct (Step _ _ _ Q B Y F Run W M) as (Next & _ & Fresh & Low').
    destruct (stage29_next n i b c ltac:(lia) X0 Y F Run W) as [Level Lead].
    replace i with (S i-1) in Lead by lia.
    exists c. split.
    - exact (conj Next (conj W (conj (advance_live _ _ Z0 Run)
        (conj Low' (conj Level (fun _=>Lead)))))).
    - exact (fresh_step k _ _ ltac:(lia) Fresh). }
  destruct (proj2 (first_exit H v P (projection k) u J V A
    (initial_entry _ _ _ E) D)) as (b & (B & W & Reach & Low & _ & Lead) & S0').
  pose proof (translated_ok _ _ K0 Low S0') as Shift.
  destruct (finish_shifted _ _ Reach W (Other n b (Nat.le_refl _) W B) Shift)
    as (T & S & Run & Size).
  change (1<=n -> 16*stage29 n (n-1)<=pB b) in Lead.
  specialize (Lead ltac:(lia)).
  assert (D0:diagonal (29*m)<=stage29 n (n-1)).
  { unfold stage29,diagonal.
    pose proof (it_base _ omega_steep omega_mono (29*m) (29*m) (29*n) ltac:(lia) ltac:(lia)).
    pose proof (it_mono _ omega_steep (29*m) (29*(n-1)) (29*n) ltac:(lia) ltac:(lia)). lia. }
  exists T,S. split;[exact Run|lia].
Qed.


Theorem score_bound :
  exists T S, run_Z "1RB1RG_1RC0LB_1LD1LB_1RE0LC_1RB0RF_0RG1RH_1RA1RF_1RE1RZ"%string T S /\
    48*diagonal (29*Nat.iter 39 omega 5)<S<T.
Proof.
  pose proof arithmetic1RB as ProofData. destruct initial_ready as (a & b & k & h & t & u & P & R & F).
  destruct (ProofData _ _ _ _ _ _ P R F) as
    (H & d & x & v & J & V & M & C0 & L & B & Tail).
  pose proof (turns39_5 H d x v V M C0 L) as N.
  pose proof (proj1 (count_exact H x v V C0 L)) as E.
  pose proof (it_up _ omega_steep 39 5 ltac:(lia)).
  pose proof (opening_size x H C0 L).
  pose proof (it_up _ omega_steep 37 38 ltac:(lia)).
  assert (U:29*turns H v<=levB u).
  { pose proof (seed_ceiling H d v J V M). unfold Bound.raw in B. lia. }
  destruct (tail_growth29 (Nat.iter 39 omega 5) H v u ltac:(lia) V ltac:(lia) N U Tail R
    (live_phase1RB _ _ _ _ _ _ P)) as (T & S & Run & Size).
  exists T,S. exact (conj Run Size).
Qed.

Theorem stronger_bound :
  48*diagonal (28*diagonal 38) < 48*diagonal (29*Nat.iter 39 omega 5).
Proof.
  pose proof turns39_5_gt as G.
  assert (L:2<=diagonal 38).
  { unfold diagonal. pose proof (it_up _ omega_steep 38 38 ltac:(lia)). lia. }
  set (x:=28*diagonal 38). set (y:=29*Nat.iter 39 omega 5).
  assert (X:2<=x) by (unfold x;lia).
  assert (Y:x<y) by (unfold x,y;lia).
  unfold diagonal at 1 2.
  pose proof (it_mono _ omega_steep x y x X ltac:(lia)).
  pose proof (it_base _ omega_steep omega_mono y x y X ltac:(lia)). lia.
Qed.

Check score_bound.
Print Assumptions score_bound.
Print Assumptions stronger_bound.
