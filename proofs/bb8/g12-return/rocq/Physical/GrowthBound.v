(* maxilism | CC BY 4.0 *)
(** Use the 28-step growth witness inside the five-adic induction.
    The initial raw bound covers the larger diagonal argument because
    the seed depth is exactly 36 times the number of returns plus 42. *)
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

Lemma live_phase1RB a b k h t u : phase0 a b k h t u -> live u.
Proof.
  intros [Init Prefix].
  destruct restart1RB as (d & Entry & n & Start).
  pose proof (origin_exact _ _ _ _ _ _ Init Entry) as E.
  destruct Init as (_ & _ & _ & _ & _ & T & _).
  set (base:=landing a b k h t).
  assert (L:running1RB base word1RB (markers a b k) (State (h-2) true t)).
  { split;[exact T|constructor]. }
  destruct (play1RB base _ _ _ prefix_word _ _ _ _ Prefix L) as [V Path].
  destruct (normalize1RB _ _ Path) as [m H].
  rewrite E in Start.
  exists (n+m). split;[exact V|exact (multistep_trans _ _ _ _ _ _ Start H)].
Qed.

Definition stage28 n i := Nat.iter (28*i) omega (28*n).
Lemma stage28_next n i b c :
  1<=n -> stage28 n i<=levB b ->
  ready b -> fits false b -> passB b c -> ready c ->
  stage28 n (S i)<=levB c /\ 16*stage28 n (S i)<=pB c.
Proof.
  intros N B R F P V.
  destruct (ordinary_growth28 _ _ R F P V) as [A D].
  assert (U:2<=stage28 n i).
  { unfold stage28. pose proof (it_up _ omega_steep (28*i) (28*n) ltac:(lia)). lia. }
  pose proof (it_base _ omega_steep omega_mono 28 _ _ U B) as T.
  replace (stage28 n (S i)) with (Nat.iter 28 omega (stage28 n i)).
  - lia.
  - unfold stage28. rewrite <-itplus. f_equal. lia.
Qed.

Theorem tail_growth28 H v u :
  4<=H -> ginput v -> 1<=turns H v -> 28*turns H v<=levB u ->
  arithmetic_tail H v u -> ready u -> live u ->
  exists T S, run_Z table1RB T S /\ 48*diagonal (28*turns H v)<S<T.
Proof.
  intros J V N U (E & L & I & Start & Other & Step) R Live.
  set (n:=turns H v) in *. set (k:=K H v) in *.
  assert (K0:75<=k) by
    (destruct (phase_class _ _ J V) as [b [A _]];unfold k;lia).
  set (P:=fun i b => I i b /\ ready b /\ live b /\ low_rows k b /\
      stage28 n i<=levB b /\ (1<=i -> 16*stage28 n i<=pB b)).
  assert (A:P 0 u).
  { unfold P. split;[exact Start|]. split;[exact R|]. split;[exact Live|].
    split;[exact L|]. split;[unfold stage28;rewrite Nat.mul_0_r,it0;exact U|lia]. }
  assert (D:forall i b, i<n -> P i b -> FirstExit.ordinary (projection k b) ->
    exists c, P (S i) c /\ step (Z.of_nat k) (projection k b) (projection k c)).
  { intros i b Q (B & Y & Z0 & Low & X0 & _) O.
    pose proof (usual_fit _ _ (Other i b ltac:(lia) Y B) (regular_ok _ _ K0 Low O)) as F.
    destruct (ordinary_ready _ Y F) as (c & Run & W & M).
    destruct (Step _ _ _ Q B Y F Run W M) as (Next & _ & Fresh & Low').
    destruct (stage28_next _ _ _ _ N X0 Y F Run W) as [Level Lead].
    exists c. split.
    - exact (conj Next (conj W (conj (advance_live _ _ Z0 Run)
        (conj Low' (conj Level (fun _=>Lead)))))).
    - exact (fresh_step k _ _ ltac:(lia) Fresh). }
  destruct (proj2 (first_exit H v P (projection k) u J V A
    (initial_entry _ _ _ E) D)) as (b & (B & W & Reach & Low & _ & Lead) & S0').
  pose proof (translated_ok _ _ K0 Low S0') as Shift.
  destruct (finish_shifted _ _ Reach W (Other n b (Nat.le_refl _) W B) Shift)
    as (T & S & Run & Size).
  specialize (Lead N). change (16*diagonal (28*n)<=pB b) in Lead.
  exists T,S. split;[exact Run|lia].
Qed.

Theorem growth28_turns : arithmetic_remaining ->
  exists H v T S, run_Z table1RB T S /\ diagonal 38 < turns H v /\
                  48*diagonal (28*turns H v)<S<T.
Proof.
  intro ProofData. destruct initial_ready as (a & b & k & h & t & u & P & R & F).
  destruct (ProofData _ _ _ _ _ _ P R F) as
    (H & d & x & v & J & V & M & C0 & L & B & Tail).
  pose proof (proj1 (count_exact H x v V C0 L)) as E.
  pose proof (depth_count H d v x _ J V M C0 L E) as N.
  pose proof (opening_size x H C0 L).
  pose proof (it_up _ omega_steep 37 38 ltac:(lia)).
  assert (U:28*turns H v<=levB u).
  { pose proof (seed_ceiling H d v J V M). unfold Bound.raw in B. lia. }
  destruct (tail_growth28 H v u ltac:(lia) V ltac:(lia) U Tail R
    (live_phase1RB _ _ _ _ _ _ P)) as (T & S & Run & Size).
  exists H,v,T,S. exact (conj Run (conj N Size)).
Qed.

Theorem chart_bound28 : arithmetic_remaining ->
  exists T S, run_Z table1RB T S /\ 48*diagonal (28*diagonal 38)<S<T.
Proof.
  intro A. destruct (growth28_turns A) as (H & v & T & S & Run & N & Size).
  assert (D:2<=diagonal 38).
  { unfold diagonal. pose proof (it_up _ omega_steep 38 38 ltac:(lia)). lia. }
  pose proof (diagonal_up (28*diagonal 38) (28*turns H v) ltac:(lia) ltac:(lia)).
  exists T,S. split;[exact Run|lia].
Qed.
