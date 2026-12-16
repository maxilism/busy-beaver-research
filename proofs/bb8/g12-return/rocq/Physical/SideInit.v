(* maxilism | CC BY 4.0 *)
(** The signed entry condition at the first boundary, independently of
    choosing a producing level or opening witness. *)
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
From Physical Require Export ResidueChart.
Set Default Goal Selector "!".
Open Scope Z_scope.

Definition side_test (D:option (table*list lin)) :=
 match D with
 | Some (y,[p;x]) =>
    divides sideMod (offset x (-3)) &&
    divides sideMod (offset (regH y) 30) &&
    divides sideMod (offset (indexJ y) (-(11+20*Qz)))
 | _ => false end.
Lemma side_launch : side_test launch=true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table Qz Mz sideMod
  prefixPlans ordinaryPlans exitPlans firstPlans dispatch.
Lemma side_read y p x l u :
  honest y l (stateB u) -> vals l [p;x]=marksB u ->
  side_test (Some (y,[p;x]))=true -> other_primes u.
Proof.
  intros (H & k & r & M) Eq B. cbn [side_test] in B.
  repeat rewrite andb_true_iff in B. destruct B as [[A B] D].
  pose proof (divide_eq l _ _ A) as X1.
  pose proof (divide_eq l _ _ B) as H1.
  pose proof (divide_eq l _ _ D) as J1.
  rewrite offset_ok,(height M) in H1. rewrite offset_ok in X1.
  rewrite offset_ok,(tally M) in J1.
  unfold vals,marksB in Eq. cbn [map] in Eq. injection Eq as _ X.
  cbn [remH flag vec stateB] in H1,J1. rewrite X in X1.
  unfold other_primes,hinput,xinput,jinput.
  split;[exists (number l (quotient (offset x (-3)) sideMod));rewrite <-X1;ring|].
  split.
  - exists (number l (quotient (offset (regH y) 30) sideMod));rewrite <-H1;ring.
  - exists (number l (quotient (offset (indexJ y) (-(11+20*Qz))) sideMod));rewrite <-J1;ring.
Qed.
Theorem side_init a b k h t u : phase0 a b k h t u -> other_primes u.
Proof.
  intros [Init Prefix].
  destruct restart1RB as (d & Entry & _).
  destruct Entry as (x & m & f0 & hist & lev & r & i & j & c & g & v & z & Entry).
  cbv zeta in Entry.
  destruct Entry as (Dr & _ & _ & _ & _ & Safe & Vals & _ & _ & _ & _ & _ & _ & G & U & _ & _ & [D _] & _ & _ & _ & Hon & _ & _).
  destruct (initial_cut _ _ _ _ _ Init) as [s C0].
  pose proof Init as (_ & _ & _ & _ & HH & T & _).
  destruct (cut_inj _ _ _ _ _ _ _ _ _ _ HH T G U (same_cut _ _ _ _ _ _ _ _ _ _ _ _ C0 D))
    as [E1 [E2 [E3 [E4 E5]]]]. subst i j c g v.
  destruct (profile_ok _ launch_ok) as (y & p & q & F & Tests).
  pose proof side_launch as Test. rewrite F in Test.
  unfold launch in F. rewrite Dr in F.
  destruct (drive_scalar altMach honest sound_alt _ _ _ _ _ _ _ Hon Safe F)
    as (l & w & Y & _ & Run).
  rewrite Vals in Run.
  destruct (runPlans_det _ _ _ _ _ Run _ _ Prefix) as [V S].
  rewrite S in Y. exact (side_read _ _ _ _ _ Y V Test).
Qed.
