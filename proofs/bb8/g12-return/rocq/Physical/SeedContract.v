(* maxilism | CC BY 4.0 *)
(** The cut is immediately after the two resets at command offsets 84
    and 88 of plan 141 (all offsets here are zero-based). *)
From Physical Require Export SeedScan SeedCheck Sources.
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
From Residue Require Import Digits.
Set Default Goal Selector "!".
Open Scope nat_scope.

Definition seed_origin a b k h t H d v :=
  exists m s g c w J e,
    runPlans seed_early (markers a b k) (State (h-2) true t) m s /\
    follows seed_pre s (State g true (c::w)) /\
    H=length w /\ v=seedF H g w /\ frame J H d e 3 v /\
    K H v<=top H (d+2).
Definition seed_prefix a b k h t m r :=
  exists s, runPlans seed_early (markers a b k) (State (h-2) true t) m s /\
    follows (seed_pre++double_reset) s r.
Definition seed_segment a b k h t H d x v y n l r :=
  4<=H /\ ginput v /\ margin d<=hd 4 v /\ chain 37 x /\ x<=4*(2*H+6) /\
  seed_origin a b k h t H d v /\ K H v<=top H (d+2) /\
  seed_at=Some (y,n) /\ tracked1RB H (d+2) l y l r /\
  safe (vals l n) /\ seed_prefix a b k h t (vals l n) r /\
  raw1RB (hd 0%Z l)=Digits.raw H v /\ number l (seed_power y)=Digits.raw H v /\
  number l (high y)=Z.of_nat H /\ length l=75.
Definition seed_launch H v u :=
  exists y p x l t z,
    launch=Some (y,[p;x]) /\ output1RB y x (l++t::z) u /\
    length l=39 /\ raw1RB t=Digits.raw H v.
Lemma seed_deeper H d v j w : 4<=H -> ginput v -> K H v<=top H (d+2) ->
  source1RB (S H) (d+2) j w -> K H v+180<=K j w.
Proof.
  intros J V T (A & L & W & M).
  pose proof (age_gap H (d+2) (K H v) j (d+2) w J T L (Nat.le_refl _) W M).
  pose proof (gap_large (K H v)). pose proof (K_level H v J V). lia.
Qed.
