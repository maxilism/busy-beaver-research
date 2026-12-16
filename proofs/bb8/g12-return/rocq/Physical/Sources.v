(* maxilism | CC BY 4.0 *)
(** Semantic contract for the tracking engine. The base is the suffix of
    the valuation list that was present before this segment began. *)
From Physical Require Export Rows Depth.
From Branch Require Import Pulses Bound.
From Residue Require Import Digits.
Set Default Goal Selector "!".
Open Scope nat_scope.
Definition source1RB floor bound j v :=
  4<=j /\ floor<=j /\ ginput v /\ margin bound<=hd 4 v.
Definition tag1RB floor bound z :=
  exists j v, source1RB floor bound j v /\ raw1RB z=Digits.raw j v.
Definition stamp1RB floor bound j d a :=
  exists v, source1RB floor bound j v /\ Bound.raw j v=a+2*j+d.
Definition twins1RB floor bound j m v :=
  stamp1RB floor bound j 6 (hd 0 v) /\ stamp1RB floor bound m 4 (second v).
Definition pair1RB b := twins1RB (levB b) 0 (levB b) (levB b) (vB b).
Definition front1RB floor bound y l r :=
  exists k, number l (high y)=Z.of_nat k /\ floor<=k /\
    match peeks y with
    | startup => True
    | single => stamp1RB floor bound k 4 (hd 0 (vec r))
    | twin t => exists j, number l t=Z.of_nat j /\ twins1RB floor bound j k (vec r)
    end.
Definition tracked1RB floor bound base y l r :=
  honest y l r /\
  (exists xs, l=xs++base /\ Forall (tag1RB floor bound) xs) /\
  front1RB floor bound y l r /\
  (exists H k s, models y l (remH r) (flag r) (vec r) H k s /\ bound<=s).
Definition run1RB floor bound base ps x m output :=
  forall y n l r, output=Some (y,n) -> tracked1RB floor bound base x l r ->
    safe (vals l m) -> exists t s, tracked1RB floor bound base y t s /\
    safe (vals t n) /\ runPlans ps (vals l m) r (vals t n) s.
