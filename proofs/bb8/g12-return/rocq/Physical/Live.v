(* maxilism | CC BY 4.0 *)
(** Reachability of a boundary and the final pass to Z. *)
From Physical Require Export Recoding.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans dispatch.

Definition live u := exists n,
  valid (vB u) /\ c0 -[parse table1RB]->> n /
    normalized (DD (pl blank (view phaseWord (marksB u))) (hB u) false (vB u)).
Lemma advance_live u w : live u -> passB u w -> live w.
Proof.
  intros (n & V & S) P.
  set (base:=DD (pl blank (view phaseWord (marksB u))) (hB u) false (vB u)).
  assert (L:there base u) by (split;[exact V|constructor]).
  destruct (play1RB base _ _ _ ordinary_word _ _ _ _ P L) as [T R].
  destruct (normalize1RB _ _ R) as [m H].
  exists (n+m). split;[exact T|exact (multistep_trans _ _ _ _ _ _ S H)].
Qed.
Theorem finish_live u : live u -> ready u -> fits true u ->
  exists T S, run_Z table1RB T S /\ 3*(pB u+20)<=S<T.
Proof.
  intros (n & V & Start) R F.
  destruct (last_pass _ R F) as (a & b & c & h & t & B & G & P & Run).
  set (base:=DD (pl blank (view phaseWord (marksB u))) (hB u) false (vB u)).
  assert (L:there base u) by (split;[exact V|constructor]).
  destruct (play1RB base _ _ _ exit_word _ _ _ _ Run L) as [Z0 Path].
  unfold markers in Path. rewrite last_view,!Nat2Z.id in Path.
  destruct (normalize1RB _ _ Path) as [m H].
  destruct (terminal1RB_bounds (n+m) (pB u+49) a b c h t B G Z0 ltac:(lia)
    (multistep_trans _ _ _ _ _ _ Start H)) as [End [Bounds _]].
  eexists; eexists. split;[exact End|]. lia.
Qed.
