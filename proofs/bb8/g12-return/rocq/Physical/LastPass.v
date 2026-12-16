(* maxilism | CC BY 4.0 *)
(** Execute the fixed exit plan from any ready boundary in the exit class. *)
From Physical Require Export Lead.
Set Default Goal Selector "!".
Open Scope nat_scope.
Definition final_test := match dispatch true with
 | Some (y,[_;b;_])=>negb (tailZ y) && lpos (size y) (regH y) && lpos (size y) b
 | _=>false end.
Theorem final_ok : final_test=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque exitPlans dispatch drive prefixPlans ordinaryPlans.
Theorem last_pass u : ready u -> fits true u ->
  exists A b c h t, 0<b /\ 0<h /\ pB u+20<=A /\
    runPlans exitPlans (marksB u) (stateB u) (markers A b c) (State h false t).
Proof.
  intros R F. pose proof (encode _ _ R F) as E.
  pose proof final_ok as X. unfold final_test in X.
  destruct (dispatch true) as [[y ns]|] eqn:D;[|discriminate].
  destruct ns as [|a [|b [|c [|d n]]]];[discriminate X|discriminate X|discriminate X| |discriminate X].
  repeat rewrite andb_true_iff in X. destruct X as [[Y J] B].
  destruct (chart_run _ _ _ _ E D) as (l & [h z v] & H & S & Run).
  destruct (honest_info _ _ _ H) as [Sp [L U]].
  pose proof (lpos_ok _ _ J _ Sp L) as P. rewrite U in P.
  pose proof (lpos_ok _ _ B _ Sp L) as Q.
  destruct H as (hist & k & r & M).
  rewrite (flag_ok M) in Y. cbn [flag] in Y. destruct z;[discriminate|].
  cbn [remH] in P.
  pose proof (leading_exit _ _ _ Run) as A.
  unfold vals in Run,A,S. cbn [map bump leading hd] in Run,A.
  destruct (safe_uncons _ _ S) as [_ T]. destruct (safe_uncons _ _ T) as [_ W].
  destruct (safe_uncons _ _ W) as [C _].
  exists (Z.to_nat (number l a + extra u)),(Z.to_nat (number l b)),(Z.to_nat (number l c)),h,v.
  split;[lia|]. split;[lia|]. split;[lia|]. unfold markers.
  rewrite !Z2Nat.id by lia. exact Run.
Qed.
Theorem exit_from_chart u : ready u -> fits true u -> exit_step u.
Proof.
  intros R F. destruct (last_pass u R F) as (A & b & c & h & t & B & G & P & T).
  exists A,b,c,h,t. split;[exact B|]. split;[exact G|]. split;[lia|exact T].
Qed.
