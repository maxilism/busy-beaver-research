(* maxilism | CC BY 4.0 *)
(** The leading marker survives both lists, with a plan-local drift bound. *)
From Physical Require Export Chart.
Set Default Goal Selector "!".
Open Scope Z_scope.
Definition leading (m:list Z) := hd 0 m.
Definition head_safe a :=
 match joins a with
 | shift _ :: _ =>
   match recur a with
   | Some d => match shifts d with u::_ => 0 <=? u | _=>false end
   | None=>true end
 | _=>false end.
Definition head_drift a := match joins a with shift v::_ => v | _=>0 end.
Definition drift ps := fold_right (fun a z => head_drift a+z) 0 ps.
Lemma align_front u g m n : aligned (shift u::g) m n -> leading n=leading m+u.
Proof. intro H. inversion H. reflexivity. Qed.
Lemma adjust_front q u g m n : adjusted q (u::g) m n -> 0<=u -> leading m<=leading n.
Proof.
  intros H U. inversion H;subst. unfold leading. cbn [hd]. nia.
Qed.
Lemma plan_front a m r n s : head_safe a=true -> scalar a m r n s ->
  leading m + head_drift a <= leading n.
Proof.
  unfold head_safe, scalar, head_drift. intros T (_ & _ & F).
  destruct (joins a) as [|[i|i|u] g];try discriminate.
  destruct (recur a) as [d|].
  - destruct F as (q & b & _ & A & _ & _ & G).
    destruct (shifts d) as [|w z];[discriminate|].
    rewrite (align_front _ _ _ _ G).
    apply Z.add_le_mono_r. exact (adjust_front _ _ _ _ _ A (proj1 (Z.leb_le _ _) T)).
  - rewrite (align_front _ _ _ _ (proj2 F)). lia.
Qed.
Lemma run_front ps m r n s : runPlans ps m r n s -> forallb head_safe ps=true ->
  leading m + drift ps <= leading n.
Proof.
  intro H. induction H as [|a ps m r b t n s A R I];intro B.
  - change (leading m+0<=leading m). lia.
  - apply andb_true_iff in B as [X Y]. specialize (I Y).
    pose proof (plan_front _ _ _ _ _ X A). change (leading m+(head_drift a+drift ps)<=leading n). lia.
Qed.
Lemma bound_lists :
  (forallb head_safe ordinaryPlans=true /\ drift ordinaryPlans=94) /\
  (forallb head_safe exitPlans=true /\ drift exitPlans=20).
Proof. vm_compute. repeat split;reflexivity. Qed.
Theorem leading_exit u n s : runPlans exitPlans (marksB u) (stateB u) n s ->
  Z.of_nat (pB u)+20<=leading n.
Proof.
  intro R. destruct bound_lists as [_ [A D]]. pose proof (run_front _ _ _ _ _ R A) as L.
  rewrite D in L. exact L.
Qed.
Theorem leading_ordinary u n s : runPlans ordinaryPlans (marksB u) (stateB u) n s ->
  Z.of_nat (pB u)+94<=leading n.
Proof.
  intro R. destruct bound_lists as [[A D] _]. pose proof (run_front _ _ _ _ _ R A) as L.
  rewrite D in L. exact L.
Qed.


(** A larger leading count has no influence on control flow, loop
    quotients, or the remaining markers. Check this on the actual lists. *)
Definition independent a := head_safe a &&
  match recur a with Some d=> negb (Nat.eqb (which d) 1) | None=>true end.
Definition bump k m := match m with []=>[] | x::t=>(x+k)::t end.
Lemma safe_bump k m : 0<=k -> safe m -> safe (bump k m).
Proof. intros B H. destruct H;cbn [bump];constructor;[lia|assumption]. Qed.
Lemma bumped_align k g u a b : aligned (shift u::g) a b ->
  aligned (shift u::g) (bump k a) (bump k b).
Proof. intro H. inversion H;subst. cbn [bump]. rewrite (Z.add_shuffle0 _ u k). constructor. assumption. Qed.
Lemma bumped_adjust k q g u a b : adjusted q (u::g) a b ->
  adjusted q (u::g) (bump k a) (bump k b).
Proof. intro H. inversion H;subst. cbn [bump]. rewrite (Z.add_shuffle0 _ (Z.of_nat q*u) k). constructor. assumption. Qed.
Lemma bumped_plan k a m r n s : 0<=k -> independent a=true -> scalar a m r n s ->
  scalar a (bump k m) r (bump k n) s.
Proof.
  unfold independent,head_safe,scalar.
  intros K I (M & N & F). split;[exact (safe_bump _ _ K M)|]. split;[exact (safe_bump _ _ K N)|].
  destruct (joins a) as [|[i|i|u] g];try discriminate.
  destruct (recur a) as [d|].
  - destruct F as (q & b & [S E] & A & B & T & G).
    destruct (shifts d) as [|w z];[discriminate|].
    exists q,(bump k b). split.
    + split;[exact S|]. destruct (which d) as [|[|i]];[exact E| |destruct m;exact E].
      rewrite andb_false_r in I. discriminate.
    + split;[apply bumped_adjust;assumption|]. split;[exact (safe_bump _ _ K B)|].
      split;[exact T|apply bumped_align;assumption].
  - split;[exact (proj1 F)|apply bumped_align;exact (proj2 F)].
Qed.
Lemma bumped_run ps m r n s k : runPlans ps m r n s -> 0<=k -> forallb independent ps=true ->
  runPlans ps (bump k m) r (bump k n) s.
Proof.
  intro R. induction R;intros K I;[constructor|].
  apply andb_true_iff in I as [A B]. econstructor;[eapply bumped_plan;eassumption|auto].
Qed.
Lemma all_independent : forallb independent ordinaryPlans=true /\ forallb independent exitPlans=true.
Proof. vm_compute. split;reflexivity. Qed.
Definition extra u := Z.of_nat (pB u) - 100.
Lemma chart_run b u y n : codedB b u -> dispatch b=Some (y,n) ->
  exists l s, honest y l s /\ safe (vals l n) /\
    runPlans (if b then exitPlans else ordinaryPlans) (marksB u) (stateB u) (bump (extra u) (vals l n)) s.
Proof.
  intros (P & l & H & M & _) D.
  assert (Y:safe (vals l (marksChart b))) by (rewrite M;unfold shortB;repeat constructor;lia).
  destruct (drive_scalar altMach honest sound_alt _ _ _ _ _ _ _ H Y D)
    as (z & s & T & S & R).
  exists z,s. split;[exact T|]. split;[exact S|]. rewrite M in R.
  replace (marksB u) with (bump (extra u) (shortB u)).
  - apply bumped_run;[exact R|unfold extra;lia|]. destruct b;apply all_independent.
  - unfold marksB,shortB,bump,extra. f_equal;lia.
Qed.
