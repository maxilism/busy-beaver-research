(* maxilism | CC BY 4.0 *)
(** Exact scalar interfaces: no freedom in the quotient, marker
    updates, scripts, or either side of the first ordinary return. *)
From Physical Require Export FromOne.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans.

Lemma follows_det p r s : follows p r s -> forall t, follows p r t -> s=t.
Proof.
  intros F. induction F as [r|i p a b c S T I];intros t L;inversion L as [|? ? ? y ? U W];subst.
  - reflexivity.
  - assert (B:b=y) by (destruct S;inversion U;subst;reflexivity).
    subst y. exact (I _ W).
Qed.
Lemma times_det p q r s : times (follows p) q r s -> forall t, times (follows p) q r t -> s=t.
Proof.
  intros F. induction F as [r|i a b c S T I];intros t L;inversion L as [|? ? y ? U W];subst.
  - reflexivity.
  - pose proof (follows_det _ _ _ S _ U) as B. subst y. exact (I _ W).
Qed.
Lemma adjusted_det q ds m n : adjusted q ds m n -> forall z, adjusted q ds m z -> n=z.
Proof.
  intro H. induction H; intros z K; inversion K; subst; [reflexivity|].
  f_equal. apply IHadjusted. assumption.
Qed.
Lemma aligned_det g m n : aligned g m n -> forall z, aligned g m z -> n=z.
Proof.
  intro H. induction H; intros z K; inversion K; subst; [reflexivity| | |].
  - apply IHaligned. assumption.
  - f_equal. apply IHaligned. assumption.
  - f_equal. apply IHaligned. assumption.
Qed.
Lemma scalar_det a m r n s z t : scalar a m r n s -> scalar a m r z t -> n=z /\ s=t.
Proof.
  intros [_ [_ H]] [_ [_ J]]. destruct (recur a) as [d|].
  - destruct H as (q & b & [D C] & S & _ & F & G).
    destruct J as (j & u & [_ U] & T & _ & L & K).
    rewrite C in U. injection U as Eq. assert (q=j) by nia. subst j.
    pose proof (adjusted_det _ _ _ _ S _ T) as E. subst u.
    exact (conj (aligned_det _ _ _ G _ K) (times_det _ _ _ _ F _ L)).
  - destruct H as [F G], J as [L K].
    exact (conj (aligned_det _ _ _ G _ K) (follows_det _ _ _ F _ L)).
Qed.
Theorem runPlans_det ps m r n s : runPlans ps m r n s ->
  forall z t, runPlans ps m r z t -> n=z /\ s=t.
Proof.
  intro P0. induction P0 as [m r|a ps m r b u n s D R I];intros z t T;
    inversion T as [|? ? ? ? c v ? ? H J];subst.
  - split;reflexivity.
  - destruct (scalar_det _ _ _ _ _ _ _ D H) as [A B]. subst c v. exact (I _ _ J).
Qed.
Theorem facts_unique a b k h t m r n s i j l g u y p z q :
  start_facts a b k h t m r n s -> start_facts i j l g u y p z q ->
  a=i /\ b=j /\ k=l /\ h=g /\ t=u /\ m=y /\ r=p /\ n=z /\ s=q.
Proof.
  intros ([A _] & B & C & _) ([D _] & E & F & _).
  destruct (runPlans_det _ _ _ _ _ A _ _ D) as [X Y].
  unfold markers in X. injection X as I J K. injection Y as H G.
  apply Nat2Z.inj in I,J,K. subst i j l g u.
  destruct (runPlans_det _ _ _ _ _ B _ _ E) as [L M]. subst y p.
  destruct (runPlans_det _ _ _ _ _ C _ _ F) as [N O]. subst z q. repeat split.
Qed.
