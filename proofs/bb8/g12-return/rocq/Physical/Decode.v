(* maxilism | CC BY 4.0 *)
(** Injectivity of the G12 cut on admissible counters. This matters because
    the public entry quantifies over *all* witnesses, while the complete
    scalar history is obtained from one particular run of the driver. *)
From Physical Require Export Ledger.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table.

Lemma pr_cancel w l r : pr w l = pr w r -> l=r.
Proof.
  induction w as [|b t I]; [auto|]. cbn [pr]. intro H. injection H. apply I.
Qed.
Lemma xr_delim n m l r :
  pr (xr n) (S0 >> l)=pr (xr m) (S0 >> r) -> n=m /\ l=r.
Proof.
  revert m. induction n as [|n I]; intros [|m] H.
  - injection H as H. auto.
  - discriminate.
  - discriminate.
  - change (pr X (pr (xr n) (S0 >> l))=pr X (pr (xr m) (S0 >> r))) in H.
    apply pr_cancel in H. destruct (I _ H). split;congruence.
Qed.
Lemma xr_start a w : 2<=a -> exists l, pr (xr (a-1)) w=S1 >> l.
Proof. destruct a as [|[|a]];[lia|lia|]. eexists;reflexivity. Qed.
Lemma bp_delim n m l r :
  pr (rep (midBits BP) n) (S1 >> l)=pr (rep (midBits BP) m) (S1 >> r) -> n=m /\ l=r.
Proof.
  revert m. induction n as [|n I]; intros [|m] H.
  - injection H as H. auto.
  - discriminate.
  - discriminate.
  - change (pr (midBits BP) (pr (rep (midBits BP) n) (S1 >> l))=
            pr (midBits BP) (pr (rep (midBits BP) m) (S1 >> r))) in H.
    apply pr_cancel in H. destruct (I _ H). split;congruence.
Qed.
Lemma v_delim n m l r :
  pr (xr n) (pr Vb l)=pr (xr m) (pr Vb r) -> n=m /\ l=r.
Proof.
  intro H. destruct (xr_delim n m (pr (tl Vb) l) (pr (tl Vb) r) H) as [E D].
  split; [exact E|apply pr_cancel in D; exact D].
Qed.
Lemma z_delim n m l r : 0<n -> 0<m ->
  pr (zImage n) l=pr (zImage m) r -> n=m /\ l=r.
Proof.
  intros N M H. unfold zImage in H. rewrite !pr_cat in H.
  destruct (xr_delim (n-1) (m-1) (pr (tl (midBits BP)) l) (pr (tl (midBits BP)) r) H)
    as [E D]. split; [lia|apply pr_cancel in D; exact D].
Qed.
Lemma end_mismatch n m l : pr (xr n) (pr Jb blank) <> pr (xr m) (pr Vb l).
Proof.
  intro H. destruct (xr_delim n m (pr (tl Jb) blank) (pr (tl Vb) l) H) as [_ D].
  change (S1 >> blank = S1 >> S1 >> pr (tl (tl (tl Vb))) l) in D.
  injection D as D. rewrite <-blank0 in D. discriminate.
Qed.
Lemma swept_inj t u : Forall (good 2) t -> Forall (good 2) u -> t<>[] -> u<>[] ->
   pr (swept false t) (pr Jb blank)=pr (swept false u) (pr Jb blank) -> t=u.
Proof.
  intros H. revert u. induction H as [|a t A T I];intros u U N M E;[contradiction|].
  destruct u as [|b u];[contradiction|]. inversion U as [|? ? B V];subst.
  destruct A as [_ A], B as [_ B]. destruct t as [|x t],u as [|y u].
  - change (pr (xr (a-1)) (pr Jb blank)=pr (xr (b-1)) (pr Jb blank)) in E.
    destruct (xr_delim (a-1) (b-1) (pr (tl Jb) blank) (pr (tl Jb) blank) E).
    replace b with a by lia. reflexivity.
  - rewrite (swept_cons false b) in E by discriminate. rewrite !pr_cat in E.
    exfalso. exact (end_mismatch (a-1) (b-1) _ E).
  - rewrite (swept_cons false a) in E by discriminate. rewrite !pr_cat in E.
    exfalso. exact (end_mismatch (b-1) (a-1) _ (eq_sym E)).
  - rewrite (swept_cons false a),(swept_cons false b) in E by discriminate. rewrite !pr_cat in E.
    destruct (v_delim _ _ _ _ E) as [F G]. f_equal; [lia|].
    exact (I _ V ltac:(discriminate) ltac:(discriminate) G).
Qed.
Lemma d_inj h t g u : good 2 h -> valid t -> good 2 g -> valid u ->
  pr (dImage h t) (pr Jb blank) = pr (dImage g u) (pr Jb blank) -> h=g /\ t=u.
Proof.
  intros [_ H] T [_ G] U E. unfold dImage in E. rewrite !pr_cat in E.
  destruct (v_delim _ _ _ _ E) as [A B]. split;[lia|].
  destruct (valid_ready false _ T) as [X N],(valid_ready false _ U) as [Y M].
  exact (swept_inj _ _ X Y ltac:(intro D;discriminate (N D)) ltac:(intro D;discriminate (M D)) B).
Qed.
Lemma bp_d_inj k h t j g u : good 2 h -> good 2 g ->
  pr (rep (midBits BP) k) (pr (dImage h t) (pr Jb blank)) =
  pr (rep (midBits BP) j) (pr (dImage g u) (pr Jb blank)) ->
  k=j /\ pr (dImage h t) (pr Jb blank)=pr (dImage g u) (pr Jb blank).
Proof.
  intros [_ H] [_ G]. unfold dImage. rewrite !pr_cat.
  destruct (xr_start h (pr Vb (pr (swept false t) (pr Jb blank))) H) as [l L].
  destruct (xr_start g (pr Vb (pr (swept false u) (pr Jb blank))) G) as [r R].
  rewrite L,R. intro E. destruct (bp_delim _ _ _ _ E). split; congruence.
Qed.
Theorem cut_inj a b k h t x y j g u :
  good 2 h -> valid t -> good 2 g -> valid u ->
  cutConfig (2*a+1) (2*b+1) k h t = cutConfig (2*x+1) (2*y+1) j g u ->
  a=x /\ b=y /\ k=j /\ h=g /\ t=u.
Proof.
  intros H T G U E. pose proof (f_equal (fun c:config => fst (fst (snd c))) E) as D. cbn [cutConfig fst snd] in D.
  unfold finalRight,fullImage in D. rewrite !pr_cat in D. apply pr_cancel in D.
  destruct (z_delim (2*a+1) (2*x+1) _ _ ltac:(lia) ltac:(lia) D) as [X F].
  destruct (z_delim (2*b+1) (2*y+1) _ _ ltac:(lia) ltac:(lia) F) as [Y K].
  destruct (bp_d_inj _ _ _ _ _ _ H G K) as [J L].
  split; [lia|]. split; [lia|]. split; [exact J|]. exact (d_inj _ _ _ _ H T G U L).
Qed.
