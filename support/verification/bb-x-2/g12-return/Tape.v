(* maxilism | CC BY 4.0 *)
(** At the G12 cut keep precisely the same symbolic markers, values and
    driver history, and take the recorded 1RB turn. No assumptions on
    the subsequent route. *)
From Coq Require Import String Ascii.
From G12 Require Export StartData.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table.
Definition table1RB :=
  "1RB1RG_1RC0LB_1LD1LB_1RE0LC_1RB0RF_0RG1RH_1RA1RF_1RE1RZ"%string.
Definition m1RB := prefix "10110101010101010".
Definition word1RB :=
  literals m1RB ++ [mark XX 0] ++ literals P ++ [mark XX 1] ++
  literals P ++ [mark XZ 2].
Lemma match1RB : Perm (family S1 R B) (parse table1RB) (fun q => q).
Proof.
  split.
  - intros [] [] H;try discriminate;reflexivity.
  - intros [] [] x y z H;exact H.
Qed.

(** The new entry at E on zero takes sixteen steps to the common sweep. *)
Lemma branch_sweep u v k h t :
  Nat.odd u=true -> Nat.odd v=true -> good 2 h -> valid t ->
  cutConfig u v k h t -[family S1 R B]->> (16+sweep_time u v k h t) /
    returnDD m1RB u v k h t.
Proof.
  intros U V H T.
  assert (W0:walkW (family S1 R B) 16 startW = Some (endW m1RB)).
  { vm_compute. reflexivity. }
  eapply multistep_trans.
  2: { apply transfer;[apply family_extends|].
       apply normalize_segment,counted_sweep;assumption. }
  unfold cutConfig,finalRight. rewrite !pr_cat,(pr_list _ haltR),!pl_list.
  exact (walkW_ok _ _ _ _ _ W0).
Qed.

Definition entry1RB (d:config) : Prop :=
  exists (x:table) (m:list lin) (l:list Z) (hist:history) (level budget0:nat)
         (a b k h:nat) (t:list nat) (n:nat),
    let u := 2*a+1 in let v := 2*b+1 in
    let N := preScore 13 u v k h t in
    drive machine plans start_table [] = Some (x,m) /\
    profile x m=observed /\ length m=3 /\ spaced l /\ length l=size x /\
    safe (vals l m) /\ vals l m=[Z.of_nat a;Z.of_nat b;Z.of_nat k] /\
    running final_word (vals l m) (State h false t) /\
    models x l h false t hist level budget0 /\ honest x l (State h false t) /\
    20<=a /\ 31<=b /\ 21<=k /\ good 2 h /\ valid t /\
    target 29 < vlevel false t /\ 64*target 30+64 <= hd 0 t /\
    at_cut n (cutConfig u v k h t) /\ original_clock n N /\ ones (cutConfig u v k h t) N /\
    models (restart_table x) l (h-2) true t hist level budget0 /\
    honest (restart_table x) l (State (h-2) true t) /\
    view word1RB (vals l m) = m1RB ++ middle u v k /\
    d=normalized (DD (pl blank (view word1RB (vals l m))) (h-2) true t).

Theorem restart1RB : exists d, entry1RB d /\
  exists n, c0 -[parse table1RB]->> n / d.
Proof.
  destruct start_data0LC as [x [m [l [hist [level [budget0 [a [b [k [h [t [n D0]]]]]]]]]]]].
  cbv zeta in D0. repeat match goal with T:_ /\ _ |- _ => destruct T end.
  assert (Vals: vals l m=[Z.of_nat a; Z.of_nat b; Z.of_nat k]) by assumption.
  assert (View:view word1RB (vals l m) = m1RB ++ middle (2*a+1) (2*b+1) k).
  { rewrite Vals. unfold view,word1RB,literals.
    rewrite !w_render_cat,!w_render_literal,!render_marker,!twice_X.
    cbn [nth]. rewrite !Nat2Z.id. unfold middle. rewrite !w_rep_add.
    repeat rewrite <-app_assoc. reflexivity. }
  assert (OU:Nat.odd (2*a+1)=true) by (apply Nat.odd_spec;exists a;lia).
  assert (OV:Nat.odd (2*b+1)=true) by (apply Nat.odd_spec;exists b;lia).
  assert (First:at_cut n (cutConfig (2*a+1) (2*b+1) k h t)) by assumption.
  assert (HT:good 2 h) by assumption.
  assert (VT:valid t) by assumption.
  pose proof (branch_sweep _ _ k _ _ OU OV HT VT) as Tail.
  pose proof (proj1 (proj2 First _ (family_extends S1 R B))) as Pre.
  pose proof (multistep_trans _ _ _ _ _ _ Pre Tail) as Full.
  exists (normalized (DD (pl blank (view word1RB (vals l m))) (h-2) true t)).
  split.
  - exists x,m,l,hist,level,budget0. exists a,b,k,h,t,n. cbv zeta.
    do 23 (split;[assumption|]). reflexivity.
  - exists (n+(16+sweep_time (2*a+1) (2*b+1) k h t)).
    rewrite View. exact (perm_multistep _ _ _ match1RB _ A tape0 _ _ Full).
Qed.

(** A return sweep in state B preserves the number of ones on each of these words. *)
Definition preserved (a:bits) :=
  exists b, bitScore b=bitScore a /\ forall l r,
    pl l a <{{B}} r -[gm]->> (length a) / l <{{B}} pr b r.
Lemma preserved_cat : forall a b,
   preserved a -> preserved b -> preserved (a++b).
Proof.
  intros a b [x [U V]] [y [J K]]. exists (x++y).
  split;[rewrite !bitScore_cat,U,J;reflexivity|].
  intros l r. rewrite pl_cat,pr_cat,length_app,Nat.add_comm.
  eapply multistep_trans;[apply K|apply V].
Qed.
Lemma preserved_nil : preserved [].
Proof. exists ([]:bits). split;[reflexivity|intros;constructor]. Qed.
Lemma preserved_rep : forall a, preserved a -> forall k, preserved (rep a k).
Proof.
  intros a H k. induction k;[exact preserved_nil|apply preserved_cat;assumption].
Qed.
Lemma preserved_X : preserved X.
Proof. exists X. split;[reflexivity|intros l r;literal_steps]. Qed.
Lemma preserved_XW : preserved (X++W).
Proof. exists Vb. split;[reflexivity|intros l r;literal_steps]. Qed.
Lemma preserved_P : preserved P.
Proof. exists (midBits BP). split;[reflexivity|intros l r;literal_steps]. Qed.
Lemma preserved_block : forall a, 0<a -> preserved (xr a ++ W).
Proof.
  intros [|a] H;[lia|]. rewrite rep_last,<-app_assoc.
  apply preserved_cat;[apply preserved_rep,preserved_X|exact preserved_XW].
Qed.
Lemma preserved_z : forall a, 0<a -> preserved (xr a ++ Zb).
Proof.
  intros [|a] H;[lia|]. rewrite rep_last,<-app_assoc.
  apply preserved_cat;[apply preserved_rep,preserved_X|exact preserved_P].
Qed.
Lemma len_rep : forall a k, length (rep a k)=k*length a.
Proof.
  intros a k. induction k as [|k I];[reflexivity|].
  cbn [rep]. rewrite length_app,I. reflexivity.
Qed.
Lemma bounce3 : forall l, l {{F}}> blank -[gm]->> 3 / l <{{B}} pr Jb blank.
Proof. intros. literal_steps. Qed.

(** Exact time and population from the final DD of the 1RB branch.
    The route to that DD remains an input. *)
Definition keep1RB (a:nat) := rep P a ++ [true].
Definition trigger1RB := binary "011101".
Definition right1RB (b c:nat) := xr (2*b) ++ Zb ++ xr 6 ++ rep P c.
Definition exit1RB a b c :=
  rep P a ++ X ++ binary "11101" ++ xr (2*b) ++ Zb ++ xr 6 ++ rep P c.
Definition coast1RB b c h t := right1RB b c ++ dword h false t.
Definition cut1RB a v :=
  normalized (pl blank (keep1RB a ++ trigger1RB) <{{B}} pr v (pr Jb blank)).
Definition tape1RB a v :=
  (pr (binary "11011" ++ v ++ Jb) blank,S0,pl blank (keep1RB a)).

Lemma last5 : forall a v,
    Nat.iter 5 (tick table1RB) (active (cut1RB a v))=Some (None,tape1RB a v).
Proof.
  intros a v. unfold cut1RB,tape1RB. rewrite pl_cat,!pr_cat. reflexivity.
Qed.
Lemma terminal_population : forall a v,
    ones (A,tape1RB a v) (bitScore v + 3*a + 6).
Proof.
  intros a v.
  pose proof (normalize_ones _ _
    (score_pl_pr A (keep1RB a) (binary "11011"++v++Jb))) as U.
  assert (K:bitScore (keep1RB a)=3*a+1).
  { unfold keep1RB. rewrite bitScore_cat,bitScore_rep.
    change (bitScore P) with 3. change (bitScore [true]) with 1. lia. }
  rewrite K,!bitScore_cat in U. change (bitScore (binary "11011")) with 4 in U.
  change (bitScore Jb) with 1 in U.
  replace (bitScore v + 3*a + 6) with (3*a+1+(4+(bitScore v+1))) by lia.
  exact (ones_state E A _ _ U).
Qed.

Lemma keep_body1RB : forall t, Forall (good 2) t -> preserved (body false t).
Proof.
  intros t T. induction T as [|a v [H J] V I].
  - exact preserved_nil.
  - cbn [body]. destruct (endV false v).
    + apply preserved_rep,preserved_X.
    + rewrite app_assoc. apply preserved_cat;[apply preserved_block;lia|exact I].
Qed.
Lemma keep_coast1RB : forall b c h t, 0<b -> 0<h -> valid t ->
    preserved (coast1RB b c h t).
Proof.
  intros b c h t B0 H T. unfold coast1RB,right1RB,dword.
  apply preserved_cat.
  - rewrite app_assoc. apply preserved_cat;[apply preserved_z;lia|].
    apply preserved_cat;apply preserved_rep;[apply preserved_X|apply preserved_P].
  - rewrite app_assoc. apply preserved_cat;[apply preserved_block;lia|].
    apply keep_body1RB,(valid_ready false _ T).
Qed.

Lemma body1RB : forall t, Forall (good 2) t -> t<>[] ->
    length (body false t) + 8 = 2*counterSum t + 6*length t /\
    bitScore (body false t) + 5 = counterSum t + 4*length t.
Proof.
  intros t T. induction T as [|a v [H J] V I];intros N;[contradiction|].
  destruct v as [|y w].
  - change (length (xr (a-1)) + 8 = 2*(a+0) + 6*1 /\
      bitScore (xr (a-1)) + 5 = a+0 + 4*1).
    rewrite len_rep,bitScore_rep.
    change (length X) with 2. change (bitScore X) with 1. split;lia.
  - specialize (I ltac:(discriminate)). destruct I as [I K].
    rewrite body_cons by discriminate. rewrite !length_app,!bitScore_cat,len_rep,bitScore_rep.
    change (length X) with 2. change (length W) with 6.
    change (bitScore X) with 1. change (bitScore W) with 4.
    unfold counterSum in *. cbn [length fold_right] in *. split;lia.
Qed.
Lemma coast1RB_counts : forall b c h t, valid t ->
    length (coast1RB b c h t) =
         2*(h+counterSum t)+6*length t+4*b+5*c+13 /\
    bitScore (coast1RB b c h t) =
         h+counterSum t+4*length t+2*b+3*c+7.
Proof.
  intros b c h t T.
  destruct (body1RB t (proj1 (valid_ready false _ T))
    ltac:(destruct t;[contradiction|discriminate])) as [I K].
  unfold coast1RB,right1RB,dword.
  rewrite !length_app,!bitScore_cat,!len_rep,!bitScore_rep.
  change (length X) with 2. change (length W) with 6.
  change (length P) with 5. change (length Zb) with 3.
  change (bitScore X) with 1. change (bitScore W) with 4.
  change (bitScore P) with 3. change (bitScore Zb) with 2.
  split;lia.
Qed.

Definition clock1RB b c h t := 2*(h+counterSum t)+6*length t+4*b+5*c+21.
Definition score1RB a b c h t := h+counterSum t+4*length t+3*a+2*b+3*c+13.
Theorem terminal1RB : forall n a b c h t,
    0<b -> 0<h -> valid t ->
    c0 -[parse table1RB]->> n /
        normalized (DD (pl blank (exit1RB a b c)) h false t) ->
    run_Z table1RB (n+clock1RB b c h t) (score1RB a b c h t) /\
    h < score1RB a b c h t.
Proof.
  intros n a b c h t B0 H T R0.
  destruct (keep_coast1RB b c h t B0 H T) as [v [Pop Path]].
  destruct (coast1RB_counts b c h t T) as [L0 C0].
  assert (Work : normalized (DD (pl blank (exit1RB a b c)) h false t)
      -[parse table1RB]->> (3+length (coast1RB b c h t)) / cut1RB a v).
  { apply transfer;[intros [] [] x y z K;try discriminate;exact K|].
    apply normalize_segment. unfold DD.
    assert (E0 : exit1RB a b c = (keep1RB a ++ trigger1RB) ++ right1RB b c).
    { unfold exit1RB,keep1RB,right1RB. rewrite <- !app_assoc. reflexivity. }
    rewrite E0,pl_cat,<-pl_cat. eapply multistep_trans;[apply bounce3|apply Path]. }
  pose proof (multistep_trans _ _ _ _ _ _ R0 Work) as End.
  split;[|unfold score1RB;lia].
  exists (tape1RB a v). split.
  - replace (n+clock1RB b c h t) with
      (5+(n+(3+length (coast1RB b c h t)))) by (unfold clock1RB;lia).
    rewrite Nat.iter_add,(steps_tick _ _ _ _ End). apply last5.
  - replace (score1RB a b c h t) with
      (bitScore v+3*a+6) by (unfold score1RB;lia).
    apply terminal_population.
Qed.

(** The common entrance and final marker counts are connected separately
    by the finite action proof, which permits at most 29 losses. *)
Theorem terminal1RB_bounds : forall n p a b c h t,
    0<b -> 0<h -> valid t -> p-29<=a ->
    c0 -[parse table1RB]->> n /
        normalized (DD (pl blank (exit1RB a b c)) h false t) ->
    run_Z table1RB (n+clock1RB b c h t) (score1RB a b c h t) /\
    3*(p-29)<=score1RB a b c h t<n+clock1RB b c h t /\
    (forall m count, run_Z table1RB m count ->
       m=n+clock1RB b c h t /\ count=score1RB a b c h t).
Proof.
  intros n p a b c h t B0 H V L R0.
  pose proof (proj1 (terminal1RB n a b c h t B0 H V R0)) as Z0.
  split;[exact Z0|]. split.
  - assert (Empty:ones c0 0).
    { exists A,([]:list Sym),([]:list Sym),S0. split;reflexivity. }
    unfold DD in R0. rewrite <-pl_cat in R0.
    destruct (steps_ones _ _ _ _ _ R0 Empty) as [M [Pop N]].
    pose proof (normalize_ones _ _
      (score_pl_pr F (exit1RB a b c ++ dword h false t) [])) as S.
    pose proof (ones_unique _ _ _ Pop S) as Eq.
    unfold exit1RB in Eq. rewrite !bitScore_cat,bitScore_rep in Eq.
    change (bitScore P) with 3 in Eq.
    unfold score1RB,clock1RB. lia.
  - intros m count T. exact (run_Z_unique _ _ _ _ _ T Z0).
Qed.

Print Assumptions restart1RB.
Print Assumptions terminal1RB_bounds.
