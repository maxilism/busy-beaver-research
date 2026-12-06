(** * Blank-tape run of the ten-state parity machine

    [tm] starts in A on a two-way blank tape. BusyCoq stops before J0, so
    the conventional 1RZ write adds one to the count in [ten_parity_fgh_lower].
    [Comparison.v] compares this count with the upstream bound for n1.

    The same proof tracks [tm_plus], which differs only at H0. It reaches
    the same halting configuration after strictly more steps. *)

From Coq Require Import Lia PeanoNat List.
Import ListNotations.
From BusyCoq Require Export Flip Individual.
Set Default Goal Selector "!".

(* ============================================================================ *)
(* 1. 10-state, 2-symbol BusyCoq instantiation (identical to BB102/Individual102) *)
(* ============================================================================ *)

Inductive state := A | B | C | D | E | F | G | H | I | J.
Inductive sym := S0 | S1.

Module BB102 <: Ctx.
  Definition Q := state.
  Definition Sym := sym.
  Definition q0 := A.
  Definition q1 := B.
  Definition s0 := S0.
  Definition s1 := S1.

  Lemma q0_neq_q1 : q0 <> q1.
  Proof. discriminate. Qed.

  Lemma s0_neq_s1 : s0 <> s1.
  Proof. discriminate. Qed.

  Definition eqb_q (a b : Q) : {a = b} + {a <> b}.
  Proof. decide equality. Defined.

  Definition eqb_sym (a b : Sym) : {a = b} + {a <> b}.
  Proof. decide equality. Defined.

  Definition all_qs := [A; B; C; D; E; F; G; H; I; J].

  Lemma all_qs_spec : forall a, In a all_qs.
  Proof. destruct a; repeat ((left; reflexivity) || right). Qed.

  Definition all_syms := [S0; S1].

  Lemma all_syms_spec : forall a, In a all_syms.
  Proof. destruct a; repeat ((left; reflexivity) || right). Qed.
End BB102.

Module Individual102 := Individual BB102.
Export Individual102.

Declare Scope sym_scope.
Bind Scope sym_scope with Sym.
Delimit Scope sym_scope with sym.
Open Scope sym.

Notation "0" := S0 : sym_scope.
Notation "1" := S1 : sym_scope.

Notation "l '{{A}}>' r" := (l {{A}}> r) (at level 30).
Notation "l '{{B}}>' r" := (l {{B}}> r) (at level 30).
Notation "l '{{C}}>' r" := (l {{C}}> r) (at level 30).
Notation "l '{{D}}>' r" := (l {{D}}> r) (at level 30).
Notation "l '{{E}}>' r" := (l {{E}}> r) (at level 30).
Notation "l '{{F}}>' r" := (l {{F}}> r) (at level 30).
Notation "l '{{G}}>' r" := (l {{G}}> r) (at level 30).
Notation "l '{{H}}>' r" := (l {{H}}> r) (at level 30).
Notation "l '{{I}}>' r" := (l {{I}}> r) (at level 30).
Notation "l '{{J}}>' r" := (l {{J}}> r) (at level 30).

Notation "l '<{{A}}' r" := (l <{{A}} r) (at level 30).
Notation "l '<{{B}}' r" := (l <{{B}} r) (at level 30).
Notation "l '<{{C}}' r" := (l <{{C}} r) (at level 30).
Notation "l '<{{D}}' r" := (l <{{D}} r) (at level 30).
Notation "l '<{{E}}' r" := (l <{{E}} r) (at level 30).
Notation "l '<{{F}}' r" := (l <{{F}} r) (at level 30).
Notation "l '<{{G}}' r" := (l <{{G}} r) (at level 30).
Notation "l '<{{H}}' r" := (l <{{H}} r) (at level 30).
Notation "l '<{{I}}' r" := (l <{{I}} r) (at level 30).
Notation "l '<{{J}}' r" := (l <{{J}} r) (at level 30).

(* ============================================================================ *)
(* 2. Transition tables *)
(* ============================================================================ *)

(** Parity machine: 1RE1LG_0LB1LD_1LH1LA_0LB0LC_1RD1RF_0RE1RG_0RF1RE_1RG1LI_0LJ0LH_1RZ1LB *)
Definition tm : TM := fun '(q, s) =>
  match q, s with
  | A, 0 => Some (1, R, E)  | A, 1 => Some (1, L, G)
  | B, 0 => Some (0, L, B)  | B, 1 => Some (1, L, D)
  | C, 0 => Some (1, L, H)  | C, 1 => Some (1, L, A)
  | D, 0 => Some (0, L, B)  | D, 1 => Some (0, L, C)
  | E, 0 => Some (1, R, D)  | E, 1 => Some (1, R, F)
  | F, 0 => Some (0, R, E)  | F, 1 => Some (1, R, G)
  | G, 0 => Some (0, R, F)  | G, 1 => Some (1, R, E)
  | H, 0 => Some (1, R, G)  | H, 1 => Some (1, L, I)
  | I, 0 => Some (0, L, J)  | I, 1 => Some (0, L, H)
  | J, 0 => None            | J, 1 => Some (1, L, B)
  end.

(** H0 variant: 1RE1LG_0LB1LD_1LH1LA_0LB0LC_1RD1RF_0RE1RG_0RF1RE_1RC1LI_0LJ0LH_1RZ1LB *)
Definition tm_plus : TM := fun '(q, s) =>
  match q, s with
  | A, 0 => Some (1, R, E)  | A, 1 => Some (1, L, G)
  | B, 0 => Some (0, L, B)  | B, 1 => Some (1, L, D)
  | C, 0 => Some (1, L, H)  | C, 1 => Some (1, L, A)
  | D, 0 => Some (0, L, B)  | D, 1 => Some (0, L, C)
  | E, 0 => Some (1, R, D)  | E, 1 => Some (1, R, F)
  | F, 0 => Some (0, R, E)  | F, 1 => Some (1, R, G)
  | G, 0 => Some (0, R, F)  | G, 1 => Some (1, R, E)
  | H, 0 => Some (1, R, C)  | H, 1 => Some (1, L, I)
  | I, 0 => Some (0, L, J)  | I, 1 => Some (0, L, H)
  | J, 0 => None            | J, 1 => Some (1, L, B)
  end.

(* ============================================================================ *)
(* 3. Synchronized Bisimulation Infrastructure & Ones Counter                   *)
(* ============================================================================ *)

Definition sync_run (d : nat) (c c' : Q * tape) : Prop :=
  exists n, c -[ tm ]->> n / c' /\ c -[ tm_plus ]->> (n + 4 * d) / c'.

Lemma multistep_evstep : forall m n c c',
  c -[ m ]->> n / c' -> c -[ m ]->* c'.
Proof.
  intros m n c c' H. induction H; eauto.
Qed.

Lemma sync_to_evstep : forall d c c',
  sync_run d c c' -> c -[ tm ]->* c'.
Proof.
  intros d c c' [n [H _]]. eapply multistep_evstep; eauto.
Qed.

Lemma sync_to_evstep_plus : forall d c c',
  sync_run d c c' -> c -[ tm_plus ]->* c'.
Proof.
  intros d c c' [n [_ H]]. eapply multistep_evstep; eauto.
Qed.

Lemma sync_refl : forall c, sync_run 0 c c.
Proof.
  intros c. exists 0%nat. split; [apply multistep_0 | rewrite Nat.add_0_r; apply multistep_0].
Qed.

Lemma sync_refl' : forall c c', c = c' -> sync_run 0 c c'.
Proof.
  intros c c' ->. apply sync_refl.
Qed.

Lemma sync_trans : forall d1 d2 c1 c2 c3,
  sync_run d1 c1 c2 -> sync_run d2 c2 c3 -> sync_run (d1 + d2) c1 c3.
Proof.
  intros d1 d2 c1 c2 c3 [n1 [H1 P1]] [n2 [H2 P2]].
  exists (n1 + n2)%nat. split.
  - eapply multistep_trans; eauto.
  - replace (n1 + n2 + 4 * (d1 + d2))%nat with ((n1 + 4 * d1) + (n2 + 4 * d2))%nat by lia.
    eapply multistep_trans; eauto.
Qed.

Lemma sync_trans0 : forall d c1 c2 c3,
  sync_run 0 c1 c2 -> sync_run d c2 c3 -> sync_run d c1 c3.
Proof.
  intros d c1 c2 c3 H1 H2.
  replace d with (0 + d)%nat by lia.
  eapply sync_trans; eauto.
Qed.

Lemma sync_trans0_r : forall d c1 c2 c3,
  sync_run d c1 c2 -> sync_run 0 c2 c3 -> sync_run d c1 c3.
Proof.
  intros d c1 c2 c3 H1 H2.
  replace d with (d + 0)%nat by lia.
  eapply sync_trans; eauto.
Qed.

Lemma sync_step_l : forall d c c' c'',
  c -[ tm ]-> c' ->
  c -[ tm_plus ]-> c' ->
  sync_run d c' c'' ->
  sync_run d c c''.
Proof.
  intros d c c' c'' Hs1 Hs2 [n [H1 H2]].
  exists (S n). split.
  - eapply multistep_S; eauto.
  - replace (S n + 4 * d)%nat with (S (n + 4 * d)) by lia.
    eapply multistep_S; eauto.
Qed.

Lemma multistep_halted_unique : forall m n1 n2 c0 c1 c2,
  c0 -[ m ]->> n1 / c1 -> halted m c1 ->
  c0 -[ m ]->> n2 / c2 -> halted m c2 ->
  n1 = n2 /\ c1 = c2.
Proof.
  intros m n1. induction n1 as [| n1 IH]; intros [| n2] c0 c1 c2 H1 Hh1 H2 Hh2.
  - inversion H1; subst. inversion H2; subst. split; reflexivity.
  - inversion H1; subst. inversion H2; subst.
    exfalso. eapply (halted_no_step m c1 _ Hh1). exact H3.
  - inversion H1; subst. inversion H2; subst.
    exfalso. eapply (halted_no_step m c2 _ Hh2). exact H3.
  - inversion H1; subst. inversion H2; subst.
    pose proof (step_deterministic m _ _ _ H3 H5) as Heq. subst.
    destruct (IH _ _ _ _ H4 Hh1 H6 Hh2) as [Hn Hc].
    split; congruence.
Qed.

(** Ones counter (identical to BB10_n1_bound.v): counts ones on the halting tape before 1RZ. *)
Definition sym_val (s : Sym) : nat :=
  match s with
  | S0 => 0%nat
  | S1 => 1%nat
  end.

Fixpoint count1 (xs : list Sym) : nat :=
  match xs with
  | [] => 0%nat
  | x :: t => (sym_val x + count1 t)%nat
  end.

Definition ones (c : Q * tape) (N : nat) : Prop :=
  exists (q : Q) (L R : list Sym) (s : Sym),
    c = (q, (L *> const S0, s, R *> const S0)) /\
    N = (count1 L + sym_val s + count1 R)%nat.

Lemma count1_app : forall xs ys, count1 (xs ++ ys) = (count1 xs + count1 ys)%nat.
Proof. induction xs; intros; simpl; [reflexivity | rewrite IHxs; lia]. Qed.

Lemma count1_pow : forall xs n, count1 (xs^^n) = (n * count1 xs)%nat.
Proof. induction n; simpl; [reflexivity | rewrite count1_app, IHn; lia]. Qed.

Ltac prove_step_tm := (apply @step_left; reflexivity) || (apply @step_right; reflexivity).
Ltac sstep := eapply sync_step_l; [prove_step_tm | prove_step_tm | simpl_tape].
Ltac sfinish := apply sync_refl'; try (reflexivity || lia_refl).

(* ============================================================================ *)
(* 4. Tape Tokens & Alignment Helpers                                           *)
(* ============================================================================ *)

Definition lD : list Sym := [1; 0].
Definition lT : list Sym := [1; 1].
Definition lX : list Sym := [0; 1].
Definition lW : list Sym := [0; 1; 1; 1].
Definition lU : list Sym := [1; 0; 1; 0; 1; 1; 1; 0].

Definition rD : list Sym := [0; 1].
Definition rX : list Sym := [1; 0].
Definition rP : list Sym := [0; 1; 1; 0; 1; 0; 1; 1].

Lemma align_lpow : forall (x : Sym) xs ys n,
  (x :: xs)^^n *> x >> ys = x >> (xs ++ [x])^^n *> ys.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - simpl. rewrite !Str_app_assoc, IH. reflexivity.
Qed.

Lemma align_lpow_const : forall (x : Sym) xs n,
  (x :: xs)^^n *> const x = x >> (xs ++ [x])^^n *> const x.
Proof.
  intros x xs n. rewrite const_unfold at 1. apply align_lpow.
Qed.

Lemma lpow_double : forall {X} (xs : list X) n,
  xs^^(2 * n) = (xs ++ xs)^^n.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - replace (2 * S n)%nat with (S (S (2 * n))) by lia.
    cbn [lpow]. rewrite IH, app_assoc. reflexivity.
Qed.

Lemma rD_to_rX : forall n r, rD^^n *> 0 >> r = 0 >> rX^^n *> r.
Proof. intros. apply align_lpow. Qed.

Lemma rD_const : forall n, rD^^n *> const 0 = 0 >> rX^^n *> const 0.
Proof. intros. apply align_lpow_const. Qed.

Lemma lX_to_lD : forall n l, lX^^n *> 0 >> l = 0 >> lD^^n *> l.
Proof. intros. apply align_lpow. Qed.

Lemma lD_to_lX : forall n l, lD^^n *> 1 >> l = 1 >> lX^^n *> l.
Proof. intros. apply align_lpow. Qed.

Lemma lX_S_1 : forall n l, 1 >> lX^^n *> 0 >> l = lD^^(S n) *> l.
Proof.
  intros n l. rewrite lX_to_lD.
  change (1 >> 0 >> lD^^n *> l) with (lD *> lD^^n *> l).
  rewrite <- Str_app_assoc. reflexivity.
Qed.

Lemma lX_S_tail : forall n l, lX^^(S n) *> 1 >> l = 0 >> lD^^n *> lT *> l.
Proof.
  intros n l.
  change (lX^^(S n) *> 1 >> l) with (0 >> 1 >> lX^^n *> 1 >> l).
  rewrite <- lD_to_lX.
  change (0 >> lD^^n *> 1 >> 1 >> l) with (0 >> lD^^n *> lT *> l).
  reflexivity.
Qed.

Lemma lW_const_shift : forall k, lW^^k *> const 0 = 0 >> (lT ++ lD)^^k *> const 0.
Proof.
  intros k. apply align_lpow_const.
Qed.

(* ============================================================================ *)
(* 5. Literal Blank Boot (124 steps in tm, 128 steps in tm_plus, d = 1)         *)
(* ============================================================================ *)

Lemma boot_tm :
  c0 -[ tm ]->> 124 / (lD *> lT^^4 *> lD *> lT *> const 0 {{D}}> const 0).
Proof.
  unfold c0, tape0, q0, s0, lD, lT.
  do 124 (eapply multistep_S; [prove_step_tm | simpl_tape]).
  apply multistep_0.
Qed.

Lemma boot_tm_plus :
  c0 -[ tm_plus ]->> 128 / (lD *> lT^^4 *> lD *> lT *> const 0 {{D}}> const 0).
Proof.
  unfold c0, tape0, q0, s0, lD, lT.
  do 128 (eapply multistep_S; [prove_step_tm | simpl_tape]).
  apply multistep_0.
Qed.

Lemma boot_sync :
  sync_run 1 c0 (lD *> lT^^4 *> lD *> lT *> const 0 {{D}}> const 0).
Proof.
  exists 124%nat. split; [exact boot_tm | exact boot_tm_plus].
Qed.

(* ============================================================================ *)
(* 6. Primitive Sweeps (all sync_run 0, never using H0)                         *)
(* ============================================================================ *)

Lemma sweep_a : forall m l r,
  sync_run 0 (lD^^m *> l {{D}}> 0 >> r) (l {{D}}> rD^^m *> 0 >> r).
Proof.
  induction m as [| m IH]; intros l r.
  - sfinish.
  - unfold lD at 1. cbn [lpow app Str_app].
    sstep. sstep.
    eapply sync_trans0; [apply IH |].
    apply sync_refl'.
    change (rD^^m *> 0 >> 1 >> 0 >> r) with (rD^^m *> rD *> 0 >> r).
    rewrite lpow_shift'. reflexivity.
Qed.

Lemma sweep_a_const : forall m l,
  sync_run 0 (lD^^m *> l {{D}}> const 0) (l {{D}}> rD^^m *> const 0).
Proof.
  intros m l.
  rewrite const_unfold at 1.
  eapply sync_trans0; [apply sweep_a |].
  apply sync_refl'. rewrite <- const_unfold. reflexivity.
Qed.

Lemma sweep_u : forall k l r,
  sync_run 0 (l {{F}}> rX^^k *> r) (lX^^k *> l {{F}}> r).
Proof.
  induction k as [| k IH]; intros l r.
  - sfinish.
  - unfold rX at 1. cbn [lpow app Str_app].
    sstep. sstep.
    eapply sync_trans0; [apply IH |].
    apply sync_refl'.
    change (lX^^k *> 0 >> 1 >> l) with (lX^^k *> lX *> l).
    rewrite lpow_shift'. reflexivity.
Qed.

Lemma sweep_z : forall k l r,
  sync_run 0 (l {{E}}> rX^^k *> r) (lX^^k *> l {{E}}> r).
Proof.
  induction k as [| k IH]; intros l r.
  - sfinish.
  - unfold rX at 1. cbn [lpow app Str_app].
    sstep. sstep.
    eapply sync_trans0; [apply IH |].
    apply sync_refl'.
    change (lX^^k *> 0 >> 1 >> l) with (lX^^k *> lX *> l).
    rewrite lpow_shift'. reflexivity.
Qed.

Lemma sweep_y : forall j l r,
  sync_run 0 (lD *> l {{D}}> rX^^j *> r) (lD *> lT^^j *> l {{D}}> r).
Proof.
  induction j as [| j IH]; intros l r.
  - sfinish.
  - unfold lD at 1, rX at 1. cbn [lpow app Str_app].
    do 6 sstep.
    change (1 >> 0 >> 1 >> 1 >> l) with (lD *> (lT *> l)).
    eapply sync_trans0; [apply IH |].
    apply sync_refl'. rewrite lpow_shift'. reflexivity.
Qed.

(* ============================================================================ *)
(* 7. Native PARITY Macro Rules (Interior Peel, Wall Descent, Multi-Wall Cleanup) *)
(* ============================================================================ *)

Definition peel_cfg (j M : nat) (l : side) : Q * tape :=
  match j with
  | O => lD^^M *> l {{D}}> const 0
  | S j' => lD^^(S j') *> 0 >> lD^^M *> l {{D}}> const 0
  end.

Lemma peel_sweep_L : forall j M l,
  (j = 0 \/ 1 <= M)%nat ->
  sync_run 0 (peel_cfg j M (lT *> l))
             (1 >> l <{{D}} (rX^^(S M) *> 0 >> rX^^j *> const 0)).
Proof.
  intros [| j] M l Hcond.
  - unfold peel_cfg.
    eapply sync_trans0; [apply sweep_a_const |].
    rewrite rD_const. unfold lT. cbn [Str_app].
    sstep. sstep.
    apply sync_refl'.
    change (1 >> 0 >> rX^^M *> const 0) with (rX^^(S M) *> const 0).
    replace (0 >> rX^^0 *> const 0) with (const 0)
      by (cbn [lpow Str_app]; rewrite <- const_unfold; reflexivity).
    reflexivity.
  - destruct M as [| M']; [lia |].
    unfold peel_cfg.
    eapply sync_trans0; [apply sweep_a_const |].
    rewrite rD_const.
    change (lD^^(S M') *> lT *> l) with (1 >> 0 >> lD^^M' *> lT *> l).
    do 3 sstep.
    eapply sync_trans0; [apply sweep_a |].
    unfold lT. cbn [Str_app].
    rewrite rD_to_rX.
    sstep. sstep.
    apply sync_refl'.
    change (rX^^M' *> 1 >> 0 >> 0 >> 1 >> 0 >> rX^^j *> const 0)
      with (rX^^M' *> rX *> (0 >> 1 >> 0 >> rX^^j *> const 0)).
    rewrite lpow_shift'.
    reflexivity.
Qed.

Lemma peel_step : forall j M l,
  (j = 0 \/ 1 <= M)%nat ->
  sync_run 0 (peel_cfg j M (lT *> lT *> 1 >> l))
             (peel_cfg (S j) (S M) (lT *> 1 >> l)).
Proof.
  intros j M l Hcond.
  eapply sync_trans0; [apply peel_sweep_L; exact Hcond |].
  unfold lT. cbn [Str_app].
  do 5 sstep.
  change (F, (1 >> 1 >> l, 1, 0 >> 1 >> 0 >> rX^^M *> 0 >> rX^^j *> const 0))
    with ((1 >> 1 >> l) {{F}}> rX^^(S (S M)) *> 0 >> rX^^j *> const 0).
  eapply sync_trans0; [apply sweep_u |].
  sstep.
  eapply sync_trans0; [apply sweep_z |].
  rewrite const_unfold at 1.
  sstep.
  apply sync_refl'.
  unfold peel_cfg.
  rewrite lX_S_1, <- lD_to_lX.
  reflexivity.
Qed.

Lemma lT_shift_1 : forall k l, lT^^k *> 1 >> l = 1 >> lT^^k *> l.
Proof. intros. apply align_lpow. Qed.

Lemma peel_iter : forall k j M l,
  (j = 0 \/ 1 <= M)%nat ->
  sync_run 0 (peel_cfg j M (lT^^k *> lT *> 1 >> l))
             (peel_cfg (j + k) (M + k) (lT *> 1 >> l)).
Proof.
  induction k as [| k IH]; intros j M l Hcond.
  - replace (j + 0)%nat with j by lia.
    replace (M + 0)%nat with M by lia.
    sfinish.
  - change (lT^^(S k) *> lT *> 1 >> l) with (lT *> (lT^^k *> lT *> 1 >> l)).
    rewrite lpow_shift', lT_shift_1.
    eapply sync_trans0; [apply peel_step; exact Hcond |].
    rewrite <- lT_shift_1, <- lpow_shift'.
    eapply sync_trans0; [apply (IH (S j) (S M) l ltac:(lia)) |].
    apply sync_refl'.
    replace (S j + k)%nat with (j + S k)%nat by lia.
    replace (S M + k)%nat with (M + S k)%nat by lia.
    reflexivity.
Qed.

Lemma peel_finish_D : forall j M l,
  (j = 0 \/ 1 <= M)%nat ->
  sync_run 0 (peel_cfg j M (lT *> lD *> l))
             (lD *> lT^^j *> lD^^(S M) *> lT *> l {{D}}> const 0).
Proof.
  intros j M l Hcond.
  eapply sync_trans0; [apply peel_sweep_L; exact Hcond |].
  unfold lD. cbn [Str_app].
  do 3 sstep.
  change (E, (1 >> l, 1, 0 >> 1 >> 0 >> rX^^M *> 0 >> rX^^j *> const 0))
    with ((1 >> l) {{E}}> rX^^(S (S M)) *> 0 >> rX^^j *> const 0).
  eapply sync_trans0; [apply sweep_z |].
  sstep.
  rewrite <- lD_to_lX.
  change (1 >> 0 >> 1 >> 0 >> lD^^M *> 1 >> 1 >> l) with (lD *> (lD^^(S M) *> lT *> l)).
  eapply sync_trans0; [apply sweep_y |].
  sfinish.
Qed.

Lemma rule_interior_1 : forall n l,
  sync_run 0 (lD^^n *> lT *> lD *> l {{D}}> const 0)
             (lD^^(n + 2) *> lT *> l {{D}}> const 0).
Proof.
  intros n l.
  eapply sync_trans0; [apply (peel_finish_D 0 n l ltac:(left; reflexivity)) |].
  apply sync_refl'.
  replace (n + 2)%nat with (S (S n)) by lia.
  reflexivity.
Qed.

Lemma rule_interior_ge2 : forall r' n l,
  sync_run 0 (lD^^n *> lT^^(S (S r')) *> lD *> l {{D}}> const 0)
             (lD *> lT^^(S r') *> lD^^(n + S (S r')) *> lT *> l {{D}}> const 0).
Proof.
  intros r' n l.
  replace (S (S r')) with (S r' + 1)%nat at 1 by lia.
  rewrite lpow_add, Str_app_assoc.
  change (lD^^n *> lT^^(S r') *> lT^^1 *> lD *> l {{D}}> const 0)
    with (peel_cfg 0 n (lT^^(S r') *> lT *> lD *> l)).
  unfold lD at 1.
  eapply sync_trans0; [apply (peel_iter (S r') 0 n (0 >> l) ltac:(left; reflexivity)) |].
  change (1 >> 0 >> l) with (lD *> l).
  eapply sync_trans0; [apply peel_finish_D; right; lia |].
  apply sync_refl'.
  replace (0 + S r')%nat with (S r') by lia.
  replace (S (n + S r')) with (n + S (S r'))%nat by lia.
  reflexivity.
Qed.

Lemma peel_finish_W : forall j M l,
  (j = 0 \/ 1 <= M)%nat ->
  sync_run 0 (peel_cfg j M (lT *> lT *> 0 >> l))
             (lD *> lT^^j *> lD^^M *> lW *> 0 >> l {{D}}> const 0).
Proof.
  intros j M l Hcond.
  eapply sync_trans0; [apply peel_sweep_L; exact Hcond |].
  unfold lT. cbn [Str_app].
  do 15 sstep.
  eapply sync_trans0; [apply sweep_z |].
  sstep.
  rewrite lX_S_1.
  change (lD^^(S M) *> 0 >> 1 >> 1 >> 1 >> 0 >> l)
    with (lD *> (lD^^M *> lW *> 0 >> l)).
  eapply sync_trans0; [apply sweep_y |].
  sfinish.
Qed.

(** Wall descent at r = 2 against delimiter 0 (blank or previous W): 0 T^2 D^n -> 0 W D^(n+1) *)
Lemma rule_wall_2 : forall n l,
  sync_run 0 (lD^^n *> lT^^2 *> 0 >> l {{D}}> const 0)
             (lD^^(n + 1) *> lW *> 0 >> l {{D}}> const 0).
Proof.
  intros n l.
  change (lD^^n *> lT^^2 *> 0 >> l {{D}}> const 0)
    with (peel_cfg 0 n (lT *> lT *> 0 >> l)).
  eapply sync_trans0; [apply (peel_finish_W 0 n l ltac:(left; reflexivity)) |].
  apply sync_refl'.
  replace (n + 1)%nat with (S n) by lia.
  reflexivity.
Qed.

(** Wall descent at r >= 3 (r = S (S (S r'))) against delimiter 0:
    0 T^(r'+3) D^n -> 0 W D^(n+r'+1) T^(r'+1) D *)
Lemma rule_wall_ge3 : forall r' n l,
  sync_run 0 (lD^^n *> lT^^(S (S (S r'))) *> 0 >> l {{D}}> const 0)
             (lD *> lT^^(S r') *> lD^^(n + S r') *> lW *> 0 >> l {{D}}> const 0).
Proof.
  intros r' n l.
  replace (S (S (S r'))) with (S r' + 2)%nat by lia.
  rewrite lpow_add, Str_app_assoc.
  change (lD^^n *> lT^^(S r') *> lT^^2 *> 0 >> l {{D}}> const 0)
    with (peel_cfg 0 n (lT^^(S r') *> lT *> lT *> 0 >> l)).
  change (lT *> 0 >> l) with (1 >> 1 >> 0 >> l).
  eapply sync_trans0; [apply (peel_iter (S r') 0 n (1 >> 0 >> l) ltac:(left; reflexivity)) |].
  change (1 >> 1 >> 0 >> l) with (lT *> 0 >> l).
  eapply sync_trans0; [apply peel_finish_W; right; lia |].
  apply sync_refl'.
  replace (0 + S r')%nat with (S r') by lia.
  reflexivity.
Qed.

(** Multi-wall cleanup (k >= 2 walls, written k + 2):
    W^(k+2) D^m -> (D T)^k D T^2 D T^m D *)
Lemma rule_cleanup : forall k m,
  sync_run 0 (lD^^m *> lW^^(k + 2) *> const 0 {{D}}> const 0)
             (lD *> lT^^m *> lD *> lT^^2 *> lD *> (lT ++ lD)^^k *> const 0 {{D}}> const 0).
Proof.
  intros k m.
  replace (k + 2)%nat with (2 + k)%nat by lia.
  rewrite lpow_add, Str_app_assoc, lW_const_shift.
  eapply sync_trans0; [apply sweep_a_const |].
  rewrite rD_const.
  unfold lW. cbn [lpow app Str_app].
  do 11 sstep.
  change (1 >> 0 >> 1 >> 0 >> 1 >> 1 >> 1 >> 1 >> 1 >> 0 >> (lT ++ lD)^^k *> const 0)
    with (lD *> (lD *> lT^^2 *> lD *> (lT ++ lD)^^k *> const 0)).
  eapply sync_trans0; [apply sweep_y |].
  sfinish.
Qed.

(* ============================================================================ *)
(* 8. Odd-Face Selector Rules (Wall-Pair Tile, Halt, H0 Bridge, U-Tile, Sweep)  *)
(* ============================================================================ *)

(** Left sweep on odd face W^k T D^mu -> W^k D^(mu+1) with C on last W's 0 *)
Lemma selector_enter : forall k mu,
  sync_run 0 (lD^^mu *> lT *> lW^^k *> const 0 {{D}}> const 0)
             (lW^^k *> const 0 <{{C}} (rD^^(S mu) *> const 0)).
Proof.
  intros k mu.
  eapply sync_trans0; [apply sweep_a_const |].
  rewrite rD_const.
  unfold lT. cbn [Str_app].
  do 3 sstep.
  apply sync_refl'.
  change (0 >> 1 >> 0 >> rX^^mu *> const 0) with (rD *> 0 >> rX^^mu *> const 0).
  rewrite <- rD_const. reflexivity.
Qed.

(** Wall-pair tile (8 steps, sync_run 0): W^2 -> P on right *)
Lemma selector_wall_pair : forall l r,
  sync_run 0 (lW *> lW *> l <{{C}} r)
             (l <{{C}} (rP *> r)).
Proof.
  intros l r.
  unfold lW, rP. cbn [Str_app].
  do 8 sstep.
  sfinish.
Qed.

Lemma selector_wall_pairs : forall n l r,
  sync_run 0 (lW^^(2 * n) *> l <{{C}} r)
             (l <{{C}} (rP^^n *> r)).
Proof.
  induction n as [| n IH]; intros l r.
  - sfinish.
  - replace (2 * S n)%nat with (2 + 2 * n)%nat by lia.
    rewrite lpow_add, Str_app_assoc.
    change (lW^^2 *> lW^^(2 * n) *> l) with (lW *> lW *> (lW^^(2 * n) *> l)).
    eapply sync_trans0; [apply selector_wall_pair |].
    eapply sync_trans0; [apply IH |].
    apply sync_refl'. rewrite lpow_shift'. reflexivity.
Qed.

(** Odd k = 2*n + 1: physical halt at J reading 0 (sync_run 0) *)
Definition c_halt_cfg (n M : nat) : Q * tape :=
  const 0 <{{J}} (0 >> 1 >> 0 >> 1 >> 1 >> rP^^n *> rD^^M *> const 0).

Lemma c_halt_halted_tm : forall n M, halted tm (c_halt_cfg n M).
Proof. intros. reflexivity. Qed.

Lemma c_halt_halted_tm_plus : forall n M, halted tm_plus (c_halt_cfg n M).
Proof. intros. reflexivity. Qed.

Lemma ones_c_halt : forall n M, ones (c_halt_cfg n M) (3 + 5 * n + M)%nat.
Proof.
  intros n M.
  exists J, (@nil Sym), ([0; 1; 0; 1; 1] ++ rP^^n ++ rD^^M), S0.
  split.
  - unfold c_halt_cfg. rewrite !Str_app_assoc. reflexivity.
  - rewrite !count1_app, !count1_pow. simpl. lia.
Qed.

Lemma selector_odd_halt : forall n mu,
  sync_run 0 (lD^^mu *> lT *> lW^^(2 * n + 1) *> const 0 {{D}}> const 0)
             (c_halt_cfg n (S mu)).
Proof.
  intros n mu.
  eapply sync_trans0; [apply selector_enter |].
  replace (2 * n + 1)%nat with (2 * n + 1)%nat by lia.
  rewrite lpow_add, Str_app_assoc.
  eapply sync_trans0; [apply selector_wall_pairs |].
  unfold lW. cbn [lpow app Str_app].
  do 5 sstep.
  sfinish.
Qed.

(** At H0 the paths take three steps in tm (C0 H0 G1) and seven in tm_plus
    (C0 H0 C1 A1 G0 F1 G1) before reaching the same configuration. *)
Lemma selector_H0_bridge : forall r,
  sync_run 1 (const 0 <{{C}} r)
             ([1; 1; 0] *> const 0 {{E}}> r).
Proof.
  intros r.
  exists 3%nat. split.
  - do 3 (eapply multistep_S; [prove_step_tm | simpl_tape]).
    replace ([1; 1; 0] *> const 0) with (1 >> 1 >> const 0)
      by (cbn [Str_app]; rewrite <- const_unfold; reflexivity).
    apply multistep_0.
  - do 7 (eapply multistep_S; [prove_step_tm | simpl_tape]).
    replace ([1; 1; 0] *> const 0) with (1 >> 1 >> const 0)
      by (cbn [Str_app]; rewrite <- const_unfold; reflexivity).
    apply multistep_0.
Qed.

(** U-tile (14 steps, sync_run 0): [011] P -> U [011] *)
Lemma selector_U_tile : forall l r,
  sync_run 0 ([1; 1; 0] *> l {{E}}> rP *> r)
             ([1; 1; 0] *> lU *> l {{E}}> r).
Proof.
  intros l r.
  unfold rP, lU. cbn [Str_app].
  do 14 sstep.
  sfinish.
Qed.

Lemma selector_U_tiles : forall n l r,
  sync_run 0 ([1; 1; 0] *> l {{E}}> rP^^n *> r)
             ([1; 1; 0] *> lU^^n *> l {{E}}> r).
Proof.
  induction n as [| n IH]; intros l r.
  - sfinish.
  - cbn [lpow]. rewrite Str_app_assoc.
    eapply sync_trans0; [apply selector_U_tile |].
    eapply sync_trans0; [apply IH |].
    apply sync_refl'. rewrite lpow_shift'. reflexivity.
Qed.

(** Even-k end sweep (M = S m >= 1, sync_run 0): [011] D^(S m) -> T D T^(S m) D *)
Lemma selector_end_sweep : forall m l,
  sync_run 0 ([1; 1; 0] *> l {{E}}> rD^^(S m) *> const 0)
             (lD *> lT^^(S m) *> lD *> lT *> l {{D}}> const 0).
Proof.
  intros m l.
  cbn [lpow]. rewrite Str_app_assoc, rD_const.
  unfold rD. cbn [Str_app].
  do 9 sstep.
  eapply sync_trans0; [apply sweep_z |].
  sstep.
  rewrite lX_S_1.
  eapply sync_trans0; [apply sweep_a_const |].
  rewrite rD_const.
  do 11 sstep.
  change (D, (1 >> 0 >> 1 >> 0 >> 1 >> 1 >> l, 1, 0 >> rX^^m *> const 0))
    with (lD *> (lD *> lT *> l) {{D}}> rX^^(S m) *> const 0).
  eapply sync_trans0; [apply sweep_y |].
  sfinish.
Qed.

(** Complete even-k (k = 2*n) odd-face retry (sync_run 1!):
    W^(2n) T D^mu -> U^n T D T^(S mu) D *)
Lemma selector_even_retry : forall n mu,
  sync_run 1 (lD^^mu *> lT *> lW^^(2 * n) *> const 0 {{D}}> const 0)
             (lD *> lT^^(S mu) *> lD *> lT *> lU^^n *> const 0 {{D}}> const 0).
Proof.
  intros n mu.
  eapply sync_trans0; [apply selector_enter |].
  eapply sync_trans0; [apply selector_wall_pairs |].
  eapply sync_trans0_r; [apply selector_H0_bridge |].
  eapply sync_trans0; [apply selector_U_tiles |].
  apply selector_end_sweep.
Qed.

(* ============================================================================ *)
(* 9. Evaluator g_r, Normalization, and Exact Even/Odd Epoch Laws               *)
(* ============================================================================ *)

Local Open Scope nat_scope.

Fixpoint iter {X : Type} (n : nat) (f : X -> X) (x : X) : X :=
  match n with
  | 0 => x
  | S n' => f (iter n' f x)
  end.

Lemma iter_S' : forall {X : Type} n (f : X -> X) x,
  iter (S n) f x = iter n f (f x).
Proof. induction n; intros; simpl; [reflexivity | rewrite <- IHn; reflexivity]. Qed.

Lemma iter_add : forall {X : Type} a b (f : X -> X) x,
  iter (a + b) f x = iter a f (iter b f x).
Proof. induction a; intros; simpl; [reflexivity | rewrite IHa; reflexivity]. Qed.

Lemma iter_mono_x : forall f,
  (forall a b, a <= b -> f a <= f b) ->
  forall n x y, x <= y -> iter n f x <= iter n f y.
Proof. intros f Hf. induction n; intros x y Hxy; simpl; [exact Hxy | apply Hf, IHn; exact Hxy]. Qed.

Lemma iter_ge : forall f,
  (forall x, x <= f x) ->
  forall n x, x <= iter n f x.
Proof. intros f Hf. induction n; intros x; simpl; [lia | pose proof (IHn x); pose proof (Hf (iter n f x)); lia]. Qed.

Lemma iter_mono_n : forall f,
  (forall x, x <= f x) ->
  forall a b x, a <= b -> iter a f x <= iter b f x.
Proof.
  intros f Hf a b x Hab.
  replace b with ((b - a) + a) by lia.
  rewrite iter_add. apply iter_ge; exact Hf.
Qed.

Fixpoint g (r n : nat) : nat :=
  match r with
  | 0 => n
  | 1 => n + 2
  | S r' => iter (n + S r') (g r') 1
  end.

Lemma g_1 : forall n, g 1 n = n + 2.
Proof. reflexivity. Qed.

Lemma g_SS : forall r' n, g (S (S r')) n = iter (n + S (S r')) (g (S r')) 1.
Proof. reflexivity. Qed.

Opaque g.

Lemma iter_g1 : forall k x, iter k (g 1) x = x + 2 * k.
Proof. induction k; intros; cbn [iter]; [lia | rewrite IHk, g_1; lia]. Qed.

Lemma g_2 : forall n, g 2 n = 2 * n + 5.
Proof. intros. rewrite g_SS, iter_g1. lia. Qed.

Lemma iter_g2 : forall k, iter k (g 2) 1 = 6 * 2 ^ k - 5.
Proof.
  induction k as [| k IH].
  - simpl. lia.
  - simpl iter. rewrite IH, g_2.
    assert (Hpow : 1 <= 2 ^ k) by (apply Nat.neq_0_lt_0; apply Nat.pow_nonzero; lia).
    rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma g_3 : forall n, g 3 n = 48 * 2 ^ n - 5.
Proof.
  intros n. rewrite g_SS, iter_g2.
  rewrite Nat.pow_add_r. change (2 ^ 3) with 8. lia.
Qed.

Lemma g_gt : forall r n, 1 <= r -> n + 2 <= g r n.
Proof.
  induction r as [| [| r'] IH]; intros n Hr.
  - lia.
  - rewrite g_1. lia.
  - rewrite g_SS.
    assert (Hinc : forall k x, x + 2 * k <= iter k (g (S r')) x).
    { induction k as [| k IHk]; intros x; simpl; [lia |].
      pose proof (IHk x). pose proof (IH (iter k (g (S r')) x) ltac:(lia)). lia. }
    pose proof (Hinc (n + S (S r')) 1). lia.
Qed.

Lemma g_mono_n : forall r x y, 1 <= r -> x <= y -> g r x <= g r y.
Proof.
  destruct r as [| [| r']]; intros x y Hr Hxy.
  - lia.
  - rewrite !g_1. lia.
  - rewrite !g_SS.
    apply iter_mono_n; [intros z; pose proof (g_gt (S r') z ltac:(lia)); lia | lia].
Qed.

Lemma g_3_odd : forall n, Nat.Odd (g 3 n).
Proof.
  intros n. rewrite g_3.
  assert (Hpow : 1 <= 2 ^ n) by (apply Nat.neq_0_lt_0; apply Nat.pow_nonzero; lia).
  exists (24 * 2 ^ n - 3). lia.
Qed.

Lemma g_4_odd : forall n, Nat.Odd (g 4 n).
Proof.
  intros n. rewrite g_SS.
  replace (n + 4) with (S (n + 3)) by lia.
  simpl iter. apply g_3_odd.
Qed.

Lemma iter_gt : forall f, (forall x, x + 1 <= f x) -> forall k x, x + k <= iter k f x.
Proof.
  intros f Hf. induction k as [| k IH]; intros x; simpl; [lia |].
  pose proof (IH x). pose proof (Hf (iter k f x)). lia.
Qed.

(** Single-D elimination: D T^r D^n -> T^r D^(g r n) for all r >= 1! *)
Lemma interior_g : forall r, 1 <= r -> forall n l,
  sync_run 0 (lD^^n *> lT^^r *> lD *> l {{D}}> const S0)
             (lD^^(g r n) *> lT^^r *> l {{D}}> const S0).
Proof.
  induction r as [| [| r'] IH]; intros Hr n l.
  - lia.
  - rewrite g_1.
    change (lT^^1 *> lD *> l) with (lT *> lD *> l).
    change (lT^^1 *> l) with (lT *> l).
    apply rule_interior_1.
  - assert (Hiter : forall k x l0,
      sync_run 0 (lD^^x *> lT^^(S r') *> lD^^k *> l0 {{D}}> const S0)
                 (lD^^(iter k (g (S r')) x) *> lT^^(S r') *> l0 {{D}}> const S0)).
    { induction k as [| k IHk]; intros x l0.
      - sfinish.
      - cbn [lpow]. rewrite Str_app_assoc.
        eapply sync_trans0; [apply IH; lia |].
        eapply sync_trans0; [apply IHk |].
        rewrite iter_S'. sfinish. }
    eapply sync_trans0; [apply rule_interior_ge2 |].
    change (lD *> lT^^(S r') *> lD^^(n + S (S r')) *> lT *> l {{D}}> const S0)
      with (lD^^1 *> lT^^(S r') *> lD^^(n + S (S r')) *> lT *> l {{D}}> const S0).
    eapply sync_trans0; [apply Hiter |].
    rewrite <- g_SS.
    rewrite lpow_shift'. sfinish.
Qed.

Lemma interior_g_iter : forall r, 1 <= r -> forall k x l,
  sync_run 0 (lD^^x *> lT^^r *> lD^^k *> l {{D}}> const S0)
             (lD^^(iter k (g r) x) *> lT^^r *> l {{D}}> const S0).
Proof.
  intros r Hr. induction k as [| k IH]; intros x l.
  - sfinish.
  - cbn [lpow]. rewrite Str_app_assoc.
    eapply sync_trans0; [apply interior_g; exact Hr |].
    eapply sync_trans0; [apply IH |].
    rewrite iter_S'. sfinish.
Qed.

(** Normalize (D T)^j on the left of T^r D^n (used in even renewal cleanup): *)
Lemma norm_DT_pairs : forall j r n l,
  1 <= r -> 1 <= n ->
  exists n',
    sync_run 0 (lD^^n *> lT^^r *> (lT ++ lD)^^j *> l {{D}}> const S0)
               (lD^^n' *> lT^^(r + j) *> l {{D}}> const S0) /\
    (j = 0 -> n' = n) /\
    (1 <= j -> g (r + j) 1 <= n').
Proof.
  induction j as [| j IH]; intros r n l Hr Hn.
  - exists n. replace (r + 0) with r by lia.
    split; [sfinish | split; [intros _; reflexivity | lia]].
  - cbn [lpow]. rewrite !Str_app_assoc.
    change (lD^^n *> lT^^r *> lT *> lD *> (lT ++ lD)^^j *> l {{D}}> const S0)
      with (lD^^n *> (lT^^r *> lT *> lD *> (lT ++ lD)^^j *> l) {{D}}> const S0).
    destruct (IH (S r) (g (S r) n) l ltac:(lia) ltac:(pose proof (g_gt (S r) n ltac:(lia)); lia))
      as [n' [Hrun [Hz Hge]]].
    exists n'. split.
    + rewrite lpow_shift'.
      eapply sync_trans0; [apply (interior_g (S r) ltac:(lia)) |].
      replace (r + S j) with (S r + j) by lia.
      exact Hrun.
    + split; [lia | intros _].
      destruct j as [| j'].
      * rewrite Hz; [| reflexivity].
        replace (r + 1) with (S r) by lia.
        apply g_mono_n; lia.
      * replace (r + S (S j')) with (S r + S j') by lia.
        apply Hge; lia.
Qed.

(** Normalize U^j (U = D T D D) on the left of T^r D^n (used in odd-face retry): *)
Lemma norm_U_pow : forall j r n l,
  1 <= r -> 1 <= n ->
  exists n',
    sync_run 0 (lD^^n *> lT^^r *> lU^^j *> l {{D}}> const S0)
               (lD^^n' *> lT^^(r + j) *> l {{D}}> const S0) /\
    (j = 0 -> n' = n) /\
    (1 <= j -> g (r + j) 1 <= n').
Proof.
  induction j as [| j IH]; intros r n l Hr Hn.
  - exists n. replace (r + 0) with r by lia.
    split; [sfinish | split; [intros _; reflexivity | lia]].
  - set (n1 := g r (g r n)).
    assert (Hn1 : 1 <= n1) by (unfold n1; pose proof (g_gt r n Hr); pose proof (g_gt r (g r n) Hr); lia).
    set (n2 := g (S r) n1).
    assert (Hn2 : 1 <= n2) by (unfold n2; pose proof (g_gt (S r) n1 ltac:(lia)); lia).
    destruct (IH (S r) n2 l ltac:(lia) Hn2) as [n' [Hrun [Hz Hge]]].
    exists n'. split.
    + cbn [lpow]. rewrite Str_app_assoc.
      change (lU *> lU^^j *> l) with (lD *> lD *> lT *> lD *> lU^^j *> l).
      eapply sync_trans0; [apply (interior_g r Hr) |].
      eapply sync_trans0; [apply (interior_g r Hr) |].
      rewrite lpow_shift'.
      eapply sync_trans0; [apply (interior_g (S r) ltac:(lia)) |].
      replace (r + S j) with (S r + j) by lia.
      exact Hrun.
    + split; [lia | intros _].
      destruct j as [| j'].
      * rewrite Hz; [| reflexivity].
        replace (r + 1) with (S r) by lia.
        unfold n2. apply g_mono_n; lia.
      * replace (r + S (S j')) with (S r + S j') by lia.
        apply Hge; lia.
Qed.

(** Generic wall descent step: T^(r+2) D^m -> W T^r D^(m') with m' >= m (for r >= 1) *)
Lemma wall_descend_step : forall r m k,
  1 <= r ->
  sync_run 0 (lD^^m *> lT^^(r + 2) *> lW^^k *> const S0 {{D}}> const S0)
             (lD^^(iter (m + r) (g r) 1) *> lT^^r *> lW^^(S k) *> const S0 {{D}}> const S0).
Proof.
  intros r m k Hr.
  destruct r as [| r']; [lia |].
  replace (S r' + 2) with (S (S (S r'))) by lia.
  assert (H0 : exists l0, lW^^k *> const S0 = S0 >> l0).
  { destruct k as [| k'].
    - exists (const S0). apply const_unfold.
    - exists ([S1; S1; S1] *> lW^^k' *> const S0). reflexivity. }
  destruct H0 as [l0 Hl0].
  rewrite Hl0.
  eapply sync_trans0; [apply rule_wall_ge3 |].
  change (lD *> lT^^(S r') *> lD^^(m + S r') *> lW *> S0 >> l0 {{D}}> const S0)
    with (lD^^1 *> lT^^(S r') *> lD^^(m + S r') *> lW *> S0 >> l0 {{D}}> const S0).
  eapply sync_trans0; [apply interior_g_iter; lia |].
  rewrite <- Hl0.
  sfinish.
Qed.

(** Multi-step wall descent from rank r + 2*steps down to r (for r >= 1): *)
Lemma wall_descend_many : forall steps r m k,
  1 <= r ->
  exists m',
    sync_run 0 (lD^^m *> lT^^(r + 2 * steps) *> lW^^k *> const S0 {{D}}> const S0)
               (lD^^m' *> lT^^r *> lW^^(k + steps) *> const S0 {{D}}> const S0) /\
    m <= m'.
Proof.
  induction steps as [| steps IH]; intros r m k Hr.
  - exists m. replace (r + 2 * 0) with r by lia. replace (k + 0) with k by lia.
    split; [sfinish | lia].
  - set (r_hi := r + 2 * steps).
    set (m1 := iter (m + r_hi) (g r_hi) 1).
    assert (Hm1 : m <= m1).
    { unfold m1. pose proof (iter_gt (g r_hi) (fun x => ltac:(pose proof (g_gt r_hi x ltac:(lia)); lia)) (m + r_hi) 1). lia. }
    destruct (IH r m1 (S k) Hr) as [m' [Hrun Hm']].
    exists m'. split; [| lia].
    replace (r + 2 * S steps) with (r_hi + 2) by lia.
    eapply sync_trans0; [apply wall_descend_step; lia |].
    replace (k + S steps) with (S k + steps) by lia.
    exact Hrun.
Qed.

(** EVEN EPOCH LAW (s = 2*k >= 6, i.e. k >= 3, sync_run 0):
    T^(2*k) D^m -> T^s' D^m' with s' = k - 4 + 6 * 2^a, a odd, a >= m + 6, m' >= g s' 1. *)
Lemma epoch_even : forall k m,
  3 <= k -> 1 <= m ->
  exists a s' m',
    sync_run 0 (lD^^m *> lT^^(2 * k) *> const S0 {{D}}> const S0)
               (lD^^m' *> lT^^s' *> const S0 {{D}}> const S0) /\
    Nat.Odd a /\
    m + 6 <= a /\
    s' = k + 6 * 2 ^ a - 4 /\
    s' + 8 = k + 4 + 6 * 2 ^ a /\
    g s' 1 <= m'.
Proof.
  intros k m Hk Hm.
  (* 1. Descend k - 3 times from 2*k down to 6 *)
  destruct (wall_descend_many (k - 3) 6 m 0 ltac:(lia)) as [m6 [H1 Hm6]].
  replace (6 + 2 * (k - 3)) with (2 * k) in H1 by lia.
  replace (0 + (k - 3)) with (k - 3) in H1 by lia.
  (* 2. Descend 6 -> 4: m4 = iter (m6 + 4) (g 4) 1, odd, >= m6 + 4 *)
  set (m4 := iter (m6 + 4) (g 4) 1).
  assert (Hm4_odd : Nat.Odd m4).
  { unfold m4. replace (m6 + 4) with (S (m6 + 3)) by lia. simpl iter. apply g_4_odd. }
  assert (Hm4_ge : m6 + 4 <= m4).
  { unfold m4. pose proof (iter_gt (g 4) (fun x => ltac:(pose proof (g_gt 4 x ltac:(lia)); lia)) (m6 + 4) 1). lia. }
  assert (H2 : sync_run 0 (lD^^m6 *> lT^^6 *> lW^^(k - 3) *> const S0 {{D}}> const S0)
                          (lD^^m4 *> lT^^4 *> lW^^(k - 2) *> const S0 {{D}}> const S0)).
  { replace (k - 2) with (S (k - 3)) by lia.
    apply (wall_descend_step 4 m6 (k - 3) ltac:(lia)). }
  (* 3. Descend 4 -> 2: a = m4 + 2 (odd, >= m + 6), gives D^(6*2^a - 5) T^2 W^(k-1) *)
  set (a := m4 + 2).
  assert (Ha_odd : Nat.Odd a) by (destruct Hm4_odd as [u Hu]; exists (S u); unfold a; lia).
  assert (Ha_ge : m + 6 <= a) by (unfold a; lia).
  assert (Hpow_a : 128 <= 2 ^ a).
  { change 128 with (2 ^ 7). apply Nat.pow_le_mono_r; lia. }
  assert (H3 : sync_run 0 (lD^^m4 *> lT^^4 *> lW^^(k - 2) *> const S0 {{D}}> const S0)
                          (lD^^(6 * 2 ^ a - 5) *> lT^^2 *> lW^^(k - 1) *> const S0 {{D}}> const S0)).
  { replace (k - 1) with (S (k - 2)) by lia.
    rewrite <- iter_g2. unfold a.
    apply (wall_descend_step 2 m4 (k - 2) ltac:(lia)). }
  (* 4. Wall descent at r = 2: W^(k-1) T^2 D^(6*2^a - 5) -> W^k D^(6*2^a - 4) *)
  assert (H4 : sync_run 0 (lD^^(6 * 2 ^ a - 5) *> lT^^2 *> lW^^(k - 1) *> const S0 {{D}}> const S0)
                          (lD^^(6 * 2 ^ a - 4) *> lW^^k *> const S0 {{D}}> const S0)).
  { assert (H0 : exists l0, lW^^(k - 1) *> const S0 = S0 >> l0).
    { destruct (k - 1) as [| k'].
      - exists (const S0). apply const_unfold.
      - exists ([S1; S1; S1] *> lW^^k' *> const S0). reflexivity. }
    destruct H0 as [l0 Hl0].
    assert (HkW : lW^^k *> const S0 = lW *> lW^^(k - 1) *> const S0).
    { destruct k as [| k']; [lia |]. replace (S k' - 1) with k' by lia.
      cbn [lpow]. rewrite Str_app_assoc. reflexivity. }
    rewrite HkW.
    rewrite Hl0.
    replace (6 * 2 ^ a - 4) with ((6 * 2 ^ a - 5) + 1) by lia.
    apply rule_wall_2. }
  (* 5. Multi-wall cleanup (k = (k - 2) + 2): W^k D^mc -> (D T)^(k-2) D T^2 D T^mc D *)
  set (mc := 6 * 2 ^ a - 4).
  assert (Hmc : 1 <= mc) by (unfold mc; lia).
  assert (H5 : sync_run 0 (lD^^mc *> lW^^k *> const S0 {{D}}> const S0)
                          (lD *> lT^^mc *> lD *> lT^^2 *> lD *> (lT ++ lD)^^(k - 2) *> const S0 {{D}}> const S0)).
  { replace k with ((k - 2) + 2) at 1 by lia. apply rule_cleanup. }
  (* 6. Normalize the cleaned-up word *)
  set (n1 := g mc 1).
  assert (Hn1 : 1 <= n1) by (unfold n1; pose proof (g_gt mc 1 Hmc); lia).
  set (n2 := g (mc + 2) n1).
  assert (Hn2 : 1 <= n2) by (unfold n2; pose proof (g_gt (mc + 2) n1 ltac:(lia)); lia).
  destruct (norm_DT_pairs (k - 2) (mc + 2) n2 (const S0) ltac:(lia) Hn2) as [m' [Hnorm [_ Hm'_ge]]].
  set (s' := k + 6 * 2 ^ a - 4).
  assert (Hs'_eq : mc + 2 + (k - 2) = s') by (unfold mc, s'; lia).
  exists a, s', m'.
  repeat split; try assumption; try lia.
  - eapply sync_trans0; [exact H1 |].
    eapply sync_trans0; [exact H2 |].
    eapply sync_trans0; [exact H3 |].
    eapply sync_trans0; [exact H4 |].
    eapply sync_trans0; [exact H5 |].
    change (lD *> lT^^mc *> lD *> lT^^2 *> lD *> (lT ++ lD)^^(k - 2) *> const S0 {{D}}> const S0)
      with (lD^^1 *> lT^^mc *> lD *> (lT^^2 *> lD *> (lT ++ lD)^^(k - 2) *> const S0) {{D}}> const S0).
    eapply sync_trans0; [apply (interior_g mc Hmc) |].
    replace (lT^^mc *> lT^^2 *> lD *> (lT ++ lD)^^(k - 2) *> const S0)
      with (lT^^(mc + 2) *> lD *> (lT ++ lD)^^(k - 2) *> const S0)
      by (rewrite lpow_add, Str_app_assoc; reflexivity).
    eapply sync_trans0; [apply (interior_g (mc + 2) ltac:(lia)) |].
    rewrite <- Hs'_eq. exact Hnorm.
  - rewrite <- Hs'_eq. apply Hm'_ge. lia.
Qed.

(** ODD EPOCH DESCENT TO ODD FACE (s = 2*k + 1 >= 5, i.e. k >= 2, sync_run 0):
    T^(2*k + 1) D^m -> W^k T D^(96 * 2^b - 7), b odd, b >= m + 3. *)
Lemma epoch_odd_to_face : forall k m,
  2 <= k ->
  exists b,
    sync_run 0 (lD^^m *> lT^^(2 * k + 1) *> const S0 {{D}}> const S0)
               (lD^^(96 * 2 ^ b - 7) *> lT *> lW^^k *> const S0 {{D}}> const S0) /\
    Nat.Odd b /\
    m + 3 <= b.
Proof.
  intros k m Hk.
  (* 1. Descend k - 2 times from 2*k + 1 down to 5 *)
  destruct (wall_descend_many (k - 2) 5 m 0 ltac:(lia)) as [m5 [H1 Hm5]].
  replace (5 + 2 * (k - 2)) with (2 * k + 1) in H1 by lia.
  replace (0 + (k - 2)) with (k - 2) in H1 by lia.
  (* 2. Descend 5 -> 3: b = iter (m5 + 2) (g 3) 1 (odd, >= m5 + 3), m3 = g 3 b = 48*2^b - 5 *)
  set (b := iter (m5 + 2) (g 3) 1).
  assert (Hb_odd : Nat.Odd b).
  { unfold b. replace (m5 + 2) with (S (m5 + 1)) by lia. simpl iter. apply g_3_odd. }
  assert (Hb_ge : m5 + 3 <= b).
  { unfold b. pose proof (iter_gt (g 3) (fun x => ltac:(pose proof (g_gt 3 x ltac:(lia)); lia)) (m5 + 2) 1). lia. }
  assert (Hpow_b : 8 <= 2 ^ b).
  { change 8 with (2 ^ 3). apply Nat.pow_le_mono_r; lia. }
  assert (H2 : sync_run 0 (lD^^m5 *> lT^^5 *> lW^^(k - 2) *> const S0 {{D}}> const S0)
                          (lD^^(48 * 2 ^ b - 5) *> lT^^3 *> lW^^(k - 1) *> const S0 {{D}}> const S0)).
  { replace (k - 1) with (S (k - 2)) by lia.
    rewrite <- g_3. unfold b.
    replace (g 3 (iter (m5 + 2) (g 3) 1)) with (iter (m5 + 3) (g 3) 1)
      by (replace (m5 + 3) with (S (m5 + 2)) by lia; reflexivity).
    apply (wall_descend_step 3 m5 (k - 2) ltac:(lia)). }
  (* 3. Descend 3 -> 1: mu = iter (m3 + 1) (g 1) 1 = 2*m3 + 3 = 96*2^b - 7 *)
  assert (H3 : sync_run 0 (lD^^(48 * 2 ^ b - 5) *> lT^^3 *> lW^^(k - 1) *> const S0 {{D}}> const S0)
                          (lD^^(96 * 2 ^ b - 7) *> lT *> lW^^k *> const S0 {{D}}> const S0)).
  { assert (HkS : k = S (k - 1)) by lia.
    rewrite HkS at 2.
    replace (96 * 2 ^ b - 7) with (iter ((48 * 2 ^ b - 5) + 1) (g 1) 1)
      by (rewrite iter_g1; lia).
    change (lT *> lW^^(S (k - 1)) *> const S0) with (lT^^1 *> lW^^(S (k - 1)) *> const S0).
    apply (wall_descend_step 1 (48 * 2 ^ b - 5) (k - 1) ltac:(lia)). }
  exists b. repeat split; try assumption; try lia.
  eapply sync_trans0; [exact H1 |].
  eapply sync_trans0; [exact H2 | exact H3].
Qed.

(** ODD RETRY LAW (s = 4*l + 1 >= 5, i.e. l >= 1, q = s + 8 = 4*l + 9, sync_run 1!):
    T^(4*l + 1) D^m -> T^s' D^m' with s' + 8 = l + 3 + 96 * 2^b, b odd, b >= m + 3, m' >= g s' 1. *)
Lemma epoch_odd_retry : forall l m,
  1 <= l ->
  exists b s' m',
    sync_run 1 (lD^^m *> lT^^(4 * l + 1) *> const S0 {{D}}> const S0)
               (lD^^m' *> lT^^s' *> const S0 {{D}}> const S0) /\
    Nat.Odd b /\
    m + 3 <= b /\
    s' = l + 96 * 2 ^ b - 5 /\
    s' + 8 = l + 3 + 96 * 2 ^ b /\
    g s' 1 <= m'.
Proof.
  intros l m Hl.
  destruct (epoch_odd_to_face (2 * l) m ltac:(lia)) as [b [Hface [Hb_odd Hb_ge]]].
  replace (2 * (2 * l) + 1) with (4 * l + 1) in Hface by lia.
  assert (Hpow_b : 8 <= 2 ^ b).
  { change 8 with (2 ^ 3). apply Nat.pow_le_mono_r; lia. }
  set (mu := 96 * 2 ^ b - 7).
  assert (Hmu : 1 <= mu) by (unfold mu; lia).
  set (M := S mu).
  assert (HM : M = 96 * 2 ^ b - 6) by (unfold M, mu; lia).
  set (n1 := g M 1).
  assert (Hn1 : 1 <= n1) by (unfold n1; pose proof (g_gt M 1 ltac:(lia)); lia).
  destruct (norm_U_pow l (M + 1) n1 (const S0) ltac:(lia) Hn1) as [m' [Hnorm [_ Hm'_ge]]].
  set (s' := l + 96 * 2 ^ b - 5).
  assert (Hs'_eq : M + 1 + l = s') by (unfold s'; lia).
  exists b, s', m'.
  repeat split; try assumption; try lia.
  - eapply sync_trans0; [exact Hface |].
    eapply sync_trans0_r; [apply selector_even_retry |].
    change (lD *> lT^^(S (96 * 2 ^ b - 7)) *> lD *> lT *> lU^^l *> const S0 {{D}}> const S0)
      with (lD^^1 *> lT^^M *> lD *> (lT *> lU^^l *> const S0) {{D}}> const S0).
    eapply sync_trans0; [apply (interior_g M ltac:(lia)) |].
    replace (lT^^M *> lT *> lU^^l *> const S0) with (lT^^(M + 1) *> lU^^l *> const S0)
      by (rewrite lpow_add, Str_app_assoc; reflexivity).
    rewrite <- Hs'_eq. exact Hnorm.
  - rewrite <- Hs'_eq. apply Hm'_ge. exact Hl.
Qed.

(** ODD HALT LAW (s = 4*l + 3 >= 7, i.e. l >= 1, q = s + 8 = 4*l + 11, sync_run 0!):
    T^(4*l + 3) D^m -> c_halt_cfg l (96 * 2^b - 6), halted in tm & tm_plus, ones N > s. *)
Lemma pow2_gt_id : forall n, n < 2 ^ n.
Proof.
  induction n as [| n IH]; [simpl; lia |].
  rewrite Nat.pow_succ_r'.
  assert (1 <= 2 ^ n) by (apply Nat.neq_0_lt_0; apply Nat.pow_nonzero; lia). lia.
Qed.

Lemma epoch_odd_halt : forall l m,
  1 <= l ->
  exists c N,
    sync_run 0 (lD^^m *> lT^^(4 * l + 3) *> const S0 {{D}}> const S0) c /\
    halted tm c /\
    halted tm_plus c /\
    ones c N /\
    4 * l + 3 < N /\
    m < N.
Proof.
  intros l m Hl.
  destruct (epoch_odd_to_face (2 * l + 1) m ltac:(lia)) as [b [Hface [_ Hb_ge]]].
  replace (2 * (2 * l + 1) + 1) with (4 * l + 3) in Hface by lia.
  pose proof (pow2_gt_id b) as Hpow_b.
  assert (Hpow_b8 : 8 <= 2 ^ b).
  { change 8 with (2 ^ 3). apply Nat.pow_le_mono_r; lia. }
  exists (c_halt_cfg l (S (96 * 2 ^ b - 7))), (3 + 5 * l + S (96 * 2 ^ b - 7)).
  split; [eapply sync_trans0; [exact Hface | apply selector_odd_halt] |].
  split; [apply c_halt_halted_tm |].
  split; [apply c_halt_halted_tm_plus |].
  split; [apply ones_c_halt |].
  split; lia.
Qed.

(* ============================================================================ *)
(* 10. Fast-Growing Hierarchy & Knuth Arrows (Identical to BB10_n1_fgh.v)       *)
(* ============================================================================ *)

Fixpoint fgh (k n : nat) : nat :=
  match k with
  | 0 => S n
  | S k' => Nat.iter n (fgh k') n
  end.

Definition f_omega (n : nat) : nat := fgh n n.

Definition f_omega1 (n : nat) : nat := Nat.iter n f_omega n.

Fixpoint arrow (k a b : nat) : nat :=
  match k with
  | 0 => a * b
  | S k' => Nat.iter b (arrow k' a) 1
  end.

Lemma iter_nat : forall n (f : nat -> nat) x, Nat.iter n f x = iter n f x.
Proof. induction n; intros; simpl; [reflexivity | rewrite IHn; reflexivity]. Qed.

Lemma fgh_0 : forall n, fgh 0 n = S n.
Proof. reflexivity. Qed.

Lemma fgh_S : forall k n, fgh (S k) n = iter n (fgh k) n.
Proof. intros. simpl. apply iter_nat. Qed.

Lemma f_omega1_iter : forall n, f_omega1 n = iter n f_omega n.
Proof. intros. unfold f_omega1. apply iter_nat. Qed.

Lemma arrow_0 : forall a b, arrow 0 a b = a * b.
Proof. reflexivity. Qed.

Lemma arrow_S0 : forall k a, arrow (S k) a 0 = 1.
Proof. reflexivity. Qed.

Lemma arrow_SS : forall k a b, arrow (S k) a (S b) = arrow k a (arrow (S k) a b).
Proof. reflexivity. Qed.

Lemma arrow_S_iter : forall k a b, arrow (S k) a b = iter b (arrow k a) 1.
Proof. intros. simpl. apply iter_nat. Qed.

Opaque fgh arrow.

Lemma arrow_add : forall k a b, arrow (S k) 2 (a + b) = iter a (arrow k 2) (arrow (S k) 2 b).
Proof. induction a; intros; cbn [Nat.add iter]; [reflexivity | rewrite arrow_SS, IHa; reflexivity]. Qed.

Lemma arrow_1_pow : forall n, arrow 1 2 n = 2 ^ n.
Proof. induction n; [rewrite arrow_S0; reflexivity | rewrite arrow_SS, arrow_0, IHn, Nat.pow_succ_r'; lia]. Qed.

Lemma arrow_one : forall k, arrow k 2 1 = 2.
Proof. induction k; [rewrite arrow_0; lia | rewrite arrow_SS, arrow_S0, IHk; reflexivity]. Qed.

Lemma arrow_two : forall k, arrow k 2 2 = 4.
Proof.
  induction k; [rewrite arrow_0; lia |].
  rewrite arrow_SS, arrow_one.
  destruct k; [rewrite arrow_0; lia | rewrite IHk; reflexivity].
Qed.

Lemma arrow_three : forall k, arrow (S k) 2 3 = arrow k 2 4.
Proof. intros. rewrite arrow_SS, arrow_two. reflexivity. Qed.

Lemma arrow_props : forall k,
  (forall x, 1 <= x -> x < arrow k 2 x) /\
  (forall x y, x <= y -> arrow k 2 x <= arrow k 2 y).
Proof.
  induction k as [| k [IHgt IHmono]].
  - split.
    + intros x Hx. rewrite arrow_0. lia.
    + intros x y Hxy. rewrite (arrow_0 2 x), (arrow_0 2 y). lia.
  - assert (Hpos : forall x, 1 <= arrow (S k) 2 x).
    { induction x as [| x IHx]; [rewrite arrow_S0; lia |].
      rewrite arrow_SS. pose proof (IHgt (arrow (S k) 2 x) IHx). lia. }
    assert (Hstep : forall x, arrow (S k) 2 x < arrow (S k) 2 (S x)).
    { intros x. rewrite arrow_SS. apply IHgt. apply Hpos. }
    split.
    + intros x Hx. induction Hx.
      * rewrite arrow_one. lia.
      * pose proof (Hstep m). lia.
    + intros x y Hxy. induction Hxy; [lia |].
      pose proof (Hstep m). lia.
Qed.

Lemma arrow_gt : forall k x, 1 <= x -> x < arrow k 2 x.
Proof. intros k. apply (proj1 (arrow_props k)). Qed.

Lemma arrow_ge : forall k x, x <= arrow k 2 x.
Proof.
  intros k [| x]; [lia | pose proof (arrow_gt k (S x) ltac:(lia)); lia].
Qed.

Lemma arrow_mono : forall k x y, x <= y -> arrow k 2 x <= arrow k 2 y.
Proof. intros k. apply (proj2 (arrow_props k)). Qed.

Lemma arrow_strict : forall k x y, x < y -> arrow k 2 x < arrow k 2 y.
Proof.
  intros k x y Hxy.
  destruct k as [| k].
  - rewrite (arrow_0 2 x), (arrow_0 2 y). lia.
  - assert (Hpos : 1 <= arrow (S k) 2 x) by (destruct x; [rewrite arrow_S0; lia | pose proof (arrow_gt (S k) (S x) ltac:(lia)); lia]).
    pose proof (arrow_gt k (arrow (S k) 2 x) Hpos) as H1.
    rewrite <- arrow_SS in H1.
    pose proof (arrow_mono (S k) (S x) y ltac:(lia)) as H2.
    lia.
Qed.

Lemma arrow_lvl : forall k x, 2 <= x -> arrow k 2 x <= arrow (S k) 2 x.
Proof.
  intros k x Hx. induction x as [| x IH]; [lia |].
  destruct (Nat.eq_dec x 1) as [-> | Hx1].
  - rewrite arrow_two, arrow_two. lia.
  - rewrite arrow_SS. specialize (IH ltac:(lia)).
    pose proof (arrow_gt k x ltac:(lia)).
    pose proof (arrow_mono k (S x) (arrow k 2 x) ltac:(lia)).
    pose proof (arrow_mono k (arrow k 2 x) (arrow (S k) 2 x) IH).
    lia.
Qed.

Lemma arrow_lvl_le : forall k K x, k <= K -> 2 <= x -> arrow k 2 x <= arrow K 2 x.
Proof.
  intros k K x HkK Hx. induction HkK; [lia |].
  pose proof (arrow_lvl m x Hx). lia.
Qed.

Lemma fgh_ge : forall k n, n <= fgh k n.
Proof.
  induction k; intros n; [rewrite fgh_0; lia |].
  rewrite fgh_S. apply iter_ge. exact IHk.
Qed.

Lemma fgh_gt : forall k n, 1 <= n -> n < fgh k n.
Proof.
  induction k as [| k IH]; intros n Hn; [rewrite fgh_0; lia |].
  rewrite fgh_S.
  pose proof (iter_mono_n (fgh k) (fgh_ge k) 1 n n Hn) as H1.
  cbn [iter] in H1. pose proof (IH n Hn). lia.
Qed.

Lemma fgh_mono_n : forall k x y, x <= y -> fgh k x <= fgh k y.
Proof.
  induction k as [| k IH]; intros x y Hxy; [rewrite (fgh_0 x), (fgh_0 y); lia |].
  rewrite (fgh_S k x), (fgh_S k y).
  pose proof (iter_mono_x (fgh k) IH x x y Hxy).
  pose proof (iter_mono_n (fgh k) (fgh_ge k) x y y Hxy). lia.
Qed.

Lemma fgh_lvl1 : forall k n, 1 <= n -> fgh k n <= fgh (S k) n.
Proof.
  intros k n Hn. rewrite fgh_S.
  pose proof (iter_mono_n (fgh k) (fgh_ge k) 1 n n Hn) as H1. cbn [iter] in H1. lia.
Qed.

Lemma fgh_lvl : forall k K n, k <= K -> 1 <= n -> fgh k n <= fgh K n.
Proof. intros k K n HkK Hn. induction HkK; [lia |]. pose proof (fgh_lvl1 m n Hn). lia. Qed.

Lemma fgh1 : forall n, fgh 1 n = 2 * n.
Proof.
  intros n. rewrite fgh_S.
  assert (Hiter : forall j x, iter j (fgh 0) x = j + x).
  { induction j; intros; simpl; [lia | rewrite IHj, fgh_0; lia]. }
  rewrite Hiter. lia.
Qed.

Lemma fgh2 : forall n, fgh 2 n = 2 ^ n * n.
Proof.
  intros n. rewrite fgh_S.
  assert (Hiter : forall j x, iter j (fgh 1) x = 2 ^ j * x).
  { induction j; intros; cbn [iter]; [simpl; lia | rewrite IHj, fgh1, Nat.pow_succ_r'; lia]. }
  apply Hiter.
Qed.

Lemma f_omega_ge : forall n, n <= f_omega n.
Proof. intros. apply fgh_ge. Qed.

Lemma f_omega_gt : forall n, 1 <= n -> n < f_omega n.
Proof. intros. apply fgh_gt; assumption. Qed.

Lemma fo_mono : forall x y, x <= y -> f_omega x <= f_omega y.
Proof.
  intros x y Hxy. unfold f_omega. destruct y as [| y'].
  - assert (x = 0) by lia. subst. lia.
  - pose proof (fgh_mono_n x x (S y') Hxy).
    pose proof (fgh_lvl x (S y') (S y') Hxy ltac:(lia)). lia.
Qed.

Lemma fo_dbl : forall y, 1 <= y -> 2 * f_omega y <= f_omega (S y).
Proof.
  intros y Hy. unfold f_omega. rewrite fgh_S.
  pose proof (iter_mono_n (fgh y) (fgh_ge y) 2 (S y) (S y) ltac:(lia)) as H1.
  change (iter 2 (fgh y) (S y)) with (fgh y (fgh y (S y))) in H1.
  pose proof (fgh_mono_n y y (S y) ltac:(lia)) as H2.
  pose proof (fgh_ge y (S y)) as H3.
  pose proof (fgh_lvl 1 y (fgh y (S y)) Hy ltac:(lia)) as H4. rewrite fgh1 in H4.
  lia.
Qed.

Lemma iterfo_mono : forall a b y z, a <= b -> y <= z -> iter a f_omega y <= iter b f_omega z.
Proof.
  intros a b y z Hab Hyz.
  pose proof (iter_mono_x f_omega fo_mono a y z Hyz).
  pose proof (iter_mono_n f_omega f_omega_ge a b z Hab). lia.
Qed.

Lemma f_omega1_mono : forall a b, a <= b -> f_omega1 a <= f_omega1 b.
Proof. intros. rewrite (f_omega1_iter a), (f_omega1_iter b). apply iterfo_mono; assumption. Qed.

Lemma f_omega1_strict : forall a b, 1 <= a -> a < b -> f_omega1 a < f_omega1 b.
Proof.
  intros a b Ha Hab.
  rewrite (f_omega1_iter a), (f_omega1_iter b).
  pose proof (iterfo_mono a a a b (le_n a) ltac:(lia)) as H1.
  replace b with ((b - S a) + S a) at 1 by lia.
  rewrite iter_add.
  pose proof (iter_ge f_omega f_omega_ge (b - S a) (iter (S a) f_omega b)) as H2.
  change (iter (S a) f_omega b) with (f_omega (iter a f_omega b)) in *.
  pose proof (iter_ge f_omega f_omega_ge a b) as H3.
  pose proof (f_omega_gt (iter a f_omega b) ltac:(lia)) as H4.
  lia.
Qed.

(** Upper bound on arrow by fgh (from BB10_n1_fgh.v): arrow k 2 n <= fgh (S k) n *)
Lemma fgh_arrow_ge : forall k n, 1 <= n -> arrow k 2 n <= fgh (S k) n.
Proof.
  induction k as [| k IH]; intros n Hn.
  - rewrite fgh1, arrow_0. lia.
  - rewrite fgh_S, arrow_S_iter.
    assert (Hj : forall j, iter j (arrow k 2) n <= iter j (fgh (S k)) n).
    { induction j as [| j IHj]; [simpl; lia |]. cbn [iter].
      pose proof (iter_ge (fgh (S k)) (fgh_ge (S k)) j n).
      pose proof (arrow_mono k _ _ IHj).
      pose proof (IH (iter j (fgh (S k)) n) ltac:(lia)). lia. }
    specialize (Hj n).
    pose proof (iter_mono_x (arrow k 2) (arrow_mono k) n 1 n Hn). lia.
Qed.

(** Native lower sandwich: arrow (j - 2) 2 (x + j + 2) < g j x for j >= 3 *)
Lemma native_lower_sandwich : forall j x,
  3 <= j -> arrow (j - 2) 2 (x + j + 2) < g j x.
Proof.
  intros j. induction j as [| j IH]; intros x Hj; [lia |].
  destruct (Nat.eq_dec j 2) as [-> | Hj3].
  - change (3 - 2) with 1. rewrite arrow_1_pow, g_3.
    replace (x + 3 + 2) with (x + 5) by lia.
    rewrite Nat.pow_add_r. change (2 ^ 5) with 32.
    assert (Hpow : 1 <= 2 ^ x) by (apply Nat.neq_0_lt_0; apply Nat.pow_nonzero; lia).
    lia.
  - assert (Hj_ge3 : 3 <= j) by lia.
    destruct j as [| [| [| j'']]]; [lia | lia | lia |].
    replace (S (S (S (S j''))) - 2) with (S (S j'')) by lia.
    replace (S (S (S j'')) - 2) with (S j'') in IH by lia.
    rewrite g_SS.
    replace (x + S (S (S (S j'')))) with ((x + S (S (S j''))) + 1) by lia.
    rewrite iter_add.
    cbn [iter].
    assert (Hstep : forall k y z, y < z -> iter k (arrow (S j'') 2) y < iter k (g (S (S (S j'')))) z).
    { induction k as [| k IHk]; intros y z Hyz; [simpl; lia |].
      cbn [iter].
      specialize (IHk y z Hyz).
      pose proof (IH (iter k (g (S (S (S j'')))) z) Hj_ge3) as Hg.
      pose proof (arrow_mono (S j'') (iter k (arrow (S j'') 2) y) (iter k (g (S (S (S j'')))) z + S (S (S j'')) + 2) ltac:(lia)).
      lia. }
    assert (Hbase : arrow (S (S j'')) 2 3 < g (S (S (S j''))) 1).
    { rewrite arrow_three.
      pose proof (IH 1 Hj_ge3) as H1.
      pose proof (arrow_mono (S j'') 4 (1 + S (S (S j'')) + 2) ltac:(lia)) as H2.
      lia. }
    pose proof (Hstep (x + S (S (S j''))) (arrow (S (S j'')) 2 3) (g (S (S (S j''))) 1) Hbase) as Hfin.
    rewrite <- arrow_add in Hfin.
    replace (x + S (S (S j'')) + 1 + 2) with (x + S (S (S j'')) + 3) by lia.
    exact Hfin.
Qed.

(** Lemma 1: 3 * fgh k n < arrow (k - 1) 2 (3 * n) for k >= 2, n >= 2 *)
Lemma three_fgh_lt_arrow : forall k n,
  2 <= k -> 2 <= n -> 3 * fgh k n < arrow (k - 1) 2 (3 * n).
Proof.
  intros k. induction k as [| k IH]; intros n Hk Hn; [lia |].
  destruct (Nat.eq_dec k 1) as [-> | Hk2].
  - change (2 - 1) with 1. rewrite fgh2, arrow_1_pow.
    assert (H4 : 3 * n < 2 ^ (2 * n)).
    { clear Hk. induction Hn.
      - change (2 ^ (2 * 2)) with 16. lia.
      - replace (2 * S m) with (S (S (2 * m))) by lia.
        rewrite !Nat.pow_succ_r'. lia. }
    replace (3 * n) with (2 * n + n) by lia.
    rewrite Nat.pow_add_r.
    assert (Hpow : 1 <= 2 ^ n) by (apply Nat.neq_0_lt_0; apply Nat.pow_nonzero; lia).
    nia.
  - assert (Hk_ge2 : 2 <= k) by lia.
    replace (S k - 1) with k by lia.
    rewrite fgh_S.
    assert (Hj : forall j, 3 * iter j (fgh k) n <= iter j (arrow (k - 1) 2) (3 * n)).
    { induction j as [| j IHj]; [simpl; lia |].
      cbn [iter].
      pose proof (iter_ge (fgh k) (fgh_ge k) j n) as Hge.
      pose proof (IH (iter j (fgh k) n) Hk_ge2 ltac:(lia)) as H1.
      pose proof (arrow_mono (k - 1) (3 * iter j (fgh k) n) (iter j (arrow (k - 1) 2) (3 * n)) IHj) as H2.
      lia. }
    assert (Hj_strict : forall j, 1 <= j -> 3 * iter j (fgh k) n < iter j (arrow (k - 1) 2) (3 * n)).
    { intros [| j] Hj1; [lia |].
      cbn [iter].
      pose proof (iter_ge (fgh k) (fgh_ge k) j n) as Hge.
      pose proof (IH (iter j (fgh k) n) Hk_ge2 ltac:(lia)) as H1.
      pose proof (arrow_mono (k - 1) (3 * iter j (fgh k) n) (iter j (arrow (k - 1) 2) (3 * n)) (Hj j)) as H2.
      lia. }
    specialize (Hj_strict n ltac:(lia)).
    assert (Hbase : 3 * n <= arrow k 2 (2 * n)).
    { assert (H4 : 3 * n < 2 ^ (2 * n)).
      { clear IH Hk Hk2 Hk_ge2 Hj Hj_strict. induction Hn.
        - change (2 ^ (2 * 2)) with 16. lia.
        - replace (2 * S m) with (S (S (2 * m))) by lia.
          rewrite !Nat.pow_succ_r'. lia. }
      rewrite <- arrow_1_pow in H4.
      pose proof (arrow_lvl_le 1 k (2 * n) ltac:(lia) ltac:(lia)). lia. }
    pose proof (iter_mono_x (arrow (k - 1) 2) (arrow_mono (k - 1)) n (3 * n) (arrow k 2 (2 * n)) Hbase) as H2.
    replace (arrow k 2 (2 * n)) with (arrow (S (k - 1)) 2 (2 * n)) in H2 by (f_equal; lia).
    rewrite <- arrow_add in H2.
    replace (S (k - 1)) with k in H2 by lia.
    replace (n + 2 * n) with (3 * n) in H2 by lia.
    lia.
Qed.

(** Lemma 2: f_omega (s - 2) < g s 1 for all s >= 5! *)
Lemma f_omega_lt_g : forall s,
  5 <= s -> f_omega (s - 2) < g s 1.
Proof.
  intros s Hs.
  set (n := s - 2).
  assert (Hn : 3 <= n) by (unfold n; lia).
  pose proof (native_lower_sandwich s 1 ltac:(lia)) as Hsand.
  fold n in Hsand.
  replace (1 + s + 2) with (S (n + 4)) in Hsand by (unfold n; lia).
  replace (arrow n 2 (S (n + 4))) with (arrow (S (n - 1)) 2 (S (n + 4))) in Hsand by (f_equal; lia).
  rewrite arrow_SS in Hsand.
  replace (S (n - 1)) with n in Hsand by lia.
  assert (H3n : 3 * n <= arrow n 2 (n + 4)).
  { assert (Hpow : 3 * n <= 2 ^ (n + 4)).
    { clear Hsand. induction Hn.
      - change (2 ^ (3 + 4)) with 128. lia.
      - replace (S m + 4) with (S (m + 4)) by lia.
        rewrite Nat.pow_succ_r'. lia. }
    rewrite <- arrow_1_pow in Hpow.
    pose proof (arrow_lvl_le 1 n (n + 4) ltac:(lia) ltac:(lia)). lia. }
  pose proof (arrow_mono (n - 1) (3 * n) (arrow n 2 (n + 4)) H3n) as H1.
  pose proof (three_fgh_lt_arrow n n ltac:(lia) ltac:(lia)) as H2.
  unfold f_omega. lia.
Qed.

Lemma n65540_bounds : 6 <= 65540 /\ 65540 < 2 ^ 17.
Proof.
  split.
  - apply Nat.leb_le. vm_compute. reflexivity.
  - apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.

(** Numeric lower bound on g 4 1 without computing 2^65540! *)
Lemma g_4_1_gt_pow : 2 ^ 65540 < g 4 1.
Proof.
  destruct n65540_bounds as [_ Hval].
  assert (Hg3_1 : g 3 1 = 91) by (rewrite g_3; change (2 ^ 1) with 2; lia).
  assert (Hg3_pow : forall x, 2 ^ x < g 3 x).
  { intros x. rewrite g_3.
    assert (H1 : 1 <= 2 ^ x) by (apply Nat.neq_0_lt_0; apply Nat.pow_nonzero; lia). lia. }
  assert (H2 : 65540 < g 3 91).
  { pose proof (Hg3_pow 91).
    assert (H17 : 2 ^ 17 <= 2 ^ 91) by (apply Nat.pow_le_mono_r; lia). lia. }
  assert (H3 : 2 ^ 65540 < g 3 (g 3 91)).
  { pose proof (Hg3_pow (g 3 91)).
    pose proof (Nat.pow_le_mono_r 2 65540 (g 3 91) ltac:(lia) ltac:(lia)). lia. }
  rewrite g_SS.
  change (1 + 4) with 5.
  cbn [iter].
  rewrite Hg3_1.
  pose proof (g_gt 3 (g 3 (g 3 91)) ltac:(lia)) as H4.
  pose proof (g_gt 3 (g 3 (g 3 (g 3 91))) ltac:(lia)) as H5.
  lia.
Qed.

(** Compare with the n1 upper bound [f_omega1 (6 * arrow 37 2 3)]. *)
Lemma n1_upper_lt_f_omega_44 : 6 * arrow 37 2 3 < f_omega 44.
Proof.
  pose proof (arrow_mono 37 3 41 ltac:(lia)) as H1.
  pose proof (fgh_arrow_ge 37 41 ltac:(lia)) as H2.
  pose proof (fgh_lvl 38 41 41 ltac:(lia) ltac:(lia)) as H3.
  change (fgh 41 41) with (f_omega 41) in H3.
  pose proof (fo_dbl 41 ltac:(lia)) as D1.
  pose proof (fo_dbl 42 ltac:(lia)) as D2.
  pose proof (fo_dbl 43 ltac:(lia)) as D3.
  pose proof (f_omega_gt 41 ltac:(lia)) as G41.
  lia.
Qed.

Lemma f_omega_44_lt_half : f_omega 44 < f_omega (2 ^ 65540) / 2.
Proof.
  destruct n65540_bounds as [H6le _].
  assert (H46 : 46 <= 2 ^ 65540).
  { assert (H6 : 2 ^ 6 <= 2 ^ 65540) by (apply Nat.pow_le_mono_r; lia).
    change (2 ^ 6) with 64 in H6. lia. }
  pose proof (fo_dbl 44 ltac:(lia)) as D1.
  pose proof (fo_dbl 45 ltac:(lia)) as D2.
  pose proof (fo_mono 46 (2 ^ 65540) H46) as M1.
  pose proof (f_omega_gt 44 ltac:(lia)) as G44.
  assert (Hdiv : 2 * f_omega 44 + 2 <= f_omega (2 ^ 65540)) by lia.
  pose proof (Nat.div_mod_eq (f_omega (2 ^ 65540)) 2).
  pose proof (Nat.mod_upper_bound (f_omega (2 ^ 65540)) 2 ltac:(lia)).
  lia.
Qed.

Lemma n1_fgh_chain :
  f_omega1 (6 * arrow 37 2 3) < f_omega1 (f_omega 44) /\
  f_omega1 (f_omega 44) < f_omega1 (f_omega (2 ^ 65540) / 2).
Proof.
  pose proof n1_upper_lt_f_omega_44 as H1.
  pose proof f_omega_44_lt_half as H2.
  pose proof (arrow_gt 37 3 ltac:(lia)) as H3.
  pose proof (f_omega_gt 44 ltac:(lia)) as H4.
  split; apply f_omega1_strict; lia.
Qed.

(* ============================================================================ *)
(* 11. Exact 3-Stage 2-Adic Parity Chain & Physical Halt                        *)
(* ============================================================================ *)

Lemma g_gt_r : forall r, 3 <= r -> r + 3 < g r 1.
Proof.
  intros r Hr.
  pose proof (native_lower_sandwich r 1 Hr) as H1.
  pose proof (arrow_gt (r - 2) (1 + r + 2) ltac:(lia)) as H2.
  lia.
Qed.

Lemma pow2_gt_lin : forall n, 4 <= n -> n + 8 < 2 ^ n.
Proof.
  intros n Hn. induction Hn.
  - change (2 ^ 4) with 16. lia.
  - rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma pow2_pos : forall n, 1 <= 2 ^ n.
Proof. intros n. apply Nat.neq_0_lt_0, Nat.pow_nonzero. lia. Qed.

(** Stage 1 loop: t1 odd retries on
      s + 8 = 1 + 3 * 2^(2*i) + 3 * 2^(2*i + J) + C * 2^(2*i + J + 3)
    with J >= 3, C >= 1, m >= g s 1.
    Outputs s_end + 8 = 4 + 3 * 2^J + C_end * 2^(J + 3), sync_run i, and iter i f_omega (s - 2) <= s_end - 2. *)
Lemma stage1_loop : forall i J C s m,
  3 <= J -> 1 <= C ->
  s + 8 = 1 + 3 * 2 ^ (2 * i) + 3 * 2 ^ (2 * i + J) + C * 2 ^ (2 * i + J + 3) ->
  g s 1 <= m ->
  exists C' s' m',
    sync_run i (lD^^m *> lT^^s *> const S0 {{D}}> const S0)
               (lD^^m' *> lT^^s' *> const S0 {{D}}> const S0) /\
    1 <= C' /\
    s' + 8 = 4 + 3 * 2 ^ J + C' * 2 ^ (J + 3) /\
    g s' 1 <= m' /\
    iter i f_omega (s - 2) <= s' - 2.
Proof.
  induction i as [| i IH]; intros J C s m HJ HC Hq Hm.
  - exists C, s, m.
    replace (2 * 0) with 0 in Hq by lia.
    replace (0 + J) with J in Hq by lia.
    change (2 ^ 0) with 1 in Hq.
    repeat split; try assumption; try lia; [sfinish | simpl; lia].
  - set (l := 3 * 2 ^ (2 * i) + 3 * 2 ^ (2 * i + J) + C * 2 ^ (2 * i + J + 3) - 2).
    assert (Hp1 : 1 <= 2 ^ (2 * i)) by apply pow2_pos.
    assert (Hp2 : 1 <= 2 ^ (2 * i + J)) by apply pow2_pos.
    assert (Hp3 : 1 <= 2 ^ (2 * i + J + 3)) by apply pow2_pos.
    assert (Hl : 1 <= l) by (unfold l; lia).
    assert (Hs_eq : s = 4 * l + 1).
    { unfold l.
      replace (2 * S i) with (2 + 2 * i) in Hq by lia.
      replace (2 + 2 * i + J) with (2 + (2 * i + J)) in Hq by lia.
      replace (2 + (2 * i + J) + 3) with (2 + (2 * i + J + 3)) in Hq by lia.
      rewrite (Nat.pow_add_r 2 2 (2 * i)),
              (Nat.pow_add_r 2 2 (2 * i + J)),
              (Nat.pow_add_r 2 2 (2 * i + J + 3)) in Hq.
      change (2 ^ 2) with 4 in Hq. lia. }
    assert (Hs5 : 5 <= s) by lia.
    destruct (epoch_odd_retry l m Hl) as [b [s1 [m1 [Hstep [_ [Hb_ge [_ [Hq1 Hm1]]]]]]]].
    rewrite <- Hs_eq in Hstep.
    assert (Hexp : 2 * i + J + 3 <= b + 5).
    { pose proof (g_gt_r s ltac:(lia)) as Hgs.
      pose proof (pow2_gt_lin (2 * S i + J + 3) ltac:(lia)) as Hlin.
      assert (Hle : 2 ^ (2 * S i + J + 3) <= C * 2 ^ (2 * S i + J + 3))
        by (rewrite <- (Nat.mul_1_l (2 ^ (2 * S i + J + 3))) at 1; apply Nat.mul_le_mono_r; exact HC).
      lia. }
    set (C1 := C + 3 * 2 ^ (b + 5 - (2 * i + J + 3))).
    assert (HC1 : 1 <= C1) by (unfold C1; lia).
    assert (Hq1_form : s1 + 8 = 1 + 3 * 2 ^ (2 * i) + 3 * 2 ^ (2 * i + J) + C1 * 2 ^ (2 * i + J + 3)).
    { unfold C1, l in *.
      assert (H96 : 96 * 2 ^ b = 3 * 2 ^ (b + 5))
        by (rewrite Nat.pow_add_r; change (2 ^ 5) with 32; lia).
      rewrite H96 in Hq1.
      replace (b + 5) with ((b + 5 - (2 * i + J + 3)) + (2 * i + J + 3)) in Hq1 by lia.
      rewrite (Nat.pow_add_r 2 (b + 5 - (2 * i + J + 3)) (2 * i + J + 3)) in Hq1.
      rewrite Nat.mul_add_distr_r, <- Nat.mul_assoc. lia. }
    assert (Hs1_fo : f_omega (s - 2) <= s1 - 2).
    { pose proof (f_omega_lt_g s Hs5) as Hfo.
      pose proof (pow2_gt_id b) as Hpb.
      lia. }
    destruct (IH J C1 s1 m1 HJ HC1 Hq1_form Hm1) as [C' [s' [m' [Hrest [HC' [Hq' [Hm' Hfo']]]]]]].
    exists C', s', m'. repeat split; try assumption.
    + replace (S i) with (1 + i) by lia.
      eapply sync_trans; [exact Hstep | exact Hrest].
    + rewrite iter_S'.
      pose proof (iterfo_mono i i (f_omega (s - 2)) (s1 - 2) (le_n i) Hs1_fo). lia.
Qed.

(** Stage 2: 2 native even epochs from
      s + 8 = 4 + 3 * 2^J + C * 2^(J + 3)  (J = 2*t3 + 3 >= 3, C >= 1)
    to
      s'' + 8 = 1 + 3 * 2^(2*t3 + 1) + C2 * 2^(2*t3 + 4), sync_run 0! *)
Lemma stage2_evens : forall t3 C s m,
  1 <= C ->
  s + 8 = 4 + 3 * 2 ^ (2 * t3 + 3) + C * 2 ^ (2 * t3 + 6) ->
  g s 1 <= m ->
  exists C2 s2 m2,
    sync_run 0 (lD^^m *> lT^^s *> const S0 {{D}}> const S0)
               (lD^^m2 *> lT^^s2 *> const S0 {{D}}> const S0) /\
    1 <= C2 /\
    s2 + 8 = 1 + 3 * 2 ^ (2 * t3 + 1) + C2 * 2 ^ (2 * t3 + 4) /\
    g s2 1 <= m2 /\
    iter 2 f_omega (s - 2) <= s2 - 2.
Proof.
  intros t3 C s m HC Hq Hm.
  assert (Hp1 : 1 <= 2 ^ (2 * t3 + 2)) by apply pow2_pos.
  assert (Hp2 : 1 <= 2 ^ (2 * t3 + 5)) by apply pow2_pos.
  (* Even #1 *)
  set (k1 := 3 * 2 ^ (2 * t3 + 2) + C * 2 ^ (2 * t3 + 5) - 2).
  assert (Hk1 : 3 <= k1) by (unfold k1; assert (4 <= 2 ^ (2 * t3 + 2)) by (change 4 with (2 ^ 2); apply Nat.pow_le_mono_r; lia); lia).
  assert (Hs_eq : s = 2 * k1).
  { unfold k1.
    replace (2 * t3 + 3) with (S (2 * t3 + 2)) in Hq by lia.
    replace (2 * t3 + 6) with (S (2 * t3 + 5)) in Hq by lia.
    rewrite (Nat.pow_succ_r' 2 (2 * t3 + 2)), (Nat.pow_succ_r' 2 (2 * t3 + 5)) in Hq. lia. }
  assert (Hm_pos : 1 <= m) by (pose proof (g_gt s 1 ltac:(lia)); lia).
  destruct (epoch_even k1 m Hk1 Hm_pos) as [a1 [s1 [m1 [Hstep1 [_ [Ha1_ge [_ [Hq1 Hm1]]]]]]]].
  rewrite <- Hs_eq in Hstep1.
  assert (Hexp1 : 2 * t3 + 5 <= a1 + 1).
  { pose proof (g_gt_r s ltac:(lia)).
    pose proof (pow2_gt_lin (2 * t3 + 6) ltac:(lia)).
    assert (2 ^ (2 * t3 + 6) <= C * 2 ^ (2 * t3 + 6))
      by (rewrite <- (Nat.mul_1_l (2 ^ (2 * t3 + 6))) at 1; apply Nat.mul_le_mono_r; exact HC). lia. }
  set (C1 := C + 3 * 2 ^ (a1 + 1 - (2 * t3 + 5))).
  assert (HC1 : 1 <= C1) by (unfold C1; lia).
  assert (Hq1_form : s1 + 8 = 2 + 3 * 2 ^ (2 * t3 + 2) + C1 * 2 ^ (2 * t3 + 5)).
  { unfold C1, k1 in *.
    assert (H6 : 6 * 2 ^ a1 = 3 * 2 ^ (a1 + 1))
      by (rewrite Nat.pow_add_r; change (2 ^ 1) with 2; lia).
    rewrite H6 in Hq1.
    replace (a1 + 1) with ((a1 + 1 - (2 * t3 + 5)) + (2 * t3 + 5)) in Hq1 by lia.
    rewrite (Nat.pow_add_r 2 (a1 + 1 - (2 * t3 + 5)) (2 * t3 + 5)) in Hq1.
    rewrite Nat.mul_add_distr_r, <- Nat.mul_assoc. lia. }
  assert (Hs1_fo : f_omega (s - 2) <= s1 - 2).
  { pose proof (f_omega_lt_g s ltac:(lia)).
    pose proof (pow2_gt_id a1) as Hpa.
    lia. }
  (* Even #2 *)
  assert (Hp3 : 1 <= 2 ^ (2 * t3 + 1)) by apply pow2_pos.
  assert (Hp4 : 1 <= 2 ^ (2 * t3 + 4)) by apply pow2_pos.
  set (k2 := 3 * 2 ^ (2 * t3 + 1) + C1 * 2 ^ (2 * t3 + 4) - 3).
  assert (Hk2 : 3 <= k2).
  { unfold k2.
    assert (2 <= 2 ^ (2 * t3 + 1)) by (pose proof (Nat.pow_le_mono_r 2 1 (2 * t3 + 1) ltac:(lia) ltac:(lia)); cbn [Nat.pow] in *; lia).
    assert (16 <= 2 ^ (2 * t3 + 4)) by (change 16 with (2 ^ 4); apply Nat.pow_le_mono_r; lia).
    lia. }
  assert (Hs1_eq : s1 = 2 * k2).
  { unfold k2.
    replace (2 * t3 + 2) with (S (2 * t3 + 1)) in Hq1_form by lia.
    replace (2 * t3 + 5) with (S (2 * t3 + 4)) in Hq1_form by lia.
    rewrite (Nat.pow_succ_r' 2 (2 * t3 + 1)), (Nat.pow_succ_r' 2 (2 * t3 + 4)) in Hq1_form. lia. }
  assert (Hm1_pos : 1 <= m1) by (pose proof (g_gt s1 1 ltac:(lia)); lia).
  destruct (epoch_even k2 m1 Hk2 Hm1_pos) as [a2 [s2 [m2 [Hstep2 [_ [Ha2_ge [_ [Hq2 Hm2]]]]]]]].
  rewrite <- Hs1_eq in Hstep2.
  assert (Hexp2 : 2 * t3 + 4 <= a2 + 1).
  { pose proof (g_gt_r s1 ltac:(lia)).
    pose proof (pow2_gt_lin (2 * t3 + 5) ltac:(lia)).
    assert (2 ^ (2 * t3 + 5) <= C1 * 2 ^ (2 * t3 + 5))
      by (rewrite <- (Nat.mul_1_l (2 ^ (2 * t3 + 5))) at 1; apply Nat.mul_le_mono_r; exact HC1). lia. }
  set (C2 := C1 + 3 * 2 ^ (a2 + 1 - (2 * t3 + 4))).
  assert (HC2 : 1 <= C2) by (unfold C2; lia).
  assert (Hq2_form : s2 + 8 = 1 + 3 * 2 ^ (2 * t3 + 1) + C2 * 2 ^ (2 * t3 + 4)).
  { unfold C2, k2 in *.
    assert (H6 : 6 * 2 ^ a2 = 3 * 2 ^ (a2 + 1))
      by (rewrite Nat.pow_add_r; change (2 ^ 1) with 2; lia).
    rewrite H6 in Hq2.
    replace (a2 + 1) with ((a2 + 1 - (2 * t3 + 4)) + (2 * t3 + 4)) in Hq2 by lia.
    rewrite (Nat.pow_add_r 2 (a2 + 1 - (2 * t3 + 4)) (2 * t3 + 4)) in Hq2.
    rewrite Nat.mul_add_distr_r, <- Nat.mul_assoc. lia. }
  assert (Hs2_fo : f_omega (s1 - 2) <= s2 - 2).
  { pose proof (f_omega_lt_g s1 ltac:(lia)).
    pose proof (pow2_gt_id a2) as Hpa.
    lia. }
  exists C2, s2, m2. repeat split; try assumption.
  - eapply sync_trans0; [exact Hstep1 | exact Hstep2].
  - cbn [iter]. pose proof (fo_mono (f_omega (s - 2)) (s1 - 2) Hs1_fo). lia.
Qed.

(** Stage 3 loop: t3 odd retries on
      s + 8 = 1 + 3 * 2^(2*i + 1) + C * 2^(2*i + 4)  (C >= 1)
    ending at i = 0 with s_final + 8 = 7 + 16 * C = 4 * (4*C - 1) + 11 -> PHYSICAL HALT! *)
Lemma stage3_loop_halt : forall i C s m,
  1 <= C ->
  s + 8 = 1 + 3 * 2 ^ (2 * i + 1) + C * 2 ^ (2 * i + 4) ->
  g s 1 <= m ->
  exists c N,
    sync_run i (lD^^m *> lT^^s *> const S0 {{D}}> const S0) c /\
    halted tm c /\
    halted tm_plus c /\
    ones c N /\
    iter i f_omega (s - 2) < N.
Proof.
  induction i as [| i IH]; intros C s m HC Hq Hm.
  - replace (2 * 0 + 1) with 1 in Hq by lia.
    replace (2 * 0 + 4) with 4 in Hq by lia.
    change (2 ^ 1) with 2 in Hq. change (2 ^ 4) with 16 in Hq.
    set (l := 4 * C - 1).
    assert (Hl : 1 <= l) by (unfold l; lia).
    assert (Hs_eq : s = 4 * l + 3) by (unfold l; lia).
    destruct (epoch_odd_halt l m Hl) as [c [N [Hhalt [Htm [Htmp [Hones [HN1 _]]]]]]].
    rewrite <- Hs_eq in Hhalt.
    exists c, N. repeat split; try assumption.
    cbn [iter]. lia.
  - assert (Hp1 : 1 <= 2 ^ (2 * i + 1)) by apply pow2_pos.
    assert (Hp2 : 1 <= 2 ^ (2 * i + 4)) by apply pow2_pos.
    set (l := 3 * 2 ^ (2 * i + 1) + C * 2 ^ (2 * i + 4) - 2).
    assert (Hl : 1 <= l) by (unfold l; lia).
    assert (Hs_eq : s = 4 * l + 1).
    { unfold l.
      replace (2 * S i + 1) with (2 + (2 * i + 1)) in Hq by lia.
      replace (2 * S i + 4) with (2 + (2 * i + 4)) in Hq by lia.
      rewrite (Nat.pow_add_r 2 2 (2 * i + 1)), (Nat.pow_add_r 2 2 (2 * i + 4)) in Hq.
      change (2 ^ 2) with 4 in Hq. lia. }
    assert (Hs5 : 5 <= s) by lia.
    destruct (epoch_odd_retry l m Hl) as [b [s1 [m1 [Hstep [_ [Hb_ge [_ [Hq1 Hm1]]]]]]]].
    rewrite <- Hs_eq in Hstep.
    assert (Hexp : 2 * i + 4 <= b + 5).
    { pose proof (g_gt_r s ltac:(lia)).
      pose proof (pow2_gt_lin (2 * S i + 4) ltac:(lia)).
      assert (2 ^ (2 * S i + 4) <= C * 2 ^ (2 * S i + 4))
        by (rewrite <- (Nat.mul_1_l (2 ^ (2 * S i + 4))) at 1; apply Nat.mul_le_mono_r; exact HC). lia. }
    set (C1 := C + 3 * 2 ^ (b + 5 - (2 * i + 4))).
    assert (HC1 : 1 <= C1) by (unfold C1; lia).
    assert (Hq1_form : s1 + 8 = 1 + 3 * 2 ^ (2 * i + 1) + C1 * 2 ^ (2 * i + 4)).
    { unfold C1, l in *.
      assert (H96 : 96 * 2 ^ b = 3 * 2 ^ (b + 5))
        by (rewrite Nat.pow_add_r; change (2 ^ 5) with 32; lia).
      rewrite H96 in Hq1.
      replace (b + 5) with ((b + 5 - (2 * i + 4)) + (2 * i + 4)) in Hq1 by lia.
      rewrite (Nat.pow_add_r 2 (b + 5 - (2 * i + 4)) (2 * i + 4)) in Hq1.
      rewrite Nat.mul_add_distr_r, <- Nat.mul_assoc. lia. }
    assert (Hs1_fo : f_omega (s - 2) <= s1 - 2).
    { pose proof (f_omega_lt_g s Hs5).
      pose proof (pow2_gt_id b) as Hpb.
      lia. }
    destruct (IH C1 s1 m1 HC1 Hq1_form Hm1) as [c [N [Hrest [Htm [Htmp [Hones Hfo]]]]]].
    exists c, N. repeat split; try assumption.
    + replace (S i) with (1 + i) by lia.
      eapply sync_trans; [exact Hstep | exact Hrest].
    + rewrite iter_S'.
      pose proof (iterfo_mono i i (f_omega (s - 2)) (s1 - 2) (le_n i) Hs1_fo). lia.
Qed.

(* ============================================================================ *)
(* 12. Master Execution Theorem & Public Main Theorems                          *)
(* ============================================================================ *)

Theorem master_synchronized_run :
  exists c n N a0,
    c0 -[ tm ]->> n / c /\
    c0 -[ tm_plus ]->> (n + 2 * (a0 + 1)) / c /\
    halted tm c /\
    halted tm_plus c /\
    ones c N /\
    f_omega (2 ^ 65540) < a0 /\
    f_omega1 (f_omega (2 ^ 65540) / 2) < N.
Proof.
  (* Step 0: Literal blank boot (124 steps in tm, 128 in tm_plus, d = 1) -> T D T^4 D -> T^5 D^(g 4 1) *)
  assert (Hboot_norm : sync_run 1 c0 (lD^^(g 4 1) *> lT^^5 *> const S0 {{D}}> const S0)).
  { eapply sync_trans0_r; [exact boot_sync |].
    change (lD *> lT^^4 *> lD *> lT *> const S0 {{D}}> const S0)
      with (lD^^1 *> lT^^4 *> lD *> (lT *> const S0) {{D}}> const S0).
    eapply sync_trans0; [apply (interior_g 4 ltac:(lia)) |].
    rewrite lpow_shift'. sfinish. }
  (* Step 1: Odd retry #0 at s0 = 5 = 4*1 + 1 (d += 1) *)
  destruct (epoch_odd_retry 1 (g 4 1) ltac:(lia)) as [b0 [s1 [m1 [Hret0 [Hb0_odd [Hb0_ge [Hs1_def [Hq1 Hm1]]]]]]]].
  change (4 * 1 + 1) with 5 in Hret0.
  pose proof g_4_1_gt_pow as Hg41.
  assert (Hb0_big : 2 ^ 65540 + 3 < b0) by lia.
  pose proof (pow2_gt_id b0) as Hpow_b0.
  assert (Hs1_big : 2 ^ 65540 + 2 < s1) by lia.
  assert (Hs1_even : exists k1, 3 <= k1 /\ s1 = 2 * k1).
  { assert (H96 : 96 * 2 ^ b0 = 2 * (48 * 2 ^ b0)) by lia.
    exists (48 * 2 ^ b0 - 2). split; [lia | lia]. }
  destruct Hs1_even as [k1 [Hk1 Hs1_k1]].
  (* Step 2: First native even epoch -> a0 (odd, > f_omega (2^65540)) *)
  assert (Hm1_pos : 1 <= m1) by (pose proof (g_gt s1 1 ltac:(lia)); lia).
  destruct (epoch_even k1 m1 Hk1 Hm1_pos) as [a0 [s2 [m2 [Hev1 [Ha0_odd [Ha0_ge [Hs2_def [Hq2 Hm2]]]]]]]].
  rewrite <- Hs1_k1 in Hev1.
  assert (Ha0_fo : f_omega (2 ^ 65540) < a0).
  { pose proof (f_omega_lt_g s1 ltac:(lia)) as Hfo1.
    pose proof (fo_mono (2 ^ 65540) (s1 - 2) ltac:(lia)) as Hfo2.
    lia. }
  assert (Ha0_gt_b0 : b0 + 16 < a0).
  { pose proof (g_gt_r s1 ltac:(lia)). lia. }
  (* Check q2 = 2 + 3 * 2^(b0 + 4) + 6 * 2^a0 *)
  assert (Hq2_val : s2 + 8 = 2 + 3 * 2 ^ (b0 + 4) + 3 * 2 ^ (a0 + 1)).
  { assert (H96 : 96 * 2 ^ b0 = 6 * 2 ^ (b0 + 4))
      by (rewrite Nat.pow_add_r; change (2 ^ 4) with 16; lia).
    assert (H6a : 6 * 2 ^ a0 = 3 * 2 ^ (a0 + 1))
      by (rewrite Nat.pow_add_r; change (2 ^ 1) with 2; lia).
    lia. }
  (* Step 3: Second native even epoch -> Q = q3 *)
  set (k2 := 3 * 2 ^ (b0 + 3) + 3 * 2 ^ a0 - 3).
  assert (Hk2 : 3 <= k2).
  { unfold k2.
    assert (16 <= 2 ^ (b0 + 3)) by (change 16 with (2 ^ 4); apply Nat.pow_le_mono_r; lia).
    assert (16 <= 2 ^ a0) by (change 16 with (2 ^ 4); apply Nat.pow_le_mono_r; lia).
    lia. }
  assert (Hs2_k2 : s2 = 2 * k2).
  { unfold k2.
    replace (b0 + 4) with (S (b0 + 3)) in Hq2_val by lia.
    replace (a0 + 1) with (S a0) in Hq2_val by lia.
    rewrite (Nat.pow_succ_r' 2 (b0 + 3)), (Nat.pow_succ_r' 2 a0) in Hq2_val. lia. }
  assert (Hm2_pos : 1 <= m2) by (pose proof (g_gt s2 1 ltac:(lia)); lia).
  destruct (epoch_even k2 m2 Hk2 Hm2_pos) as [a1 [s3 [m3 [Hev2 [_ [Ha1_ge [_ [Hq3 Hm3]]]]]]]].
  rewrite <- Hs2_k2 in Hev2.
  assert (Ha1_gt_a0 : a0 + 4 <= a1 + 1).
  { pose proof (g_gt_r s2 ltac:(lia)).
    pose proof (pow2_gt_lin (a0 + 1) ltac:(lia)). lia. }
  (* Parameterize L = b0 + 3 = 2 * t1 (even), J = a0 - L = 2 * t3 + 3 (odd) *)
  destruct Hb0_odd as [ub Hb0_eq].
  destruct Ha0_odd as [ua Ha0_eq].
  set (t1 := ub + 2).
  set (t3 := ua - ub - 3).
  assert (HL_eq : b0 + 3 = 2 * t1) by (unfold t1; lia).
  assert (HJ_eq : a0 = 2 * t1 + (2 * t3 + 3)) by (unfold t1, t3; lia).
  set (J := 2 * t3 + 3).
  assert (HJ3 : 3 <= J) by (unfold J; lia).
  set (C0 := 3 * 2 ^ (a1 + 1 - (2 * t1 + J + 3))).
  assert (HC0 : 1 <= C0) by (unfold C0; pose proof (pow2_pos (a1 + 1 - (2 * t1 + J + 3))); lia).
  assert (Hq3_form : s3 + 8 = 1 + 3 * 2 ^ (2 * t1) + 3 * 2 ^ (2 * t1 + J) + C0 * 2 ^ (2 * t1 + J + 3)).
  { unfold C0, k2 in *.
    assert (H6a1 : 6 * 2 ^ a1 = 3 * 2 ^ (a1 + 1))
      by (rewrite Nat.pow_add_r; change (2 ^ 1) with 2; lia).
    rewrite H6a1 in Hq3.
    replace (a1 + 1) with ((a1 + 1 - (2 * t1 + J + 3)) + (2 * t1 + J + 3)) in Hq3 by (unfold J; lia).
    rewrite (Nat.pow_add_r 2 (a1 + 1 - (2 * t1 + J + 3)) (2 * t1 + J + 3)) in Hq3.
    change (a0 = 2 * t1 + J) in HJ_eq.
    rewrite HL_eq, HJ_eq in Hq3 at 1. rewrite Nat.mul_assoc in Hq3.
    pose proof (pow2_pos (2 * t1)). lia. }
  (* Step 4: Stage 1 (t1 odd retries) *)
  destruct (stage1_loop t1 J C0 s3 m3 HJ3 HC0 Hq3_form Hm3)
    as [C1 [s4 [m4 [Hst1 [HC1 [Hq4 [Hm4 Hfo1]]]]]]].
  (* Step 5: Stage 2 (2 native evens) *)
  unfold J in Hq4.
  replace (2 * t3 + 3 + 3) with (2 * t3 + 6) in Hq4 by lia.
  destruct (stage2_evens t3 C1 s4 m4 HC1 Hq4 Hm4)
    as [C2 [s5 [m5 [Hst2 [HC2 [Hq5 [Hm5 Hfo2]]]]]]].
  (* Step 6: Stage 3 (t3 odd retries -> physical J0 = 1RZ halt!) *)
  destruct (stage3_loop_halt t3 C2 s5 m5 HC2 Hq5 Hm5)
    as [c [N [Hst3 [Htm [Htmp [Hones Hfo3]]]]]].
  (* Combine total synchronized run: d = 1 + 1 + t1 + 0 + t3 = (a0 + 1) / 2, 4 * d = 2 * (a0 + 1)! *)
  assert (Hsync_all : sync_run (1 + 1 + t1 + t3) c0 c).
  { replace (1 + 1 + t1 + t3) with (((1 + 1) + t1) + t3) by lia.
    eapply sync_trans; [| exact Hst3].
    eapply sync_trans0_r; [| exact Hst2].
    eapply sync_trans; [| exact Hst1].
    eapply sync_trans0_r; [| exact Hev2].
    eapply sync_trans0_r; [| exact Hev1].
    eapply sync_trans; [exact Hboot_norm | exact Hret0]. }
  destruct Hsync_all as [n [Hrun_tm Hrun_tmp]].
  assert (H4d : 4 * (1 + 1 + t1 + t3) = 2 * (a0 + 1)) by (unfold t1, t3; lia).
  rewrite H4d in Hrun_tmp.
  (* Combine FGH lower bound: R = t1 + 2 + t3 = (a0 + 1) / 2 >= f_omega (2^65540) / 2 *)
  set (R := t1 + 2 + t3).
  assert (HR_eq : 2 * R = a0 + 1) by (unfold R, t1, t3; lia).
  assert (HR_ge : f_omega (2 ^ 65540) / 2 <= R).
  { apply Nat.div_le_upper_bound; [discriminate |].
    rewrite HR_eq. clear - Ha0_fo. lia. }
  assert (Hs3_ge_R : R <= s3 - 2).
  { pose proof (pow2_gt_id a0) as H2a.
    unfold J in Hq3_form.
    replace (2 * t1 + (2 * t3 + 3)) with a0 in Hq3_form by lia.
    lia. }
  assert (Hfo_all : f_omega1 R < N).
  { rewrite f_omega1_iter.
    (* Decompose the iteration count, not the initial value R. *)
    assert (Hcount : R = (t3 + 2) + t1) by (unfold R; lia).
    rewrite Hcount at 1. rewrite (iter_add (t3 + 2) t1), (iter_add t3 2).
    eapply Nat.le_lt_trans; [|exact Hfo3].
    apply iterfo_mono; [reflexivity |]. eapply Nat.le_trans; [|exact Hfo2].
    apply iterfo_mono; [reflexivity |]. eapply Nat.le_trans; [|exact Hfo1].
    apply iterfo_mono; [reflexivity | exact Hs3_ge_R]. }
  pose proof (f_omega1_mono (f_omega (2 ^ 65540) / 2) R HR_ge) as Hfin_fgh.
  exists c, n, N, a0.
  exact (conj Hrun_tm (conj Hrun_tmp (conj Htm (conj Htmp (conj Hones
    (conj Ha0_fo (Nat.le_lt_trans _ _ _ Hfin_fgh Hfo_all))))))).
Qed.

Theorem ten_parity_halts : halts tm c0.
Proof.
  destruct master_synchronized_run as [c [n [N [a0 [Htm [_ [Hh _]]]]]]].
  exists n, c. split; assumption.
Qed.

Theorem ten_parity_step_plus_halts : halts tm_plus c0.
Proof.
  destruct master_synchronized_run as [c [n [N [a0 [_ [Htmp [_ [Hh _]]]]]]]].
  exists (n + 2 * (a0 + 1)), c. split; assumption.
Qed.

Theorem ten_parity_fgh_lower :
  exists c N,
    c0 -[ tm ]->* c /\
    halted tm c /\
    ones c N /\
    f_omega1 (f_omega (2 ^ 65540) / 2) < N.
Proof.
  destruct master_synchronized_run as [c [n [N [a0 [Htm [_ [Hh [_ [Hones [_ Hlt]]]]]]]]]].
  exists c, N. exact (conj (multistep_evstep _ _ _ _ Htm) (conj Hh (conj Hones Hlt))).
Qed.

Theorem ten_parity_beats_n1_fgh :
  exists c N,
    c0 -[ tm ]->* c /\
    halted tm c /\
    ones c N /\
    f_omega1 (6 * arrow 37 2 3) < f_omega1 (f_omega 44) /\
    f_omega1 (f_omega 44) < f_omega1 (f_omega (2 ^ 65540) / 2) /\
    f_omega1 (f_omega (2 ^ 65540) / 2) < N.
Proof.
  destruct ten_parity_fgh_lower as [c [N [Hev [Hh [Hones Hlt]]]]].
  destruct n1_fgh_chain as [H1 H2].
  exists c, N. exact (conj Hev (conj Hh (conj Hones (conj H1 (conj H2 Hlt))))).
Qed.

Theorem ten_parity_beats_n1_score :
  forall N_n1,
    N_n1 < f_omega1 (6 * arrow 37 2 3) ->
    exists c N,
      c0 -[ tm ]->* c /\
      halted tm c /\
      ones c N /\
      N_n1 + 1 < N + 1.
Proof.
  intros N_n1 Hn1.
  destruct ten_parity_beats_n1_fgh as [c [N [Hev [Hh [Hones [H1 [H2 H3]]]]]]].
  exists c, N. refine (conj Hev (conj Hh (conj Hones _))).
  apply Nat.add_lt_mono_r. exact (Nat.lt_trans _ _ _ Hn1
    (Nat.lt_trans _ _ _ H1 (Nat.lt_trans _ _ _ H2 H3))).
Qed.

Theorem ten_parity_step_plus_bisim :
  exists c n N a0,
    c0 -[ tm ]->> n / c /\
    c0 -[ tm_plus ]->> (n + 2 * (a0 + 1)) / c /\
    halted tm c /\
    halted tm_plus c /\
    ones c N /\
    f_omega (2 ^ 65540) < a0 /\
    f_omega1 (f_omega (2 ^ 65540) / 2) < N.
Proof.
  exact master_synchronized_run.
Qed.

Theorem ten_parity_step_plus_strict :
  forall n1 c1 n2 c2,
    c0 -[ tm ]->> n1 / c1 -> halted tm c1 ->
    c0 -[ tm_plus ]->> n2 / c2 -> halted tm_plus c2 ->
    c1 = c2 /\ n1 < n2.
Proof.
  intros n1 c1 n2 c2 H1 Hh1 H2 Hh2.
  destruct master_synchronized_run as [c [n [N [a0 [Hm1 [Hm2 [Hh [Hhp _]]]]]]]].
  destruct (multistep_halted_unique tm n1 n c0 c1 c H1 Hh1 Hm1 Hh) as [Eqn1 Eqc1].
  destruct (multistep_halted_unique tm_plus n2 (n + 2 * (a0 + 1)) c0 c2 c H2 Hh2 Hm2 Hhp) as [Eqn2 Eqc2].
  split; [congruence | lia].
Qed.

(* ============================================================================ *)
(* 13. Axiom Audit (Every Theorem Must Print "Closed under the global context") *)
(* ============================================================================ *)

Print Assumptions ten_parity_halts.
Print Assumptions ten_parity_step_plus_halts.
Print Assumptions ten_parity_fgh_lower.
Print Assumptions ten_parity_beats_n1_fgh.
Print Assumptions ten_parity_beats_n1_score.
Print Assumptions ten_parity_step_plus_bisim.
Print Assumptions ten_parity_step_plus_strict.
