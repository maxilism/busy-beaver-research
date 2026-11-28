(* Copyright 2026 maxilism
   SPDX-License-Identifier: CC-BY-4.0 *)

(** Configuration counting in the pinned M8 / BusyCoq stream semantics. *)
From Coq Require Import List Lia PeanoNat.
From M8 Require Import Individual82 Tm8.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition advance (t : TM) (c : Q * ctape) : Q * ctape :=
  let '(q, (l,s,r)) := c in
  match t (q,s) with
  | Some (b,L,q') => (q', (List.tl l, List.hd S0 l, b :: r))
  | Some (b,R,q') => (q', (b :: l, List.hd S0 r, List.tl r))
  | None => c
  end.

Lemma lift_advance t c y : step t (lift c) y -> y = lift (advance t c).
Proof.
  destruct c as [q [[l s] r]]. intro Hs.
  inversion Hs; subst; unfold advance;
    match goal with H : t _ = _ |- _ => rewrite H end;
    destruct l, r; reflexivity.
Qed.

Fixpoint orbit (t : TM) (c : Q * ctape) (i : nat) : Q * ctape :=
  match i with O => c | S j => advance t (orbit t c j) end.

Lemma remaining t c k z (run : multistep t k (lift c) z) :
  forall i, i <= k -> multistep t (k-i) (lift (orbit t c i)) z.
Proof.
  induction i as [|i IH]; intro Hle.
  - now rewrite Nat.sub_0_r.
  - specialize (IH ltac:(lia)).
    replace (k-i) with (S (k-S i)) in IH by lia.
    inversion IH as [|? ? mid ? Hstep Hrun]; subst.
    cbn [orbit]. rewrite <- (lift_advance _ _ _ Hstep). exact Hrun.
Qed.

Lemma terminal_orbit t c k z (run : multistep t k (lift c) z) :
  lift (orbit t c k) = z.
Proof.
  pose proof (remaining t c k z run k ltac:(lia)) as H.
  rewrite Nat.sub_diag in H. now inversion H.
Qed.

(** Equal configurations would give two different remaining times to the first
    missing instruction, contradicting determinism of [multistep]. *)
Lemma orbit_distinct t c k z (run : multistep t k (lift c) z) (stop : halted t z) :
  forall i j, i <= k -> j <= k ->
    lift (orbit t c i) = lift (orbit t c j) -> i = j.
Proof.
  intros i j Hi Hj eq.
  pose proof (remaining t c k z run i Hi) as Ri.
  pose proof (remaining t c k z run j Hj) as Rj.
  rewrite eq in Ri.
  assert (Hi' : halts_in t (lift (orbit t c j)) (k-i)) by (exists z; auto).
  assert (Hj' : halts_in t (lift (orbit t c j)) (k-j)) by (exists z; auto).
  pose proof (within_halt _ _ _ _ _ Hi' Rj).
  pose proof (within_halt _ _ _ _ _ Hj' Ri). lia.
Qed.

Definition width (c : Q * ctape) : nat :=
  let '(_, (l,_,r)) := c in length l + 1 + length r.

(** The untrimmed finite representation gains one cell on a first visit past
    an endpoint and otherwise retains its width. *)
Lemma width_advance t c : width c <= width (advance t c).
Proof.
  destruct c as [q [[l s] r]]; unfold advance.
  destruct (t (q,s)) as [[[b []] q']|]; destruct l, r; cbn; lia.
Qed.

Lemma widths t c i j : i <= j -> width (orbit t c i) <= width (orbit t c j).
Proof. induction 1; [reflexivity|]. cbn [orbit]. eapply Nat.le_trans; eauto using width_advance. Qed.

Definition canonical (w : list Sym) : Prop := last w S1 = S1.
Lemma canonical_cons b w : canonical w -> b = S1 \/ w <> [] -> canonical (b::w).
Proof. destruct w; cbn [canonical last]; intuition congruence. Qed.
Lemma canonical_tl w : canonical w -> canonical (List.tl w).
Proof. destruct w as [|a [|b w]]; unfold canonical; simpl; auto. Qed.

(** G always needs a nonempty left stack. A can start on blank. C and E are
    entered from the right. These are all states that can write zero. *)
Definition ingress (q : Q) (s : Sym) (l r : list Sym) : Prop :=
  match q with
  | G => l <> []
  | A => s = S0 \/ l <> []
  | C | E => r <> []
  | _ => True
  end.
Definition good (c : Q * ctape) : Prop :=
  let '(q,(l,s,r)) := c in canonical l /\ canonical r /\ ingress q s l r.

Lemma good_advance c : good c -> good (advance tm8 c).
Proof.
  destruct c as [q [[l s] r]].
  destruct q, s; cbn [good advance Defs.tm8 ingress];
    intros [Cl [Cr Hdir]];
    repeat split; try assumption; try exact I; try discriminate;
    try (right; discriminate); try (now apply canonical_tl);
    apply canonical_cons; intuition congruence.
Qed.

Lemma good_orbit i : good (orbit tm8 starting i).
Proof. induction i; [repeat split; now left|apply good_advance; assumption]. Qed.

Lemma canonical_nonempty_count a w : canonical (a::w) -> 0 < count1 (a::w).
Proof.
  revert a. induction w as [| b w IH]; intros a H.
  - change (a = S1) in H. subst. cbn. lia.
  - change (canonical (b::w)) in H. specialize (IH b H).
    change (0 < sym_val a + count1 (b::w)). lia.
Qed.

Lemma lift_side_word xs : lift_side xs = xs *> const S0.
Proof.
  induction xs as [|a xs IH]; [reflexivity|].
  change (Streams.Cons a (lift_side xs) = Streams.Cons a (xs *> const S0)).
  now rewrite IH.
Qed.

Lemma canonical_shortest xs ys : canonical xs -> lift_side xs = ys *> const S0 ->
  length xs <= length ys.
Proof.
  revert ys. induction xs as [|a xs IH]; intros ys Hcan Heq; [cbn; lia|].
  destruct ys as [|b ys].
  - change (lift_side (a::xs) = const S0) in Heq.
    rewrite lift_side_word in Heq.
    pose proof (Tm8.zeros_count8 _ (eq_sym Heq)).
    pose proof (canonical_nonempty_count _ _ Hcan). lia.
  - cbn [lift_side Str_app] in Heq. injection Heq as Hab Et.
    specialize (IH ys (canonical_tl _ Hcan) Et). cbn; lia.
Qed.

Fixpoint words (n : nat) : list (list Sym) :=
  match n with O => [[]] | S k => List.map (cons S0) (words k) ++ List.map (cons S1) (words k) end.

Lemma words_length n : length (words n) = 2^n.
Proof.
  induction n; [reflexivity|]. cbn [words]. rewrite length_app, !length_map.
  change (length (words n) + length (words n) = 2 ^ S n).
  rewrite IHn. cbn; lia.
Qed.
Lemma in_words w : In w (words (length w)).
Proof.
  induction w as [|s w IH]; [now left|].
  cbn [length words]. apply in_or_app. destruct s; [left|right]; now apply in_map.
Qed.

Definition pairmap {X Y Z} (f : X -> Y -> Z) (xs : list X) (ys : list Y) :=
  flat_map (fun x => List.map (f x) ys) xs.
Lemma pairmap_length {X Y Z} (f : X -> Y -> Z) xs ys :
  length (pairmap f xs ys) = length xs * length ys.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  change (length (List.map (f x) ys ++ pairmap f xs ys) = S (length xs) * length ys).
  now rewrite length_app, length_map, IH.
Qed.
Lemma in_pairmap {X Y Z} (f : X -> Y -> Z) xs ys x y :
  In x xs -> In y ys -> In (f x y) (pairmap f xs ys).
Proof. intros Hx Hy. apply in_flat_map. exists x. split; [exact Hx|now apply in_map]. Qed.

Definition decode (q : Q) (iw : nat * list Sym) : Q * tape :=
  let '(i,w) := iw in
  let rest := skipn i w in
  (q, (firstn i w *> const S0, List.hd S0 rest, List.tl rest *> const S0)).
Definition box (m : nat) :=
  pairmap decode all_qs (pairmap pair (seq 0 m) (words m)).
Lemma box_length m : length (box m) = 8*m*2^m.
Proof.
  unfold box. rewrite !pairmap_length, length_seq, words_length.
  change (8*(m*2^m) = 8*m*2^m). apply Nat.mul_assoc.
Qed.

Lemma blank_padding n : repeat S0 n *> const S0 = const S0.
Proof.
  induction n; [reflexivity|].
  change (Streams.Cons S0 (repeat S0 n *> const S0) = const S0).
  rewrite IHn. symmetry. apply const_unfold.
Qed.

Lemma in_box c m : width c <= m -> In (lift c) (box m).
Proof.
  destruct c as [q [[l s] r]]. cbn [width]. intro Hlen.
  set (r' := r ++ repeat S0 (m - (length l+1+length r))).
  set (w := l ++ s :: r').
  assert (lenw : length w = m) by (unfold w, r'; rewrite !length_app; cbn [length];
    rewrite length_app, repeat_length; lia).
  assert (splitw : firstn (length l) w = l /\ skipn (length l) w = s::r').
  { unfold w. rewrite firstn_app, skipn_app, firstn_all, skipn_all, Nat.sub_diag.
    cbn. now rewrite app_nil_r. }
  assert (unpad : r' *> const S0 = lift_side r).
  { unfold r'. rewrite Str_app_assoc, blank_padding. symmetry. apply lift_side_word. }
  assert (enc : decode q (length l,w) = lift (q,(l,s,r))).
  { unfold decode. rewrite (proj1 splitw), (proj2 splitw).
    cbn [List.tl List.hd lift lift_tape]. rewrite unpad, <- (lift_side_word l). reflexivity. }
  change (In (lift (q,(l,s,r))) (box m)). rewrite <- enc. unfold box.
  apply in_pairmap; [apply all_qs_spec|]. apply in_pairmap.
  - apply in_seq. lia.
  - rewrite <- lenw. apply in_words.
Qed.

(** Count the configurations from the starting state through the undefined
    slot. The terminal transition of an explicit-halt completion costs one
    further tick, so its time equals the S k counted here. *)
Theorem stream_count t c k z m (run : multistep t k (lift c) z) (stop : halted t z)
    (bound : forall i, i <= k -> width (orbit t c i) <= m) : S k <= 8*m*2^m.
Proof.
  set (f := fun i => lift (orbit t c i)).
  set (visited := List.map f (seq 0 (S k))).
  assert (size : length visited = S k) by (unfold visited; now rewrite length_map, length_seq).
  assert (unique : NoDup visited).
  { apply (proj2 (NoDup_nth visited (f 0))).
    intros i j Hi Hj eq. rewrite size in Hi,Hj.
    unfold visited in eq. rewrite !map_nth, !seq_nth in eq by lia.
    apply (orbit_distinct t c k z run stop i j); try lia. exact eq. }
  assert (sub : incl visited (box m)).
  { intros x Hx. apply in_map_iff in Hx. destruct Hx as [i [<- Hi]].
    apply in_seq in Hi. apply in_box, bound. lia. }
  pose proof (NoDup_incl_length unique sub) as count.
  now rewrite size, box_length in count.
Qed.

(** The public density witness supplies these two padded streams, possibly
    with redundant trailing blanks. Canonical sides at the same halt are
    shortest among all such witnesses. *)
Theorem m8_stream_count k q l s r
    (run : multistep tm8 k c0 (q,(l *> const S0, s, r *> const S0)))
    (stop : halted tm8 (q,(l *> const S0, s, r *> const S0))) :
    S k <= 8*(length l+1+length r)*2^(length l+1+length r).
Proof.
  set (z := (q, (l *> const S0, s, r *> const S0))) in *.
  change (multistep tm8 k (lift starting) z) in run.
  apply (stream_count tm8 starting k z _ run stop).
  intros i Hi. eapply Nat.le_trans; [apply widths; exact Hi|].
  pose proof (good_orbit k) as Hgood.
  pose proof (terminal_orbit _ _ _ _ run) as Hend.
  destruct (orbit tm8 starting k) as [q' [[l' s'] r']].
  cbn [good] in Hgood. destruct Hgood as [Hl [Hr _]].
  unfold z in Hend. cbn [lift lift_tape] in Hend.
  injection Hend as Eq El Es Er.
  pose proof (canonical_shortest _ _ Hl El).
  pose proof (canonical_shortest _ _ Hr Er). cbn [width]. lia.
Qed.

Theorem m8_stream_budget k q l s r N
    (run : multistep tm8 k c0 (q,(l *> const S0, s, r *> const S0)))
    (stop : halted tm8 (q,(l *> const S0, s, r *> const S0)))
    (dense : length l+1+length r <= 2*N) :
    S k <= 16*N*2^(2*N).
Proof.
  eapply Nat.le_trans; [exact (m8_stream_count _ _ _ _ _ run stop)|].
  apply Nat.mul_le_mono; [lia|]. apply Nat.pow_le_mono_r; lia.
Qed.

Print Assumptions stream_count.
Print Assumptions m8_stream_budget.
