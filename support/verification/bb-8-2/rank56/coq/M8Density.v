(* Copyright 2026 maxilism
   SPDX-License-Identifier: CC-BY-4.0 *)

(** An actual H1 endpoint of M8, with the exact C04 score and a bounded
    finite tape representation. The head is included in both counts. *)
From Coq Require Import Lia List.
From BB8 Require Import Individual92.
From M8 Require Tm8 Sim.
From Fgh Require Uniq Exact.
From Density Require C04Density.
Import ListNotations.
Set Default Goal Selector "!".

(** A relabeling preserves equality of blank-padded finite words, even when
    the two witnesses have different amounts of blank padding. The proof
    works directly with stream equality in BusyCoq's tape type. *)
Section Relabel.
  Context {A B : Type} (f : A -> B) (blank : A).

  Lemma relabel_blank : forall w, w *> const blank = const blank ->
    List.map f w *> const (f blank) = const (f blank).
  Proof.
    induction w as [|a w IH]; intro E; [reflexivity |].
    pose proof (f_equal (@Streams.hd A) E) as Ha.
    pose proof (f_equal (@Streams.tl A) E) as Ht.
    change (a = blank) in Ha. change (w *> const blank = const blank) in Ht.
    subst a. cbn [List.map Str_app]. rewrite (IH Ht). symmetry. apply const_unfold.
  Qed.

  Lemma relabel_side : forall u v, u *> const blank = v *> const blank ->
    List.map f u *> const (f blank) = List.map f v *> const (f blank).
  Proof.
    induction u as [|a u IH]; intros v E.
    - symmetry. apply relabel_blank. symmetry. exact E.
    - destruct v as [|b v].
      + apply relabel_blank. exact E.
      + cbn [Str_app] in E. injection E as Hab Et. subst b.
        cbn [List.map Str_app]. rewrite (IH _ Et). reflexivity.
  Qed.
End Relabel.

Definition from9 (s : BB92.sym) : BB82.sym :=
  match s with BB92.S0 => BB82.S0 | BB92.S1 => BB82.S1 end.

Lemma from9_roundtrip : forall w, List.map from9 (List.map Sim.symmap w) = w.
Proof. induction w as [|[|] w IH]; cbn; congruence. Qed.

Lemma from9_count : forall w, Tm8.count1 (List.map from9 w) = K31_Abs.count1 w.
Proof.
  induction w as [|[|] w IH]; cbn [List.map Tm8.count1 K31_Abs.count1]; try rewrite IH; reflexivity.
Qed.

Lemma side_from9 : forall u v,
  List.map Sim.symmap u *> const BB92.S0 = v *> const BB92.S0 ->
  u *> const BB82.S0 = List.map from9 v *> const BB82.S0.
Proof.
  intros u v E. pose proof (relabel_side from9 BB92.S0 _ _ E) as E'.
  rewrite from9_roundtrip in E'. exact E'.
Qed.

Definition bounded8 (c : Sim.cfg8) (N : nat) : Prop :=
  exists Lw Rw : list BB82.sym,
    c = (BB82.H, (Lw *> const BB82.S0, BB82.S1, Rw *> const BB82.S0)) /\
    N = Tm8.count1 Lw + 1 + Tm8.count1 Rw /\
    length Lw + 1 + length Rw <= 2 * N.

Lemma related_bounded : forall c8 c9 N,
  Sim.Rel c8 c9 -> C04Density.bounded9 c9 N -> bounded8 c8 N.
Proof.
  intros c8 c9 N [q [u [s [v [E8 E9]]]]] [Lw [Rw [EW [EN ELen]]]].
  rewrite E9 in EW. injection EW as Eq EL Es ER.
  exists (List.map from9 Lw), (List.map from9 Rw). split.
  - rewrite E8, (side_from9 _ _ EL), (side_from9 _ _ ER).
    destruct q, s; cbn in Eq, Es; congruence.
  - rewrite !length_map, !from9_count. split; assumption.
Qed.

(** The pinned simulation relates reachable halted configurations. Determinism
    identifies its C04 endpoint with the bounded C04 endpoint. *)
Theorem m8_terminal_word : exists c,
  Sim.T8.evstep Tm8.tm8 Sim.T8.c0 c /\
  Sim.T8.halted Tm8.tm8 c /\ bounded8 c Exact.sigma_c04.
Proof.
  destruct C04Density.c04_terminal_word as [c9 [Hr9 [Hh9 Hd]]].
  destruct Sim.m8_reach as [c8 [c9' [Hr8 [Hh8 [Rel [Hr9' Hh9']]]]]].
  pose proof (Uniq.halted_unique _ _ _ Hr9 Hr9' Hh9 Hh9') as E. subst c9'.
  exists c8. split; [exact Hr8 |]. split; [exact Hh8 |].
  eapply related_bounded; eassumption.
Qed.

(** Expose the physical words, the step count to H1 and the published ones
    predicate together, so applications need no conversion of coordinates. *)
Theorem m8_reached_terminal_density :
  exists steps (Lw Rw : list BB82.sym),
    let c := (BB82.H, (Lw *> const BB82.S0, BB82.S1, Rw *> const BB82.S0)) in
    Sim.T8.multistep Tm8.tm8 steps Sim.T8.c0 c /\
    Sim.T8.halted Tm8.tm8 c /\ Tm8.ones c Exact.sigma_c04 /\
    Exact.sigma_c04 = Tm8.count1 Lw + 1 + Tm8.count1 Rw /\
    length Lw + 1 + length Rw <= 2 * Exact.sigma_c04.
Proof.
  destruct m8_terminal_word as [c [Hr [Hh [Lw [Rw [Ec [EN EL]]]]]]].
  destruct (Tm8.evstep_multistep8 _ _ _ Hr) as [steps Hsteps].
  subst c. exists steps, Lw, Rw. cbv zeta.
  split; [exact Hsteps|]. split; [exact Hh|]. split; [|split; assumption].
  exists BB82.H, Lw, Rw, BB82.S1. split; [reflexivity |exact EN].
Qed.
