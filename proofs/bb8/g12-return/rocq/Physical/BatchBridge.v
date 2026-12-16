(* maxilism | CC BY 4.0 *)
(** The tracking engine presents the same invariant internally with the
    tags attached to each raised value. Its public interface separates
    those tags from the original chart model. The level equalities
    synchronize the two witnesses in the twin case. *)
From Physical Require Export Provenance.
Set Default Goal Selector "!".
Open Scope nat_scope.

Lemma track1RB_intro floor bound base x l r :
 tracked1RB floor bound base x l r -> TrackingEngine.honest floor bound base x l r.
Proof.
 intros (_ & Old & (j & J & F & T) & (H & k & s & M & B)).
 pose proof (latest_level M) as L. rewrite L in J.
 apply Nat2Z.inj in J. subst j.
 exists H,k,s. constructor.
 - exact (conj (wallet_ok M) Old).
 - exact (height M).
 - exact (flag_ok M).
 - exact (tally M).
 - exact L.
 - exact (conj (fringe M) (conj F B)).
 - pose proof (entries M) as E. unfold depicts in E.
   unfold TrackingEngine.depicts. destruct (peeks x) as [|p|].
   + exact I.
   + destruct E as (a & A & X & Y). destruct T as (a' & A' & P & Q).
     rewrite A in A'. apply Nat2Z.inj in A'. subst a'.
     exists a. exact (conj A (conj (conj X P) (conj Y Q))).
   + exact (conj E T).
Qed.

Lemma track1RB_out floor bound base x l r :
 TrackingEngine.honest floor bound base x l r -> tracked1RB floor bound base x l r.
Proof.
 intros [H [k [s [[W Old] Height Flag Tally L [Fr [F B]] E]]]].
 assert (M:models x l (remH r) (flag r) (vec r) H k s).
 { constructor;[exact W|exact Height|exact Flag|exact Tally|exact L|exact Fr|].
   unfold TrackingEngine.depicts in E. unfold depicts.
   destruct (peeks x) as [|p|].
   - exact I.
   - destruct E as (a & A & [X _] & [Y _]).
     exists a. exact (conj A (conj X Y)).
   - exact (proj1 E). }
 split;[exists H,k,s;exact M|]. split;[exact Old|].
 split;[|exists H,k,s;exact (conj M B)].
 exists k. split;[exact L|]. split;[exact F|].
 unfold TrackingEngine.depicts in E. destruct (peeks x) as [|p|].
 - exact I.
 - destruct E as (a & A & [_ X] & [_ Y]).
   exists a. exact (conj A (conj X Y)).
 - exact (proj2 E).
Qed.

Lemma sound_track1RB_aux floor bound base :
 sound (Protected.altMach (length base)) (TrackingEngine.honest floor bound base) ->
 sound (Protected.altMach (length base)) (tracked1RB floor bound base).
Proof.
 intros S. constructor.
 - intros x l r [M _]. exact (honest_info _ _ _ M).
 - intros p x m y n l r H E.
   destruct (pass_ok _ _ S _ _ _ _ _ _ _ (track1RB_intro _ _ _ _ _ _ H) E)
     as (t & u & T & R).
   exists t,u. exact (conj (track1RB_out _ _ _ _ _ _ T) R).
 - intros p a x m y n l r q H B U E.
   destruct (jump_ok _ _ S _ _ _ _ _ _ _ _ _ (track1RB_intro _ _ _ _ _ _ H) B U E)
     as (t & v & T & R).
   exists t,v. exact (conj (track1RB_out _ _ _ _ _ _ T) R).
Qed.

Theorem sound_track1RB floor bound base :
 sound (Protected.altMach (length base)) (tracked1RB floor bound base).
Proof. apply sound_track1RB_aux. exact (TrackingEngine.sound_alt floor bound base). Qed.
