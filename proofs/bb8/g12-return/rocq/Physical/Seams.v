(* maxilism | CC BY 4.0 *)
(** The two phase seams. The first post-restart DD word is Tape.word1RB. *)
From Physical Require Export Turn.
From Coq Require Import String Ascii.
Set Default Goal Selector "!".
Open Scope nat_scope.
Definition phaseWord :=
  [mark XZ 0] ++ literals (binary "1000001101") ++ [mark XX 1] ++ literals Zb.
Definition lastWord :=
  [mark XZ 0] ++ literals (X ++ binary "11101") ++ [mark XX 1] ++
  literals (Zb ++ xr 6) ++ [mark XZ 2].
Lemma last_view : forall a b c:Z, view lastWord [a;b;c] =
  exit1RB (Z.to_nat a) (Z.to_nat b) (Z.to_nat c).
Proof.
  intros a b c. unfold view,lastWord,literals.
  rewrite !w_render_cat,!w_render_literal,!render_marker,!twice_X.
  cbn [nth]. unfold exit1RB. repeat rewrite <-app_assoc. reflexivity.
Qed.
