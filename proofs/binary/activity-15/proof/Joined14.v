(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import Lia PeanoNat.
From BB8 Require Join BB14_M14_fw3x4 BB15_W2 Individual142 Individual152.
Module A := BB14_M14_fw3x4. Module W := BB15_W2.
Module OldSide.
  Import BB8.Individual142.
  Definition terminal n := exists c, c0 -[ A.tm_tnf ]->* c /\ halted A.tm_tnf c /\ A.ones c n.
End OldSide.
Module NewSide.
  Import BB8.Individual152.
  Definition terminal n := exists c, c0 -[ W.tm ]->* c /\ halted W.tm c /\ W.ones c n.
End NewSide.
Local Open Scope nat_scope.
Opaque A.N_final. Strategy opaque [A.N_final].
(* Both physical halt instructions write a 1 on 0. The old side gets another +1
   here for an explicit one-state scan-to-blank-and-write extension. *)
Theorem both_blank_scores : exists a b, OldSide.terminal a /\ NewSide.terminal b /\ (a+1)+1 < b+1.
Proof.
  destruct Join.beats_exact_BB14 as (c & b & R & Hh & O & L).
  exists A.N_final,b. split; [exact A.score_exact_tnf |]. split; [exists c; auto | lia].
Qed.
Print Assumptions both_blank_scores.
