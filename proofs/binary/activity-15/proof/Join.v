(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import Lia PeanoNat.
From BB8 Require Import Individual152 Macro Phases Threshold.
From BB8 Require BB15_W2.
Module W2 := BB15_W2.
Transparent W2.f W2.f_omega W2.f_wk U.f U.f_omega U.f_wk.
Lemma same_scale k n : W2.f_wk k n = U.f_wk k n.
Proof. reflexivity. Qed.
Opaque W2.f W2.f_omega W2.f_wk U.f U.f_omega U.f_wk A.N_final.
Theorem beats_exact_BB14 : exists c N, c0 -[ W2.tm ]->* c /\ halted W2.tm c /\ W2.ones c N /\ A.N_final + 1 < N.
Proof.
 destruct W2.beats_J15 as (c & N & R & H & O & L).
 exists c,N. split; [exact R|]. split; [exact H|]. split; [exact O|].
 rewrite same_scale in L. exact (Nat.lt_trans _ _ _ below_wk13 L).
Qed.
Print Assumptions A.score_exact_tnf.
Print Assumptions beats_exact_BB14.
