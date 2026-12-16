(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import Lia PeanoNat.
From BB8 Require Import Macro Phases.
Local Notation G := U.f_wk.
Opaque G U.f U.f_w2.
(* Even the weaker numerical lower bound in BB15_W2.beats_J15 suffices. *)
Theorem below_wk13 : A.N_final + 1 < G 13 20.
Proof.
 eapply Nat.lt_le_trans; [exact exact_upper|].
 transitivity (G 7 20); [|apply U.f_wk_level_le; lia].
 transitivity (G 6 (G 6 20)).
 - apply U.f_wk_mono. pose proof (U.f_wk_ge2 6 20 ltac:(lia)); lia.
 - change (U.iter 2 (G 6) 20 <= G 7 20); apply U.iter_wk_le; lia.
Qed.
Theorem below_diagonal : A.N_final + 1 < U.f_w2 (U.f 14 2).
Proof.
 assert (H:38 <= U.f 14 2).
 { transitivity (U.f 3 2); [assert (E : U.f 3 2 = 2048) by (vm_compute; reflexivity); rewrite E; lia|apply U.f_level_le; lia]. }
 eapply Nat.lt_le_trans; [exact exact_upper|]. transitivity (U.f_w2 38).
 - apply U.f_wk_le_w2; lia.
 - apply U.f_w2_mono; exact H.
Qed.
Print Assumptions below_diagonal.
Print Assumptions below_wk13.
