(* maxilism. CC BY 4.0 (original contributions). *)
From BB8 Require Import Individual152.
From BB8 Require BB15_W2 BB15_W2_S BB15_W2_cmp BB15_J15_fw13 JZ_UB.
From Coq Require Import Lia.
Module Old := BB15_J15_fw13.
Module New := BB15_W2.
Module Cmp := BB15_W2_cmp.
Local Open Scope nat_scope.
Transparent Cmp.J15_hoc Cmp.J15_ho Cmp.J15_G Cmp.J15_Gc Cmp.J15_hc Cmp.J15_h JZ_UB.iter.
Transparent Old.hoc Old.ho Old.G Old.Gc Old.hc Old.h Old.iter.
Lemma same_function : Cmp.J15_hoc = Old.hoc.
Proof. reflexivity. Qed.
Opaque Old.hoc Cmp.J15_hoc.
Strategy opaque [Old.hoc Cmp.J15_hoc].
Theorem both_blank_scores : exists oldc newc nold nnew,
  c0 -[ Old.tm ]->* oldc /\ halted Old.tm oldc /\ Old.ones oldc nold /\
  c0 -[ New.tm ]->* newc /\ halted New.tm newc /\ New.ones newc nnew /\
  nold + 1 < nnew + 1.
Proof.
  destruct Old.score_exact as (j & oc & E & R & H & O).
  destruct Cmp.beats_J15_exact as (nc & N & R' & H' & O' & B).
  rewrite same_function in B. specialize (B j E).
  exists oc, nc, (2*j+1), N. repeat split; try assumption; lia.
Qed.
Print Assumptions both_blank_scores.
