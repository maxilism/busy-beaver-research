(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import PeanoNat.
From Cert Require Residue Physical.
From Historical Require Import History.
Theorem blank_productivity_order : ordered_scores.
Proof. exact (chain Residue.residue45). Qed.
(* Unfolding [ordered_scores] gives seven physical blank-to-halt witnesses:
   prior G6 and G6_S, prior G12 and G12_S, new G45Q16 and G45Q17, and 5D.
   In each witness [physical] takes the last 1RZ step and counts the resulting tape. *)
Print ordered_scores.
Print Assumptions blank_productivity_order.
