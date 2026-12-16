(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import PeanoNat.
From BB8 Require G45Q16 G45Q17 Compare45 Ceiling45.
From High Require Higher.
From Finish Require Final.
Theorem residue45 : G45Q16.X45 mod 9 = 2.
Proof. exact (Final.X45_mod9 Higher.exact_tail). Qed.
Theorem residue45_17 : G45Q17.X45 mod 9 = 2.
Proof. rewrite <-Compare45.xx. exact residue45. Qed.
Definition halts_scores16 := G45Q16.conditional_score residue45.
Definition halts_scores17 := G45Q17.conditional_score residue45_17.
Definition improves := Compare45.comparison residue45.
Definition compatible18 := Ceiling45.orders_18 residue45_17.
Print Assumptions residue45.
Print Assumptions improves.
Print Assumptions compatible18.
