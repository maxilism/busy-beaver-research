(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import ZArith.
From Disk Require Export Sound Tables.
Open Scope Z_scope.
Lemma P2_0 : P2 0=82. Proof. vm_compute;reflexivity. Qed.
Lemma P3_0 : P3 0=2. Proof. vm_compute;reflexivity. Qed.
Lemma P4_0 : P4 0=2. Proof. vm_compute;reflexivity. Qed.
Lemma P2_red x : P2 (x mod L)=P2 x. Proof. apply disk_red. Qed.
Lemma P3_red x : P3 (x mod L)=P3 x. Proof. apply disk_red. Qed.
Lemma P4_red x : P4 (x mod L)=P4 x. Proof. apply disk_red. Qed.
Lemma P2_S x : P2 (x+1)=(4*P2 x+10) mod L. Proof. exact (linear_step T2 x verified2). Qed.
Lemma P3_S x : P3 (x+1)=P2 (P3 x). Proof. pose proof (outer_step T3 T2 0 x verified3) as H; rewrite Z.add_0_r in H;exact H. Qed.
Lemma P4_S x : P4 (x+1)=P3 (P4 x+2). Proof. exact (outer_step T4 T3 2 x verified4). Qed.
