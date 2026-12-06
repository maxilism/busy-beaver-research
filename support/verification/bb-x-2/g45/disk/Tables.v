(* maxilism. CC BY 4.0 (original contributions). *)
From Disk Require Export Checker.
From Coq Require Import ZArith.
Open Scope Z_scope.
Lemma verified2 : check T2 linear = true. Proof. vm_compute. reflexivity. Qed.
Lemma verified3 : check T3 (outer T2 0) = true. Proof. vm_compute. reflexivity. Qed.
Lemma verified4 : check T4 (outer T3 2) = true. Proof. vm_compute. reflexivity. Qed.
