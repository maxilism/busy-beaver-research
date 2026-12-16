(* maxilism | CC BY 4.0 *)
From Physical Require Export GrowthEngine.
Theorem growth_test1RB_passed : growth_test1RB=[true;true;true].
Proof. vm_compute. reflexivity. Qed.
