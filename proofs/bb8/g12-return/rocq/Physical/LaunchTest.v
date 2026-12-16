(* maxilism | CC BY 4.0 *)
From Physical Require Export Profile.
Theorem launch_ok : passing launch=true.
Proof. vm_compute. reflexivity. Qed.
