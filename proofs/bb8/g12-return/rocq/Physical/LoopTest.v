(* maxilism | CC BY 4.0 *)
From Physical Require Export Profile.
Theorem loop_ok : passing (dispatch false)=true.
Proof. vm_compute. reflexivity. Qed.
