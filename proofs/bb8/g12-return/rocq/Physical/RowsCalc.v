(* maxilism | CC BY 4.0 *)
From Physical Require Export Rows.
Theorem loop1RB_ok : test1RB 55 return1RB (dispatch false)=true.
Proof. vm_compute. reflexivity. Qed.
Theorem launch1RB_ok : test1RB 40 entry1RB launch=true.
Proof. vm_compute. reflexivity. Qed.
