(* maxilism | CC BY 4.0 *)
From Physical Require Export SeedContract.
Open Scope nat_scope.
Definition seed_witness_test :=
  match seed_cut with
  | Some (x,m)=>boost x && (size x=?75)
  | None=>false end.
Lemma seed_witness : seed_witness_test=true.
Proof. vm_compute. reflexivity. Qed.
