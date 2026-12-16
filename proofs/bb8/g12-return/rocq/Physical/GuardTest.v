(* maxilism | CC BY 4.0 *)
(** Both dispatchers compute the same complete regular return. *)
From Physical Require Export Guard.
Open Scope nat_scope.
Theorem check_loop1RB :
  drive (Protected.altMach 3) ordinaryPlans (chart false) (marksChart false) =
  dispatch false.
Proof. vm_compute. reflexivity. Qed.
