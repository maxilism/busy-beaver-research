(* maxilism | CC BY 4.0 *)
(** Identify the two sides of a signed batch with the actual ordinary
    transition. The input chart has three variables. Its output retains
    55 further entries, newest first. *)
From Physical Require Export Rows Depth.
Set Default Goal Selector "!".
Open Scope nat_scope.
Definition batch_size1RB :=
 match dispatch false with Some (y,_) => size y | _ => 0 end.
Lemma batch_size1RB_ok : batch_size1RB=58.
Proof. vm_compute. reflexivity. Qed.
