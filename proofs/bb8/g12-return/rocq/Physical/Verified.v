(* maxilism | CC BY 4.0 *)
(** All prefix and first ordinary scalar plans verified. *)
From Physical Require Export Pattern Prefix Ordinary.
Open Scope nat_scope.
Definition firstPlans := prefixPlans ++ ordinaryPlans.
Definition progressed :=
 match drive machine plans start_table [] with
 | Some (x,m) =>
   match drive altMach firstPlans (restart_table x) m with
   | Some (y,n)=> (ticks (purse y) =? 89) && negb (tailZ y) &&
                  (length n =? 2) && less (size y) (best (purse y)) (scale 16 (indexJ y))
   | None=>false end
 | None => false end.
Theorem initial_progress : progressed=true.
Proof. vm_compute. reflexivity. Qed.
