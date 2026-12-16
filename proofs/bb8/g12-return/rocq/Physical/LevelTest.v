(* maxilism | CC BY 4.0 *)
(** Seed the 28-step search from an earlier certified rise. Only the
    returned level is tested against the last exposure. *)
From Physical Require Export GrowthStrong.
Set Default Goal Selector "!".
Open Scope nat_scope.
Definition extra29 x m :=
  power_trace1RB late1RB 0 x m (heat (purse x)).
Definition extra29_test :=
 match mid1RB with
 | Some ((x,a),m) =>
   match extra29 x m with
   | Some (y,[p;q],w,i) =>
      test_omega1RB x (scale 16 a) && (i =? 28) &&
      leq (size y) w (offset (lsub (indexJ y) (scale 2 q)) 1)
   | _ => false
   end
 | _ => false
 end.
Theorem extra29_passed : extra29_test=true.
Proof. vm_compute. reflexivity. Qed.
