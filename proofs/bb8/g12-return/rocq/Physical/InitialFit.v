(* maxilism | CC BY 4.0 *)
(** Check divisibility of the exact expressions on the initial boundary.
    The independent coefficients are checked as well as the constants. *)
From Physical Require Export Profile.
Open Scope Z_scope.
Definition divides d x := agrees (scale d (quotient x d)) x.
Definition fits_test (D:option (table*list lin)) :=
 match D with
 | Some (y,[p;x]) =>
    divides modulus (offset (regH y) (-h0 false)) &&
    divides (4*modulus) (offset x (-x0 false)) &&
    divides (64*modulus) (row3 false x (indexJ y))
 | _=>false end.
Theorem launch_fits : fits_test launch=true.
Proof. vm_compute. reflexivity. Qed.
