(* maxilism | CC BY 4.0 *)
(** Finite tests for readiness of a returned boundary. *)
From Physical Require Export Lead.
Set Default Goal Selector "!".
Open Scope Z_scope.
Definition row3 b x j := lsub (offset j (-j0 b)) (scale 4 (offset x (-x0 b))).
Definition probe1 := Lin 0 [2*Mz].
Definition probe2 := Lin 0 [0;8*Mz].
Definition probe3 := Lin 0 [0;2*Mz].
Definition probe4 := Lin 0 [0;0;32*Mz].
Definition probe5 := Lin 0 [0;0;64*modulus].
Definition axis_test n b h x j :=
  leq n probe1 (offset h (-h0 b)) &&
  leq n (offset x (4*modulus-x0 b)) probe2 &&
  leq n probe3 (offset x (-x0 b)) &&
  leq n (offset (row3 b x j) (64*modulus)) probe4 &&
  leq n probe5 (row3 b x j).
Definition matched y := match peeks y with twin a=>agrees a (high y) | _=>false end.
Definition tests y p x :=
 let n:=size y in let s:=purse y in let h:=regH y in let j:=indexJ y in
 [negb (tailZ y); (3<=? n)%nat; matched y;
  agrees (high y) (offset (lsub j (scale 2 x)) 1);
  (hot s <? epoch y)%nat; leq n h (heat s);
  leq n (lit 10) h; leq n (lit 100) p;
  leq n (best s) x;
  axis_test n false h x j; axis_test n true h x j].
Definition profile D :=
 match D with Some (y,[p;x])=>tests y p x | _=>[] end.
Definition passing D :=
 match D with Some (y,[p;x])=>forallb (fun z=>z) (tests y p x) | _=>false end.
Definition launch :=
 match drive machine plans start_table [] with
 | Some (x,m) => drive altMach prefixPlans (restart_table x) m
 | None=>None end.
