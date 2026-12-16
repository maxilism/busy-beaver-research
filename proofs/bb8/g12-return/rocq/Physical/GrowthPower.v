(* maxilism | CC BY 4.0 *)
(** Optional stronger growth test. Keep an exposure immediately before a
    fold when its producing level clears the old bound. Stop at 28 to
    retain the lower bound on the leading marker as well as the level. *)
From Physical Require Export Growth.
Set Default Goal Selector "!".
Open Scope nat_scope.

Fixpoint before_fold1RB (ops:list op) :=
 match ops with
 | []=>false
 | ow::_=>true
 | oz::_=>false
 | _::t=>before_fold1RB t
 end.
Definition eligible1RB (p:list plan) :=
 match p with
 | []=>false
 | a::_=>before_fold1RB (script a)
 end.
Definition test_omega1RB (y:table) z :=
  leq (size y) (offset z 32) (scale 16 (born (purse y))).
Fixpoint power_trace1RB (ps:list plan) (i:nat) (x:table) (m:list lin) (w:lin) :=
 match ps with
 | []=>Some (x,m,w,i)
 | a::t=>match advance_plan carrying a (x,w) m with
          | Some ((y,z),n)=>
            if (i <? 28) && eligible1RB t && test_omega1RB y z
            then power_trace1RB t (S i) y n (heat (purse y))
            else power_trace1RB t i y n z
          | None=>None
          end
 end.
Definition power_run1RB :=
  power_trace1RB ordinaryPlans 0 (chart false) (marksChart false) (scale 16 (aChart false)).
Definition power_test1RB :=
  match power_run1RB with
  | Some (y,[p;q],w,i) =>
      let A:=offset (lsub (indexJ y) (scale 2 q)) 1 in
      (i =? 28) && leq (size y) w p && leq (size y) w A
  | _=>false
  end.
Lemma power_test1RB_ok : power_test1RB=true.
Proof. vm_compute. reflexivity. Qed.
