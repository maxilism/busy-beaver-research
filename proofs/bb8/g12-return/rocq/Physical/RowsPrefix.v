(* maxilism | CC BY 4.0 *)
(** Track the 39 later slots of the launch.  Between the double reset
    in plan 141 and the end of plan 148 the old list stays intact,
    and both current origins move strictly above the level of 320.
    Plan 149 contains a single dip at offsets 42 through 50. *)
From Physical Require Export Guard SeedData.
Set Default Goal Selector "!".
Open Scope nat_scope.
Definition guard75 := Protected.altMach 75.
Definition rising1RB := firstn 8 seed_rest.
Definition transition1RB := nth 8 seed_rest (GPlan.Plan [] None []).
Definition pre1RB := firstn 42 (script transition1RB).
Definition post1RB := skipn 51 (script transition1RB).
Definition trailing1RB := GPlan.Plan post1RB None (joins transition1RB)::skipn 9 seed_rest.
Definition raise1RB x y :=
  (size y =? 75) && less (size y) (high x) (high y) &&
  match peeks y with
  | twin p => less (size y) (high x) p
  | _ => false end.
Definition start1RB x m :=
  match drive guard75 rising1RB x m with
  | Some (y,n) =>
     if raise1RB x y then pass guard75 pre1RB y n else None
  | _ => None end.
Definition suffix1RB x m :=
  match start1RB x m with
  | Some (y,n) =>
    match dipped y n with
    | Some (z,o) => drive guard75 trailing1RB z o
    | _ => None end
  | _ => None end.
Definition raw_marker1RB := delay1RB 39 (Lin (40*Qz) [denom1RB]%Z).
Definition finish_test1RB :=
  match seed_at,launch with
  | Some (x,m), Some (y',[p';q']) =>
    match suffix1RB x m with
    | Some (y,[p;q]) =>
        (size y =? 114) && matched y && seed_eq y q raw_marker1RB y' q'
    | _ => false end
  | _,_ => false end.
Theorem layout1RB :
  seed_rest=rising1RB++transition1RB::skipn 9 seed_rest /\
  recur transition1RB=None /\ script transition1RB=pre1RB++dip++post1RB.
Proof. vm_compute. repeat split. Qed.
Theorem finish_test1RB_ok : finish_test1RB=true.
Proof. vm_compute. reflexivity. Qed.
