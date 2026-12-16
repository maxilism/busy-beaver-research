(* maxilism | CC BY 4.0 *)
(** Retain the value of one extra affine expression across a checked plan run.
    It only enters the payload of pass and jump, never a guard or tape change. *)
From Physical Require Export Recoding.
Set Default Goal Selector "!".
Open Scope nat_scope.

Definition detach (o : option (table * list lin)) :=
  match o with
  | Some (y,z :: n) => Some ((y,z),n)
  | _ => None
  end.
Definition carrying :=
  Engine (table*lin) (fun x=>size (fst x)) (fun x=>regH (fst x))
    (fun p x m=>detach (pass altMach p (fst x) (snd x :: m)))
    (fun p u x m=>detach (jump altMach p u (fst x) (snd x :: m))).
Definition recorded (a:Z) (x:table*lin) l r :=
  honest (fst x) l r /\ number l (snd x)=a.

Theorem carrying_sound a : sound carrying (recorded a).
Proof.
  constructor.
  - intros [x z] l r [H _]. exact (honest_info _ _ _ H).
  - intros p [x z] m [y w] n l r [H E] R.
    change (detach (pass altMach p x (z::m))=Some ((y,w),n)) in R.
    destruct (pass altMach p x (z::m)) as [[b [|h t]]|] eqn:B;try discriminate.
    injection R as -> -> ->.
    destruct (pass_ok _ _ sound_alt _ _ _ _ _ _ _ H B)
      as (f & s & F & M & S0').
    unfold vals in M. cbn [map] in M. injection M as Q T.
    exists f,s. exact (conj (conj F (eq_trans Q E)) (conj T S0')).
  - intros p u [x z] m [y w] n l r q [H E] Q U R.
    change (detach (jump altMach p u x (z::m))=Some ((y,w),n)) in R.
    destruct (jump altMach p u x (z::m)) as [[b [|h t]]|] eqn:B;try discriminate.
    injection R as -> -> ->.
    destruct (jump_ok _ _ sound_alt _ _ _ _ _ _ _ _ _ H Q U B)
      as (f & s & F & M & S0').
    unfold vals in M. cbn [map] in M. injection M as A T.
    exists f,s. exact (conj (conj F (eq_trans A E)) (conj T S0')).
Qed.

Definition cut1RB := 12.
Definition early1RB := firstn cut1RB ordinaryPlans.
Definition late1RB := skipn cut1RB ordinaryPlans.
Definition mid1RB := drive carrying early1RB (chart false,aChart false) (marksChart false).
Definition last1RB x m :=
  drive carrying late1RB (x,heat (purse x)) m.
Definition growth_test1RB :=
  match mid1RB with
  | Some ((x,a),m) =>
    let B:=leq (size x) (offset a 5) (born (purse x)) in
    match last1RB x m with
    | Some ((y,w),[p;q]) =>
      let A:= offset (lsub (indexJ y) (scale 2 q)) 1 in
      [B;leq (size y) w p;leq (size y) w A]
    | _ => [B]
    end
  | _ => []
  end.
