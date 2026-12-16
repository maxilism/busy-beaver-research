(* maxilism | CC BY 4.0 *)
(** Signed one-dimensional return after eliminating the p coordinate.
    n is the pass of the shift; m is the current pass. *)
From Coq Require Import ZArith Lia Ring.
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses.
From Residue Require Export Digits.
Open Scope Z_scope.
Set Default Goal Selector "!".

Definition dnum := 959788023847956968254601260851.
Definition lnum := -41579740005877786780611644851546338719043.
Definition val (n m:nat) := 17+36*(Z.of_nat n-Z.of_nat m).
Definition inv (n m:nat) (c:Z) :=
  C (5^(val n m+23)) c (5^(val n m)*(LU^Z.of_nat m*(DU*PU))).
Definition ordinary c := C (5^53) c 0.
Definition shifted c := C (5^40) c (5^17*11248909062484117).

(** Cleared denominator scalar projections of B and (A,G).
    The initial projection removes label 320. Other supported terms must
    be negligible at precision k+24 after clearing denominators. For the
    fresh projection k-2 already suffices. *)
Definition entry k delta c := C (5^(k+24)) (5^26*(2^56*c)) (dnum*delta).
Definition step k c c' := C (5^(k-2)) (5^36*(2^76*c')) (lnum*c).

Lemma normalize i j d a b p u c :
    0<=i -> 0<=j -> Z.gcd 5 d=1 -> C D a (d*b) ->
    C (5^(i+j+23)) (5^i*(d*c)) (a*p) ->
    C (5^(i+j+23)) p (5^(i+j)*u) ->
    C (5^(j+23)) c (5^j*(b*u)).
Proof.
  intros I J G A H P.
  apply (unitC _ d);[lia|exact G|].
  apply (cancelC (5^i));[apply Z.pow_nonzero;lia|].
  rewrite <- Z.pow_add_r, Z.add_assoc by lia.
  eapply transC; [exact H|].
  eapply transC; [apply mulC; [apply reflC|exact P]|].
  replace (a*(5^(i+j)*u)) with (5^(i+j)*(a*u)) by ring.
  replace (5^i*(d*(5^j*(b*u)))) with (5^(i+j)*(d*b*u)) by
    (rewrite Z.pow_add_r by lia;ring).
  apply pow5C;[lia|lia|apply mulC;[exact A|apply reflC]].
Qed.

Theorem start_inv j v c : (4<=j)%nat -> ginput v ->
    entry (Z.of_nat (K j v)) (raw j v - center_for (K j v)) c ->
    inv (passes j v) 0 c.
Proof.
  intros J V H. destruct (phase_period _ _ J V) as [K0 [P _]].
  pose proof (raw_digits _ _ J V) as T. unfold entry in H. unfold inv,val.
  change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l,Z.sub_0_r.
  pose (t:=17+36*Z.of_nat (passes j v)). fold t.
  replace (Z.of_nat (K j v)+24) with (26+t+23) in H by (unfold t;lia).
  cbv zeta in T. replace (Z.of_nat (K j v)+1) with (26+t) in T by (unfold t;lia).
  exact (normalize 26 t (2^56) dnum DU _ PU _ ltac:(lia) ltac:(unfold t;lia)
    ltac:(vm_compute;reflexivity) ltac:(calcC) H T).
Qed.

Theorem next_inv n m k c c' : k=36*Z.of_nat n+42 -> (m<n)%nat ->
    inv n m c -> step k c c' -> inv n (S m) c'.
Proof.
  intros K M H B. unfold inv in *. unfold step in B.
  assert (V:val n m=36+val n (S m)) by (unfold val;lia).
  assert (W:0<=val n (S m)) by (unfold val;lia).
  rewrite V in H.
  pose proof (reduceC (36+val n (S m)+23) (k-2) _ _ ltac:(unfold val;lia) B) as P.
  rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-Z.mul_assoc with (n:=LU) by lia.
  exact (normalize 36 (val n (S m)) (2^76) lnum LU _ _ _ ltac:(lia) W
    ltac:(vm_compute;reflexivity) ltac:(calcC) P H).
Qed.

Theorem before_exit n m c : (m<n)%nat -> inv n m c -> ordinary c.
Proof.
  intros M H. unfold inv in H. unfold ordinary.
  assert (V:53<=val n m) by (unfold val;lia).
  eapply transC;[exact (reduceC 53 (val n m+23) _ _ ltac:(lia) H)|].
  apply (reduceC 53 (val n m));[lia|]. eexists. rewrite Z.add_0_l. reflexivity.
Qed.
Theorem at_exit j v c : (4<=j)%nat -> ginput v ->
    inv (passes j v) (passes j v) c -> shifted c.
Proof.
  intros J V H. destruct (phase_period _ _ J V) as [_ [_ P]].
  unfold inv,val in H. rewrite Z.sub_diag,Z.mul_0_r,Z.add_0_r in H.
  unfold shifted. eapply transC;[exact H|].
  exact (pow5C 17 23 _ _ ltac:(lia) ltac:(lia) (return_digits _ P)).
Qed.
Lemma shifted_exact c : shifted c -> C (5^17) c 0 /\ ~C (5^18) c 0.
Proof.
  unfold shifted,C. intros [q Q]. split.
  - exists (11248909062484117+5^23*q). lia.
  - intros [r R]. lia.
Qed.

(** Forward induction: no obligation about future states on the orbit.
    P includes all non-five-adic invariants and reachability. *)
Theorem first_exit j v {state:Type} (P:nat->state->Prop) (scalar:state->Z) s :
  (4<=j)%nat -> ginput v ->
  let n := passes j v in let k := Z.of_nat (K j v) in
  P 0%nat s -> entry k (raw j v - center_for (K j v)) (scalar s) ->
  (forall m u, (m<n)%nat -> P m u -> ordinary (scalar u) ->
    exists w, P (S m) w /\ step k (scalar u) (scalar w)) ->
  (forall m, (m<n)%nat -> exists u, P m u /\ ordinary (scalar u)) /\
  (exists w, P n w /\ shifted (scalar w)).
Proof.
  intros J V n k I E R.
  destruct (phase_period _ _ J V) as [K0 _].
  assert (A: forall m,(m<=n)%nat -> exists u, P m u /\ inv n m (scalar u)).
  { intros m. induction m as [|m IH]; intros H.
    - exists s. split;[exact I|exact (start_inv _ _ _ J V E)].
    - destruct (IH ltac:(lia)) as [u [T U]].
      destruct (R m u H T (before_exit _ _ _ H U)) as [w [W B]].
      exists w. split;[exact W|exact (next_inv _ _ _ _ _ K0 H U B)]. }
  split.
  - intros m H. destruct (A m ltac:(lia)) as [u [T U]].
    exists u. split;[exact T|exact (before_exit _ _ _ H U)].
  - destruct (A n ltac:(lia)) as [w [W B]].
    exists w. split;[exact W|exact (at_exit _ _ _ J V B)].
Qed.
