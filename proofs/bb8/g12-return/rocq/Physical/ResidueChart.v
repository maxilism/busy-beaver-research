(* maxilism | CC BY 4.0 *)
(** Join the existing five-adic active-coordinate theorems with the real
    chart. The two other primes have the same target on both branches. *)
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
From Physical Require Export Live.
From Residue Require Import Active Connect Projections.
Set Default Goal Selector "!".
Open Scope Z_scope.
Definition sideMod := 2^118*3^8.
Definition other_primes u :=
  C sideMod (xinput u) 3 /\ C sideMod (hinput u) (-30) /\
  C sideMod (jinput u) (11+20*Qz).
Definition five b u :=
  C (5^40) (xinput u) (x0 b) /\ C (5^40) (hinput u) (h0 b) /\
  C (5^40) (jinput u) (j0 b).
Lemma together x y : C sideMod x y -> C (5^40) x y -> C (64*modulus) x y.
Proof.
  intros [t T] F.
  assert (A:C (5^40) (sideMod*t) (sideMod*0)).
  { destruct F as [q Q]. exists q. rewrite Z.mul_0_r. lia. }
  destruct (unitC 40 sideMod _ _ ltac:(lia) ltac:(vm_compute;reflexivity) A) as [r R].
  exists r. rewrite T,R,Z.add_0_l,Z.mul_assoc. replace (sideMod * 5^40) with (64*modulus) by (vm_compute;reflexivity). reflexivity.
Qed.
Lemma sides b u : other_primes u ->
  C sideMod (xinput u) (x0 b) /\ C sideMod (hinput u) (h0 b) /\
  C sideMod (jinput u) (j0 b).
Proof.
  intros [X0 [H J]]. split;[eapply transC;[exact X0|destruct b;calcC]|].
  split;[eapply transC;[exact H|destruct b;calcC]|].
  eapply transC;[exact J|destruct b;calcC].
Qed.
Local Opaque Qz Mz modulus separation target GSeed.seed GSeed.tower omega Nat.iter.
Theorem mixed b u : other_primes u -> five b u -> fits b u.
Proof.
  intros S [X0 [H J]]. destruct (sides b u S) as [P [Q R]].
  destruct (together _ _ P X0) as [x E]. destruct (together _ _ Q H) as [h F].
  destruct (together _ _ R J) as [j G]. exists (64*h),(16*x),(j-4*x).
  rewrite E,F,G. split;[ring|]. split;ring.
Qed.
Lemma half_center k : C (5^40) (center_for k / 2) (20*Qz).
Proof.
  pose proof (center (S (k/2+220)) 0 ltac:(lia)) as [q Q].
  unfold center_for. eapply transC with (y:=(X+8)/2).
  - exists (2*5^6*q). rewrite Q. unfold M. rewrite Z.add_shuffle0.
    replace (4*5^46*q) with ((2*5^6*q*5^40)*2) by ring.
    rewrite Z.div_add by lia. ring.
  - apply numC;vm_compute;congruence.
Qed.
Lemma move_offset k u x h j :
 C (5^40) (Active.offset k u cx) x ->
 C (5^40) (Active.offset k u ch) h ->
 C (5^40) (Active.offset k u cj) j ->
 C (5^40) (xinput u) (3+x) /\ C (5^40) (hinput u) (-30+h) /\
 C (5^40) (jinput u) (11+20*Qz+j).
Proof.
  intros [a A] [b B] [c D0]. destruct (half_center k) as [d L].
  unfold Active.offset in A,B,D0. unfold xinput,hinput,jinput.
  split;[exists a;lia|]. split;[exists b;lia|exists (c+d);lia].
Qed.
Theorem usual_fit k u : other_primes u -> Active.regular k u -> fits false u.
Proof. intros S R. apply mixed;[exact S|exact (move_offset k u 0 0 0 (R cx) (R ch) (R cj))]. Qed.
Lemma displaced k u i d :
 C (5^40) (anum i*(5^17*ExitU)) (aden*d) ->
 translated k u -> C (5^40) (Active.offset k u i) d.
Proof.
  intros T R. apply (unitC 40 aden);[lia|exact (proj1 alpha_ok)|].
  exact (transC _ _ _ _ (R i) T).
Qed.
Theorem last_fit k u : other_primes u -> translated k u -> fits true u.
Proof.
  intros S R. apply mixed;[exact S|]. apply (move_offset k u dx dh dj).
  all: apply (displaced k u); [calcC|exact R].
Qed.
Theorem finish_shifted k u : live u -> ready u -> other_primes u ->
  translated k u -> exists T S, run_Z table1RB T S /\ (3*(pB u+20)<=S<T)%nat.
Proof. intros L B O T. exact (finish_live u L B (last_fit _ _ O T)). Qed.
