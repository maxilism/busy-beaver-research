(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import ZArith Lia.
From BB8 Require Import G45Q16.

Local Open Scope nat_scope.

Lemma h1_affine x : h 1 x = 4*x + 10.
Proof.
  induction x as [|x IH].
  - reflexivity.
  - change (h 1 x + 4 = 4 * S x + 10). rewrite IH. lia.
Qed.

Lemma h2_succ x : h 2 (S x) = 4*h 2 x + 10.
Proof. change (h 1 (h 2 x) = 4*h 2 x + 10). apply h1_affine. Qed.

Local Open Scope Z_scope.

Section Lift.
Variables (L : Z) (P2 P3 P4 : Z -> Z).
Hypothesis large : 82 < L.
Hypotheses (s2 : P2 0 = 82) (s3 : P3 0 = 2) (s4 : P4 0 = 2).
Hypotheses (r2 : forall x, P2 (x+1) = (4*P2 x+10) mod L)
           (r3 : forall x, P3 (x+1) = P2 (P3 x))
           (r4 : forall x, P4 (x+1) = P3 (P4 x+2)).
Hypotheses (red2 : forall x, P2 (x mod L) = P2 x)
           (red3 : forall x, P3 (x mod L) = P3 x).

Lemma lift2 (x:nat) : Z.of_nat (h 2 x) mod L = P2 (Z.of_nat x).
Proof.
  induction x as [|x IH].
  - change (82 mod L = P2 0). rewrite s2. apply Z.mod_small. lia.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r, h2_succ, Nat2Z.inj_add, Nat2Z.inj_mul.
    change ((4*Z.of_nat (h 2 x)+10) mod L = P2 (Z.of_nat x + 1)).
    rewrite r2, <- IH.
    rewrite (Zplus_mod _ 10 L), (Zplus_mod (4*(_ mod L)) 10 L).
    now rewrite Zmult_mod_idemp_r.
Qed.

Lemma orbit3 (t:nat) : Z.of_nat (iter t (h 2) 2%nat) mod L = P3 (Z.of_nat t).
Proof.
  induction t as [|t IH].
  - change (2 mod L = P3 0). rewrite s3. apply Z.mod_small. lia.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r.
    change (Z.of_nat (h 2 (iter t (h 2) 2%nat)) mod L = P3 (Z.of_nat t + 1)).
    rewrite lift2, r3, <- IH. symmetry. apply red2.
Qed.

Lemma lift3 (x:nat) : Z.of_nat (h 3 x) mod L = P3 (Z.of_nat x+2).
Proof.
  change (Z.of_nat (iter (x+2)%nat (h 2) 2%nat) mod L = P3 (Z.of_nat x+2)).
  rewrite orbit3, Nat2Z.inj_add. reflexivity.
Qed.

Lemma orbit4 (t:nat) : Z.of_nat (iter t (h 3) 2%nat) mod L = P4 (Z.of_nat t).
Proof.
  induction t as [|t IH].
  - change (2 mod L = P4 0). rewrite s4. apply Z.mod_small. lia.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r.
    change (Z.of_nat (h 3 (iter t (h 3) 2%nat)) mod L = P4 (Z.of_nat t + 1)).
    rewrite lift3, r4, <- IH.
    set (a := Z.of_nat (iter t (h 3) 2%nat)).
    rewrite <- (red3 (a+2)), <- (red3 (a mod L+2)), Zplus_mod_idemp_l. reflexivity.
Qed.

Lemma lift4 (x:nat) : Z.of_nat (h 4 x) mod L = P4 (Z.of_nat x+2).
Proof.
  change (Z.of_nat (iter (x+2)%nat (h 3) 2%nat) mod L = P4 (Z.of_nat x+2)).
  rewrite orbit4, Nat2Z.inj_add. reflexivity.
Qed.
End Lift.

From Cert Require Import Raw.

(** The only periodicity needed is that of the outer map in each
    composition.  Thus there is no hypothesis [P4_red]. *)
Theorem low_bundle
  (s2 : P2 0 = 82) (s3 : P3 0 = 2) (s4 : P4 0 = 2)
  (r2 : forall x, P2 (x+1) = (4*P2 x+10) mod L)
  (r3 : forall x, P3 (x+1) = P2 (P3 x))
  (r4 : forall x, P4 (x+1) = P3 (P4 x+2))
  (red2 : forall x, P2 (x mod L) = P2 x)
  (red3 : forall x, P3 (x mod L) = P3 x) :
  (forall x:nat, Z.of_nat (G45Q16.h 2 x) mod L = P2 (Z.of_nat x)) /\
  (forall x:nat, Z.of_nat (G45Q16.h 3 x) mod L = P3 (Z.of_nat x + 2)) /\
  (forall x:nat, Z.of_nat (G45Q16.h 4 x) mod L = P4 (Z.of_nat x + 2)).
Proof.
  assert (big : 82 < L) by reflexivity.
  split. exact (lift2 L P2 big s2 r2).
  split. exact (lift3 L P2 P3 big s2 s3 r2 r3 red2).
  exact (lift4 L P2 P3 P4 big s2 s3 s4 r2 r3 r4 red2 red3).
Qed.
