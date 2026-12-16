(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import ZArith Lia.
From Cert Require Import Raw.
From BB8 Require Compare45.
Module M := G45Q16.
Module N := G45Q17.
Module B := BB16_G6.
Local Open Scope Z_scope.

Definition ExactTail := forall i:nat, (8 <= i)%nat ->
  Z.of_nat (M.hc 0 i 3) mod L = tail (Z.of_nat i).

(* The original G uses S (a/3), equivalently (a+1)/3 for a = 2 mod 3. *)
Transparent M.G M.Gk M.hc M.h M.iter.
Lemma seed : M.G 5 = 44%nat. Proof. reflexivity. Qed.
Lemma unfold_step a : M.G a = (M.hc 0 (S (a/3)) 3 + 2*S (a/3) + 2)%nat.
Proof. reflexivity. Qed.
Opaque M.G M.hc.
Definition after (n:nat) := M.iter n M.G 44%nat.
Lemma after_large n : (44 <= after n)%nat.
Proof. induction n as [|n IH]; [apply le_n|].
  change (44 <= M.G (after n))%nat. pose proof (B.G_ge (after n)) as H.
  rewrite Compare45.G2 in H. lia.
Qed.
Lemma X_after : M.X45 = after 44.
Proof. rewrite <-M.X45_eq. change (M.iter (S 44) M.G 5%nat =  after 44).
 rewrite M.iter_S', seed. reflexivity.
Qed.

Definition idx (a:Z) := 1 + a / 3.
Fixpoint ladder (n:nat) (e:Z) : Z :=
 match n with
 | O => 44 mod (3^e)
 | S j => let i := idx (ladder j (e+1)) in (tail i + 2*i + 2) mod (3^e)
 end.

(* L is a multiple of every rung, and each rung is a multiple of three.
   The latter is what licenses the use of a reduced index in the tail. *)
Lemma factors e : 1 <= e <= 47 -> exists u v,
 L = u*(3^e) /\ 3^e = v*3.
Proof. intro E. exists (2*3^(47-e)), (3^(e-1)). split.
 - change (2*3^47=2*3^(47-e)*3^e). rewrite <-Z.mul_assoc, <-Z.pow_add_r by lia.
   f_equal. f_equal. lia.
 - replace e with ((e-1)+1) at 1 by lia. rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Lemma tail_shift i q : tail (i + q*3) = tail i.
Proof. unfold tail. replace (i+q*3-8) with ((i-8)+q*3) by ring.
 now rewrite Z.mod_add by lia.
Qed.

Lemma lose_digit a r d u v : d<>0 -> L = u*d -> d = v*3 ->
 Z.of_nat a mod (3*d) = r -> (44<=a)%nat -> ExactTail ->
 Z.of_nat (M.G a) mod d = (tail (idx r) + 2*idx r + 2) mod d.
Proof.
 intros Hd Hu Hv Hr Ha T. set (i := S (a/3)%nat).
 assert (Hi : (15<=i)%nat) by (unfold i; apply le_n_S; change ((44/3) <= a/3)%nat; apply Nat.div_le_mono; lia).
 specialize (T i ltac:(lia)).
 set (x:=Z.of_nat a) in *. set (q:=x/(3*d)).
 assert (Hx : x = r + (q*d)*3).
 { pose proof (Z.div_mod x (3*d) ltac:(lia)). unfold q. rewrite Hr in H. nia. }
 assert (Ii : Z.of_nat i = idx r + q*d).
 { unfold i, idx. rewrite Nat2Z.inj_succ, Nat2Z.inj_div. change (Z.succ (x / 3) = 1+r/3+q*d).
   rewrite Hx at 1. rewrite Z.div_add by lia. lia. }
 rewrite Ii in T. replace (tail (idx r + q*d)) with (tail (idx r)) in T
   by (symmetry;rewrite Hv; rewrite Z.mul_assoc;apply tail_shift).
 set (c:=Z.of_nat (M.hc 0 i 3)) in *.
 pose proof (Z.div_mod c L ltac:(discriminate)) as Hc. rewrite T in Hc.
 rewrite unfold_step. fold i. rewrite !Nat2Z.inj_add, Nat2Z.inj_mul. fold c.
 change ((c + 2*Z.of_nat i + 2) mod d = (tail (idx r) + 2*idx r + 2) mod d). rewrite Ii.
 replace (c + 2*(idx r+q*d) + 2) with
   (tail (idx r) + 2*idx r + 2 + ((c/L)*u + 2*q)*d) by (rewrite Hu in Hc at 1; nia).
 apply Z.mod_add. exact Hd.
Qed.

Lemma ladder_correct : ExactTail -> forall n e, 1<=e -> Z.of_nat n+e<=47 ->
 Z.of_nat (after n) mod (3^e) = ladder n e.
Proof. intros T n. induction n as [|n IH]; intros e E Bound; [reflexivity|].
 rewrite Nat2Z.inj_succ in Bound.
 change (Z.of_nat (M.G (after n)) mod (3^e) =
  (tail (idx (ladder n (e+1))) + 2*idx (ladder n (e+1)) + 2) mod (3^e)).
 destruct (factors e ltac:(lia)) as (u & v & Hu & Hv).
 apply (lose_digit _ _ _ u v); auto using after_large.
 - apply Z.pow_nonzero;lia.
 - specialize (IH (e+1) ltac:(lia) ltac:(lia)). rewrite Z.pow_add_r in IH by lia.
   rewrite Z.mul_comm. exact IH.
Qed.

Lemma ladder_end : ladder 44 2 = 2. Proof. vm_compute. reflexivity. Qed.
Theorem X45_mod9 : ExactTail -> (M.X45 mod 9 = 2)%nat.
Proof. intro T. apply Nat2Z.inj. rewrite Nat2Z.inj_mod, X_after.
 change (Z.of_nat (after 44) mod (3^2) = 2).
 rewrite ladder_correct by (assumption || lia). exact ladder_end.
Qed.

Definition blank16 (T:ExactTail) := M.conditional_score (X45_mod9 T).
Lemma X45_mod9_17 (T:ExactTail) : (N.X45 mod 9 = 2)%nat.
Proof. rewrite <-Compare45.xx. exact (X45_mod9 T). Qed.
Definition blank17 (T:ExactTail) := N.conditional_score (X45_mod9_17 T).
Definition blank_comparison (T:ExactTail) := Compare45.comparison (X45_mod9 T).
Print Assumptions X45_mod9.
