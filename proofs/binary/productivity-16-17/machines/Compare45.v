(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import Lia PeanoNat.
From BB8 Require BB16_G6 G45Q16 G45Q17 Individual162 Individual172.
Module B := BB16_G6. Module M := G45Q16. Module N := G45Q17.
Local Open Scope nat_scope.
Transparent M.X45 N.X45 M.G N.G B.G B.Gk B.h B.hc B.ho B.hoc M.ho N.ho M.hoc N.hoc.
Transparent M.Gk N.Gk M.h N.h M.hc N.hc.
Lemma ig1 : @M.iter nat = @N.iter nat. Proof. reflexivity. Qed.
Lemma ig2 : @B.iter nat = @M.iter nat. Proof. reflexivity. Qed.
Lemma G1 : M.G = N.G. Proof. reflexivity. Qed.
Lemma G2 : B.G = M.G. Proof. reflexivity. Qed.
Lemma xx : M.X45 = N.X45. Proof. unfold M.X45, N.X45. rewrite ig1, G1. reflexivity. Qed.
Lemma iter45 : B.iter 45 B.G 5 = M.X45. Proof. unfold M.X45. rewrite ig2, G2. reflexivity. Qed.
Lemma mU : M.hoc = B.hoc. Proof. reflexivity. Qed.
Lemma nU : N.hoc = B.hoc. Proof. reflexivity. Qed.
Opaque M.X45 N.X45 B.h B.G B.hc B.ho B.hoc.
Strategy opaque [M.X45 N.X45 B.h B.G B.hc B.ho B.hoc].
Lemma hc_len n m x : n <= m -> B.hc 0 n x <= B.hc 0 m x.
Proof. induction 1; [reflexivity|]. rewrite B.hc_last. pose proof (B.h_ge (0+m) (B.hc 0 m x)); lia. Qed.
Lemma Gmono a b : a <= b -> B.G a <= B.G b.
Proof. intro H. rewrite !B.G_eq. pose proof (Nat.div_le_mono a b 3 ltac:(lia) H).
  pose proof (hc_len (S (a/3)) (S (b/3)) 3 ltac:(lia)); lia. Qed.
Lemma homono m a b : a <= b -> B.ho m a <= B.ho m b.
Proof. intros H. destruct m; [rewrite !B.ho_0;auto using Gmono|]. rewrite !B.ho_S.
  apply B.iter_mono_n; [intro x; pose proof (B.ho_ge m x);lia | lia]. Qed.
Lemma Useed n : forall m a b, a <= b -> B.hoc m n a <= B.hoc m n b.
Proof. induction n; intros; [rewrite !B.hoc_0;assumption|]. rewrite !B.hoc_S; apply IHn, homono; assumption. Qed.
Lemma Ulen n m a : n <= m -> B.hoc 0 n a <= B.hoc 0 m a.
Proof. induction 1; [reflexivity|]. rewrite B.hoc_last;pose proof (B.ho_ge (0+m) (B.hoc 0 m a));lia. Qed.
Lemma gap k : B.hoc 0 k 5 + 6 <= B.hoc 0 (S k) 5.
Proof. rewrite B.hoc_last. apply B.ho_ge. Qed.
Lemma old12_gap : B.iter 12 B.G 5 + 198 <= M.X45.
Proof. rewrite <-iter45. change 45 with (33+12). rewrite B.iter_add. exact (B.iter_linK B.G 6 B.G_ge 33 _). Qed.
Lemma old6_gap : B.iter 6 B.G 5 + 234 <= M.X45.
Proof. rewrite <-iter45. change 45 with (39+6). rewrite B.iter_add. exact (B.iter_linK B.G 6 B.G_ge 39 _). Qed.
Lemma three x k j l i : x+8=3*k+1 -> x+12=3*l+2 ->
  B.hoc 0 k 5+2*k+4=3*S j -> B.hoc 0 l 5+2*l+2=3*S i ->
  (2*j+3)+1 < 2*i+3.
Proof. intros. assert (l=S k) by lia. subst l. pose proof (gap k);lia. Qed.
Lemma beats_old17_formula x y k j l i : y+198<=x -> x+8=3*k+1 -> y+7=3*l ->
  B.hoc 0 k 5+2*k+4=3*S j -> B.hoc 0 l 2+2*l+4=3*S i -> 2*i+3 < 2*j+3.
Proof. intros. assert (l<k) by lia.
  pose proof (Useed l 0 2 5 ltac:(lia)). pose proof (Ulen l k 5 ltac:(lia));lia. Qed.
Lemma beats_old16_formula x y k j l i : y+234<=x -> x+8=3*k+1 -> y+4=3*l ->
  B.hoc 0 k 5+2*k+4=3*S j -> B.hoc 0 l 5+2*l+2=3*S i -> 2*i+3 < 2*j+3.
Proof. intros. assert (l<k) by lia. pose proof (Ulen l k 5 ltac:(lia));lia. Qed.
Module Q16.
 Import BB8.Individual162.
 Definition score j := c0 -[ M.tm ]->* M.Hc j /\ halted M.tm (M.Hc j) /\ M.ones (M.Hc j) (2*j+2).
End Q16.
Module Q17.
 Import BB8.Individual172.
 Definition score j := c0 -[ N.tm ]->* N.Hc j /\ halted N.tm (N.Hc j) /\ N.ones (N.Hc j) (2*j+2).
End Q17.
Theorem comparison : M.X45 mod 9 = 2 -> exists j i,
  Q16.score j /\ Q17.score i /\ (2*j+3)+1 < 2*i+3 /\
  (forall l b, B.iter 12 B.G 5+7=3*l -> B.hoc 0 l 2+2*l+4=3*S b -> 2*b+3 < 2*j+3) /\
  (forall l b, B.iter 6 B.G 5+4=3*l -> B.hoc 0 l 5+2*l+2=3*S b -> 2*b+3 < 2*j+3).
Proof. intro H. destruct (M.conditional_score H) as (k & j & K & J & T).
  rewrite xx in H. destruct (N.conditional_score H) as (l & i & L & I & T').
  rewrite <-xx in L. rewrite mU in J. rewrite nU in I. exists j,i.
  split;[exact T|]. split;[exact T'|]. split;[exact (three M.X45 k j l i K L J I)|].
  split;intros b d Hb Hd; [exact (beats_old17_formula _ _ k j b d old12_gap K Hb J Hd) |
    exact (beats_old16_formula _ _ k j b d old6_gap K Hb J Hd)].
Qed.
Print Assumptions comparison.
