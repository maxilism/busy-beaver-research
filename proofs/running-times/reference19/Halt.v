From New18 Require Import Individual182.
From Coq Require Import Lia PeanoNat List.
Require Import Core.
Import ListNotations.
Set Default Goal Selector "!".
Notation "x '==>' y" := (x -[ref19]->* y) (at level 40).
Definition word (w:list Sym) := w *> const S0.
Definition field n d w := G0 11 (rl (repeat 2%nat n ++ [S d]) (0 >> word w)).
Definition tag j b w := G1 (3*j+b) (word w).

Lemma boot : c0 ==> field 3 2 [1].
Proof.
 eapply without_counter with (n:=270%nat).
 change (lift_conf (A,([],S0,[])) -[ref19]->> 270%nat /
   lift_conf (G,([],S0,S0 :: [S1]^^11 ++ S0 :: rl_list [2;2;2;3]%list%nat ++ [S0;S1]))).
 apply cnstep_target. vm_compute. reflexivity.
Qed.

Lemma rightward : forall j b w, tag j b w ==>
 ([1;1;0]^^j *> 0 >> 1 >> const 0) {{J}}> ([1]^^b *> 0 >> word w).
Proof.
 intros. unfold tag,G1. rewrite <- ones_add, <- pow111.
 simpl_tape. do 2 step. apply triJKL; reflexivity.
Qed.

Lemma rotate : forall j r, [1;0;1]^^j *> 1 >> 0 >> r =
 1 >> 0 >> [1;1;0]^^j *> r.
Proof. induction j; intros; [reflexivity|cbn [lpow app Str_app]; rewrite IHj; reflexivity]. Qed.

Lemma close_fixed : forall r,
 (0 >> 1 >> const 0) {{M}}> (0 >> 1 >> 0 >> r) ==> G0 11 r.
Proof. intros. unfold G0. do 69 step. finish. Qed.

Lemma returnward : forall j r,
 ([1;1;0]^^j *> 0 >> 1 >> const 0) {{M}}> (0 >> 1 >> 0 >> r) ==>
 G0 11 ([1;1;0]^^j *> r).
Proof. intros. eapply evstep_trans; [apply triMA; reflexivity|]. rewrite rotate. apply close_fixed. Qed.

Lemma refill : forall b w h d v,
 (forall l, l {{J}}> ([1]^^b *> 0 >> word w) ==>
 l {{M}}> (0 >> 1 >> 0 >> rl (repeat 2%nat h ++ [S d]) (0 >> word v))) ->
 forall j, tag j b w ==> field (j+h) d v.
Proof. intros b w h d v R j. follow (rightward j b w). eapply evstep_trans; [apply R|].
 unfold field. rewrite rep_add, <- app_assoc, (rl_app (repeat 2%nat j)), (rl_rep2 j). apply returnward. Qed.

Lemma edge1 : forall j, tag j 10 [1] ==> field (j+1) 0 [0;1;1].
Proof. apply refill. intros. do 20 step. finish. Qed.
Lemma edge2 : forall j, tag j 11 [0;1;1] ==> field (j+2) 0 [1;1;1].
Proof. apply refill. intros. do 24 step. finish. Qed.
Lemma edge3 : forall j, tag j 11 [1;1;1] ==> field (j+2) 2 [0;1].
Proof. apply refill. intros. do 30 step. finish. Qed.
Lemma edge4 : forall j, tag j 10 [0;1] ==> field (j+1) 0 [0;1;0;1].
Proof. apply refill. intros. do 20 step. finish. Qed.
Lemma edge5 : forall j, tag j 11 [0;1;0;1] ==> field (j+2) 0 [1;1;0;1].
Proof. apply refill. intros. do 24 step. finish. Qed.
Lemma edge6 : forall j, halts ref19 (tag j 11 [1;1;0;1]).
Proof. intros. eapply halts_evstep; [|apply rightward].
 eapply halted_evstep_halts; [do 15 step; apply evstep_refl|reflexivity]. Qed.

(* Never reduce the fast-growing functions on data. *)
Opaque U Uc F Fc H.
Lemma iter_prop : forall d m x, (2<=x)%nat ->
 (x <= iter d (U m) x)%nat /\
 ((iter d (U m) x) mod 3 = (x+d) mod 3)%nat.
Proof.
 induction d; intros m x Hx; cbn [iter].
 - rewrite Nat.add_0_r. auto.
 - destruct (IHd m x Hx) as [Hb Hr].
   pose proof (U_ge m (iter d (U m) x) ltac:(lia)). split; [lia|].
   rewrite U_mod3 by lia. rewrite <- Nat.Div0.add_mod_idemp_l, Hr, Nat.Div0.add_mod_idemp_l.
   f_equal. lia.
Qed.

Lemma collect : forall n d w, exists a,
 (field n d w ==> G1 a (word w)) /\ (14 <= a)%nat /\
 (a mod 3 = (2+d) mod 3)%nat.
Proof.
 intros. set (x := Uc 0 n 11). set (y := iter d (U n) x).
 pose proof (Uc_ge n 0 11 ltac:(lia)) as B. fold x in B.
 destruct (iter_prop d n x ltac:(lia)) as [By Ry]. fold y in By,Ry.
 exists (y+2*S n+1)%nat. split.
 - unfold field. rewrite rl_app. eapply evstep_trans.
   + apply (Roro_G0_Uc n 0 11 (rl [S d] (0 >> word w))); lia.
   + rewrite <- rl_app. change (G0 x (rl (repeat 1%nat n ++ [S d]) (0 >> word w)) ==> G1 (y+2*S n+1) (word w)).
     eapply evstep_trans; [apply Roro_G0_U; lia|apply Roro_G0_exit; lia].
 - split; [lia|]. pose proof (Uc_mod3 n 0 11 ltac:(lia)) as Rx. fold x in Rx.
   rewrite <- Nat.add_assoc, <- Nat.Div0.add_mod_idemp_l, Ry, Nat.Div0.add_mod_idemp_l.
   rewrite <- Nat.add_assoc, <- Nat.Div0.add_mod_idemp_l, Rx, Nat.Div0.add_mod_idemp_l.
   replace (11+n+(d+(2*S n+1)))%nat with ((2+d)+(4+n)*3)%nat by lia.
   apply Nat.Div0.mod_add.
Qed.

Lemma pass : forall n d w r, ((2+d) mod 3 = r)%nat ->
 exists j, field n d w ==> tag j (9+r) w.
Proof.
 intros n d w r E. destruct (collect n d w) as [a [P [B R]]].
 exists (a/3-3)%nat. unfold tag. replace (3*(a/3-3)+(9+r))%nat with a; [exact P|].
 pose proof (Nat.div_mod a 3 ltac:(lia)). pose proof (Nat.mod_upper_bound a 3 ltac:(lia)). lia.
Qed.

Theorem reference19_blank_halts : halts ref19 c0.
Proof.
 eapply halts_evstep; [|exact boot].
 destruct (pass 3 2 [1] 1 eq_refl) as [j1 P1].
 eapply halts_evstep; [|exact P1]. eapply halts_evstep; [|apply edge1].
 destruct (pass (j1+1) 0 [0;1;1] 2 eq_refl) as [j2 P2].
 eapply halts_evstep; [|exact P2]. eapply halts_evstep; [|apply edge2].
 destruct (pass (j2+2) 0 [1;1;1] 2 eq_refl) as [j3 P3].
 eapply halts_evstep; [|exact P3]. eapply halts_evstep; [|apply edge3].
 destruct (pass (j3+2) 2 [0;1] 1 eq_refl) as [j4 P4].
 eapply halts_evstep; [|exact P4]. eapply halts_evstep; [|apply edge4].
 destruct (pass (j4+1) 0 [0;1;0;1] 2 eq_refl) as [j5 P5].
 eapply halts_evstep; [|exact P5]. eapply halts_evstep; [|apply edge5].
 destruct (pass (j5+2) 0 [1;1;0;1] 2 eq_refl) as [j6 P6].
 eapply halts_evstep; [apply edge6|exact P6].
Qed.
Print Assumptions reference19_blank_halts.
