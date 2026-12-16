(* The list of arguments ds encodes positive run lengths map S ds. *)
From New18 Require Import Individual182.
From Coq Require Import Lia PeanoNat List.
Require Import Core Halt.
Import ListNotations.
Set Default Goal Selector "!".
Local Close Scope sym_scope.
Local Open Scope nat_scope.
Definition weight := fold_right Nat.add 0.

Lemma co_entry : forall a r, exists b, CO a r ==> G0 b r /\ 2<=b /\
 (b+1) mod 3 = a mod 3.
Proof.
 intros [|[|[|[|a]]]] r.
 - exists 5. split; [unfold CO,G0; do 15 step; finish|auto].
 - exists 3. split; [unfold CO,G0; do 8 step; finish|auto].
 - exists 7. split; [unfold CO,G0; do 35 step; finish|split; [lia|reflexivity]].
 - exists 11. split; [unfold CO,G0; do 66 step; finish|split; [lia|reflexivity]].
 - exists (H (a+2)). replace (S (S (S (S a)))) with ((a+2)+2) by lia.
   split; [apply ref_CO_H; lia|]. split; [pose proof (H_ge (a+2) ltac:(lia));lia|].
   rewrite <- Nat.Div0.add_mod_idemp_l, H_mod3 by lia.
   rewrite Nat.Div0.add_mod_idemp_l. f_equal. lia.
Qed.

Lemma drain : forall ds m a r, 2<=a -> exists N,
 G0 a (rl (repeat 1 m ++ map S ds) (S0 >> r)) ==> G1 N r /\
 N mod 3 = (a + weight ds + 2*(m+length ds)+1) mod 3.
Proof.
 induction ds as [|d ds IH]; intros m a r B.
 - exists (a+2*m+1). rewrite app_nil_r. split; [apply Roro_G0_exit; assumption|].
   cbn [weight fold_right length]. f_equal. lia.
 - set (b:=iter d (U m) a). destruct (iter_prop d m a B) as [P R]. fold b in P,R.
   destruct (IH (S m) b r ltac:(lia)) as [N [Path Mod]]. exists N. split.
   + cbn [map]. replace (repeat 1 m ++ S d :: map S ds) with ((repeat 1 m ++ [S d]) ++ map S ds) by (rewrite <- app_assoc; reflexivity).
     rewrite rl_app. eapply evstep_trans; [apply Roro_G0_U; exact B|]. rewrite <- rl_app. exact Path.
   + rewrite Mod. change (weight (d::ds)) with (d+weight ds). simpl length.
     replace (b+weight ds+2*(S m+length ds)+1) with (b+(weight ds+2*(S m+length ds)+1)) by lia.
     rewrite <- Nat.Div0.add_mod_idemp_l, R, Nat.Div0.add_mod_idemp_l. f_equal. lia.
Qed.

Definition EX N r := (S1 >> const S0) {{I}}> (S0 >> [S1]^^N *> S0 >> r).
Theorem phi : forall a ds r, exists N,
 CO a (rl (map S ds) (S0 >> r)) ==> EX N r /\
 (N + length ds) mod 3 = (a + weight ds) mod 3.
Proof.
 intros. destruct (co_entry a (rl (map S ds) (S0 >> r))) as [b [P [B R]]].
 destruct (drain ds 0 b r B) as [N [T M]]. exists N. split.
 - follow P. follow T. unfold EX,G1. step. finish.
 - rewrite <- Nat.Div0.add_mod_idemp_l, M, Nat.Div0.add_mod_idemp_l.
   replace (b+weight ds+2*(0+length ds)+1+length ds) with ((b+1+weight ds)+length ds*3) by lia.
   rewrite Nat.Div0.mod_add, <- Nat.Div0.add_mod_idemp_l, R, Nat.Div0.add_mod_idemp_l. reflexivity.
Qed.
Print Assumptions phi.
