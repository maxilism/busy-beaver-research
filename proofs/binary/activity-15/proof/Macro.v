(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import Lia PeanoNat.
From BB8 Require BB14_M14_fw3x4 JZ_UB.
Module A := BB14_M14_fw3x4.
Module U := JZ_UB.
Notation G := U.f_wk.
Transparent A.f A.f_omega A.f_omega1.
Lemma iter_eq {X} n (g:X->X) x : A.iter n g x = U.iter n g x.
Proof. reflexivity. Qed.
Lemma g0 x : A.f_omega x = G 0 x.
Proof. reflexivity. Qed.
Lemma g1 x : A.f_omega1 x = G 1 x.
Proof. reflexivity. Qed.
Lemma it1 n x : A.iter n A.f_omega1 x = U.iter n (G 1) x.
Proof. reflexivity. Qed.
Opaque A.f A.f_omega A.f_omega1 A.W G U.f U.f_omega.
Lemma div_le a b : a/b <= a.
Proof. destruct b; [rewrite Nat.div_0_r; lia|apply Nat.div_le_upper_bound; lia]. Qed.
Lemma promote k j x : 0<x -> k<=j -> G k x <= G j x.
Proof. intros; apply U.f_wk_level_le; lia. Qed.
Lemma nest k i j x : 2<=x -> i<=k -> j<=k -> G i (G j x) <= G (S k) x.
Proof.
 intros. transitivity (G k (G k x)).
 - transitivity (G k (G j x)); [apply promote; pose proof (U.f_wk_id j x); lia|apply U.f_wk_mono, promote; lia].
 - change (U.iter 2 (G k) x <= G (S k) x). apply U.iter_wk_le; lia.
Qed.
Lemma bounce x p : 16<=x -> p+10<=x -> A.ub (G 0 x) (A.L_bounce_pb p).
Proof.
 intros. rewrite A.L_bounce_pb_unfold. split; cbn [fst snd].
 - pose proof (U.f_wk_id 0 x); lia.
 - rewrite <-g0. apply A.W_upper_omega; lia.
Qed.
Lemma kc x pb : 13<=x -> A.ub x pb -> A.ub (G 1 x) (A.Kc_full pb).
Proof. rewrite <-g1; apply A.Kc_full_upper. Qed.
Lemma bounce_kd x p m : 16<=x -> p+10<=x -> m<=x ->
 A.ub (G 3 x) (A.Kd_iter m (A.L_bounce_pb p)).
Proof.
 intros Hx Hp Hm. pose proof (U.f_wk_ge2 0 x ltac:(lia)) as Hd.
 pose proof (A.Kd_iter_upper m (G 0 x) _ ltac:(lia) (bounce x p Hx Hp)) as H.
 rewrite it1 in H. eapply A.ub_mono; [|exact H]. transitivity (G 2 (G 0 x)).
 - apply U.iter_wk_le; lia.
 - apply nest; lia.
Qed.
Lemma outer x pb : 16<=x -> A.ub x pb -> A.ub (G 4 x) (A.Outer_step pb).
Proof.
 intros Hx H. rewrite A.Outer_step_unfold. pose proof (kc x pb ltac:(lia) H) as K.
 destruct (A.Kc_full pb) as [p a]; destruct K as [P B]; cbn [fst snd] in P,B.
 pose proof (U.f_wk_id 1 x). eapply A.ub_mono; [apply (nest 3 3 1); lia|].
 apply bounce_kd; [lia|exact P|]. pose proof (div_le a 2); pose proof (div_le (a/2-1) 3); lia.
Qed.
Lemma loops_aux n x pb : 16<=x -> A.ub x pb ->
 A.ub (U.iter n (G 4) x) (A.iter n A.Outer_step pb).
Proof. intros Hx H. induction n; [exact H|]. cbn [A.iter U.iter]. apply outer; [|exact IHn]. pose proof (U.iter_ge _ (U.f_wk_id 4) n x); lia. Qed.
Lemma loops n x pb : 16<=x -> n<=x -> A.ub x pb -> A.ub (G 5 x) (A.iter n A.Outer_step pb).
Proof. intros. apply (A.ub_mono (U.iter n (G 4) x)); [apply U.iter_wk_le; lia|apply loops_aux; assumption]. Qed.
