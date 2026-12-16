(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import Lia PeanoNat.
From BB8 Require Import Macro.
Local Notation G := U.f_wk.
(* One tick denotes one application of G_5. *)
Definition cap n := U.iter n (G 5) 38.
Lemma cap0 : cap 0 = 38. Proof. reflexivity. Qed.
Lemma tick n : cap (S n) = G 5 (cap n). Proof. reflexivity. Qed.
Lemma floor38 n : 38 <= cap n. Proof. apply U.iter_ge, U.f_wk_id. Qed.
Opaque cap G A.W A.f A.f_omega A.Kc_full A.Outer_step A.Kd_iter A.L_bounce_pb.
Lemma double n : 2*cap n <= cap (S n).
Proof. rewrite tick. apply U.f_wk_ge2. pose proof (floor38 n); lia. Qed.
Lemma raise_tick k n : k<=5 -> G k (cap n)<=cap (S n).
Proof. rewrite tick; apply promote. pose proof (floor38 n); lia. Qed.
Local Notation B := A.ub.
Lemma ct n pb : B (cap n) pb -> B (cap (S n)) (A.Kc_full pb).
Proof. intros. eapply A.ub_mono; [apply (raise_tick 1); lia|apply kc; [pose proof (floor38 n); lia|assumption]]. Qed.
Lemma ot n pb : B (cap n) pb -> B (cap (S n)) (A.Outer_step pb).
Proof. intros. eapply A.ub_mono; [apply (raise_tick 4); lia|apply outer; [pose proof (floor38 n); lia|assumption]]. Qed.
Lemma bt n p : p+10<=cap n -> B (cap (S n)) (A.L_bounce_pb p).
Proof. intros. eapply A.ub_mono; [apply (raise_tick 0); lia|apply bounce; [pose proof (floor38 n); lia|assumption]]. Qed.
Lemma kt n p m : p+10<=cap n -> m<=cap n -> B (cap (S n)) (A.Kd_iter m (A.L_bounce_pb p)).
Proof. intros. eapply A.ub_mono; [apply (raise_tick 3); lia|apply bounce_kd; [pose proof (floor38 n); lia|assumption|assumption]]. Qed.
Lemma wt n p b : p+1<=cap n -> b+10<=cap n -> A.W p b+10<=cap (S n).
Proof. intros. transitivity (G 0 (cap n)); [rewrite <-g0; apply A.W_upper_omega; [pose proof (floor38 n); lia|assumption|assumption]|apply raise_tick; lia]. Qed.
Lemma ltick n e pb : e<=cap n -> B (cap n) pb -> B (cap (S n)) (A.iter e A.Outer_step pb).
Proof. rewrite tick; intros. apply loops; [pose proof (floor38 n); lia|assumption|assumption]. Qed.
Transparent A.E0 A.pb_L1_0.
Lemma boot : A.E0<=cap 2 /\ B (cap 2) A.pb_L1_0.
Proof.
 pose proof (wt 0 5 1 ltac:(rewrite cap0;lia) ltac:(rewrite cap0;lia)) as H5.
 pose proof (wt 0 6 3 ltac:(rewrite cap0;lia) ltac:(rewrite cap0;lia)) as H6.
 unfold A.E0,A.pb_L1_0. pose proof (double 1). pose proof (div_le (A.W 5 1) 2).
 pose proof (Nat.div_mod (A.W 6 3) 2 ltac:(lia)). pose proof (floor38 1).
 split; [lia|apply (bt 1); lia].
Qed.
Transparent A.Trans1_E A.Trans1_pb A.Trans2_E A.Trans2_pb A.Trans3_E A.Trans3_pb A.Trans4_pa_final.
Lemma t1 n pb : B (cap n) pb -> A.Trans1_E pb<=cap (S (S (S (S (S n))))) /\ B (cap (S (S (S (S (S n)))))) (A.Trans1_pb pb).
Proof.
 intros H. pose proof (ct _ _ (ot _ _ H)) as K.
 change (B (cap (S (S n))) (A.Trans1_pa2 pb)) in K.
 unfold A.Trans1_E,A.Trans1_pb,A.Trans1_b_end. destruct (A.Trans1_pa2 pb) as [p a].
 set (i:=S (S n)) in *. destruct K as [P A0]; cbn [fst snd] in *.
 pose proof (double i); pose proof (double (S i)); pose proof (double (S (S i))); pose proof (floor38 i).
 pose proof (wt (S i) p (a+4) ltac:(lia) ltac:(lia)) as Hw1.
 pose proof (wt (S (S i)) p _ ltac:(lia) Hw1) as Hw2.
 pose proof (div_le (A.W p (A.W p (a+4))) 2). split; [lia|apply bt; lia].
Qed.
Lemma t2 n pb : B (cap n) pb -> A.Trans2_E pb<=cap (S(S(S(S(S n))))) /\ B (cap (S(S(S(S(S n)))))) (A.Trans2_pb pb).
Proof.
 intros H. pose proof (ct _ _ H) as K. change (B (cap (S n)) (A.Trans2_pa1 pb)) in K.
 assert (K2 : B (cap (S(S n))) (A.Trans2_pba pb)).
 { unfold A.Trans2_pba. destruct (A.Trans2_pa1 pb) as [p a]. destruct K as [P Q]; cbn [fst snd] in *.
   apply kt; [exact P|]. pose proof (div_le a 2); pose proof (div_le (a/2+2) 3); lia. }
 assert (K3 : B (cap (S(S(S n)))) (A.Trans2_pbb pb)).
 { unfold A.Trans2_pbb. destruct (A.Trans2_pba pb) as [p a]. destruct K2 as [P Q]; cbn [fst snd] in *.
   apply kt; [exact P|]. pose proof (div_le a 2); pose proof (div_le (a/2-2) 3); lia. }
 pose proof (ct _ _ K3) as K4. change (B (cap (S(S(S(S n))))) (A.Trans2_pa2 pb)) in K4.
 unfold A.Trans2_E,A.Trans2_pb. destruct K4 as [P Q]. set (i:=S(S(S(S n)))) in *.
 pose proof (double i). pose proof (div_le (snd (A.Trans2_pa2 pb)) 2). split; [lia|apply bt; lia].
Qed.
Lemma t3 n pb : B (cap n) pb -> A.Trans3_E pb<=cap (S(S n)) /\ B (cap (S(S n))) (A.Trans3_pb pb).
Proof. intros H. pose proof (ct _ _ H) as K. change (B (cap (S n)) (A.Trans3_pa1 pb)) in K.
 unfold A.Trans3_E,A.Trans3_pb. destruct K as [P Q]. pose proof (double (S n)); pose proof (div_le (snd (A.Trans3_pa1 pb)) 2). split; [lia|apply bt; lia]. Qed.
Lemma t4 n pb : B (cap n) pb -> B (cap (S(S n))) (A.Trans4_pa_final pb).
Proof. intros H; exact (ct _ _ (ot _ _ H)). Qed.
Opaque A.pb_L1_0 A.E0 A.Trans1_pb A.Trans1_E A.Trans2_pb A.Trans2_E A.Trans3_pb A.Trans3_E A.Trans4_pa_final.
Transparent A.pb_L1_end A.E1 A.pb_L2_0 A.pb_L2_end A.E2 A.pb_L3_0 A.pb_L3_end A.E3 A.pb_L4_0 A.pb_L4_end A.pa_final.
Lemma final_pair : B (cap 20) A.pa_final.
Proof.
 destruct boot as [e0 b0]. pose proof (ltick _ _ _ e0 b0) as l1.
 destruct (t1 _ _ l1) as [e1 b1]. pose proof (ltick _ _ _ e1 b1) as l2.
 destruct (t2 _ _ l2) as [e2 b2]. pose proof (ltick _ _ _ e2 b2) as l3.
 destruct (t3 _ _ l3) as [e3 b3]. change (A.E3 <= cap 17) in e3.
 exact (t4 _ _ (ltick 17 (A.E3-1) _ ltac:(lia) b3)).
Qed.
Opaque A.pa_final.
Theorem exact_upper : A.N_final + 1 < G 6 38.
Proof. destruct final_pair as [P Q]. unfold A.N_final.
 apply (Nat.lt_le_trans _ (cap 21)); [pose proof (double 20); lia|].
 Transparent cap. unfold cap. apply U.iter_wk_le; lia.
Qed.
Print Assumptions exact_upper.
