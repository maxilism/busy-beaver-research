(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import List PeanoNat Lia.
From BB8 Require Individual162 Individual172 BB16_G6 G45Q16 G45Q17 Compare45 Ceiling45.
From Historical Require BB16_G6_S BB17_G12 BB17_G12_S.
From New18 Require BB18_R4_5D.
From Cert Require Import Physical.
Local Open Scope nat_scope.
Module B := BB16_G6. Module O := BB17_G12.
Module M := G45Q16. Module N := G45Q17. Module D := BB18_R4_5D.
Module OS := BB17_G12_S. Module BS := BB16_G6_S.
Lemma plus3 j : 2*j+3=(2*j+2)+1. Proof. lia. Qed.
Module Old16.
 Import BB8.Individual162.
 Lemma slot : forall q s, BS.tmS(q,s)=None -> q=N /\ s=S0. Proof. destruct q,s; cbn;intuition discriminate. Qed.
 Lemma slotB : forall q s, B.tm(q,s)=None -> q=N /\ s=S0. Proof. destruct q,s; cbn;intuition discriminate. Qed.
 Lemma witness : exists k j, B.iter 6 B.G 5 + 4=3*k /\ B.hoc 0 k 5 + 2*k + 2=3*S j /\ Phys16.physical B.tm (2*j+3) /\ Phys16.physical BS.tmS (2*j+3).
 Proof. destruct B.run as (k&q&a&j&K&Q&A&J&Run).
   destruct (BS.run_sim_gen _ _ _ _ (eq_sym (B.iter_ho0_G 6 5)) K A J) as (s1&s2&T&H1&H2).
   exists k,j. rewrite <-A. rewrite plus3. split;[exact K|]. split;[exact J|]. split.
   - exact (Phys16.lift _ slotB _ _ Run (B.Hc_halted j) (B.ones_Hc j)).
   - eapply Phys16.lift; [exact slot|eapply without_counter;exact H2|exact (BS.Hc_halted_S j)|exact (B.ones_Hc j)]. Qed.
End Old16.
Transparent B.G B.Gk B.h B.hc B.ho B.hoc B.iter O.G O.Gk O.h O.hc O.ho O.hoc O.iter.
Lemma it : @O.iter nat=@B.iter nat. Proof. reflexivity. Qed.
Lemma g : O.G=B.G. Proof. reflexivity. Qed.
Lemma hc : O.hoc=B.hoc. Proof. reflexivity. Qed.
Lemma moveG n x : O.iter n O.G x=B.iter n B.G x. Proof. rewrite it,g;reflexivity. Qed.
Opaque O.iter B.iter O.G B.G O.hoc B.hoc. Strategy opaque [O.iter B.iter O.G B.G O.hoc B.hoc].
Module Old17.
 Import BB8.Individual172.
 Lemma slot : forall q s, OS.tmS(q,s)=None -> q=N /\ s=S0. Proof. destruct q,s; cbn;intuition discriminate. Qed.
 Lemma slotB : forall q s, O.tm(q,s)=None -> q=N /\ s=S0. Proof. destruct q,s; cbn;intuition discriminate. Qed.
 Lemma witness : exists k j, B.iter 12 B.G 5 + 7=3*k /\ B.hoc 0 k 2 + 2*k + 4=3*S j /\ Phys17.physical O.tm (2*j+3) /\ Phys17.physical OS.tmS (2*j+3).
 Proof. destruct O.run as (k&q&a&j&K&Q&A&J&Run).
   destruct (OS.run_sim_gen _ _ _ _ _ (eq_sym (O.iter_ho0_G 12 5)) K Q A J) as (s1&s2&T&H1&H2).
   exists k,j. rewrite <-moveG,<-hc,<-A. rewrite plus3. split;[exact K|]. split;[exact J|]. split.
   - exact (Phys17.lift _ slotB _ _ Run (O.Hc_halted j) (O.ones_Hc j)).
   - eapply Phys17.lift; [exact slot|eapply without_counter;exact H2|exact (OS.Hc_halted_S j)|exact (O.ones_Hc j)]. Qed.
End Old17.
Definition ordered_scores := exists old16 old17 s16 s17 s18,
  Phys16.physical B.tm old16 /\ Phys16.physical BS.tmS old16 /\
  Phys17.physical O.tm old17 /\ Phys17.physical OS.tmS old17 /\
  Phys16.physical M.tm s16 /\ Phys17.physical N.tm s17 /\ Phys18.physical D.tm s18 /\
  old16<s16 /\ old17<s16 /\ s16+1<s17 /\ s17+1<s18.
Lemma chain (H:M.X45 mod 9=2) : ordered_scores.
Proof.
 destruct Old16.witness as (l0 & b & K0 & J0 & T0 & S0).
 destruct Old17.witness as (l1 & d & K1 & J1 & T1 & S1).
 destruct (M.conditional_score H) as (k & j & K & J & Run & Hlt & Count).
 rewrite Compare45.xx in H. destruct (N.conditional_score H) as (l & i & L & I & Run' & Hlt' & Count').
 pose proof (Phys16.lift _ Phys16.slot_ok _ _ Run Hlt Count) as T.
 pose proof (Phys17.lift _ Phys17.slot_ok _ _ Run' Hlt' Count') as T'.
 rewrite <- !plus3 in T,T'. rewrite Compare45.mU in J. rewrite Compare45.nU in I.
 pose proof (Ceiling45.capR _ _ L I) as Cap. rewrite <- Compare45.xx in L.
 destruct D.sigma_lower_bound as (c & n & R18 & H18 & O18 & LB).
 pose proof (Phys18.lift _ Phys18.slot_ok _ _ R18 H18 O18) as T18.
 exists (2*b+3),(2*d+3),(2*j+3),(2*i+3),(n+1).
 split; [exact T0|]. split;[exact S0|]. split;[exact T1|]. split;[exact S1|]. split;[exact T|]. split;[exact T'|]. split;[exact T18|].
 split; [exact (Compare45.beats_old16_formula _ _ k j l0 b Compare45.old6_gap K K0 J J0)|].
 split; [exact (Compare45.beats_old17_formula _ _ k j l1 d Compare45.old12_gap K K1 J J1)|].
 split; [exact (Compare45.three _ k j l i K L J I)|].
 set (v:=D.f_w2 (D.f_w2 (D.f_wk 13 11))) in LB.
 exact (Ceiling45.finish_bound i n _ v _ _ Cap (D.f_w2_mono _ _ (D.f_w2_mono _ _ Ceiling45.seed)) (D.f_w2_id v) (D.f_w2_id (D.f_w2 v)) LB).
Qed.
Print Assumptions chain.
