(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import List PeanoNat Lia.
From BB8 Require Individual162 Individual172 BB16_G6 BB16_G6_cmp JZ_UB G45Q16 G45Q17 Compare45.
From Predecessors Require BB16_J16_w2 BB17_J17_w2_champ.
From Cert Require Residue Physical.
Import ListNotations.
Local Open Scope nat_scope.
Module B := BB16_G6. Module C := BB16_G6_cmp. Module U := JZ_UB.
Module A := BB16_J16_w2. Module V := BB17_J17_w2_champ.
Definition threshold := U.f_w2 (U.iter 4 U.f_omega (U.f 15 2)).
(* The following equalities identify the arithmetic functions by conversion. *)
Transparent A.G A.Gk A.hoc A.ho A.hc A.h A.iter V.G V.Gk V.hoc V.ho V.h V.hc V.iter.
Transparent B.G B.Gk B.hoc B.ho B.hc B.h B.iter C.K_hoc C.K_ho C.K_G C.K_Gk.
Lemma ag : A.G=B.G. Proof. reflexivity. Qed.
Lemma au : A.hoc=B.hoc. Proof. reflexivity. Qed.
Lemma vg n a : V.iter n V.G a=B.iter n C.K_G a. Proof. reflexivity. Qed.
Lemma vu : V.hoc=C.K_hoc. Proof. reflexivity. Qed.
Opaque threshold A.G A.hoc V.G V.hoc V.iter B.G B.hoc B.iter C.K_hoc C.K_G.
Strategy opaque [threshold A.G A.hoc V.G V.hoc V.iter B.G B.hoc B.iter C.K_hoc C.K_G].
Module J16.
 Import BB8.Individual162. Module Old := A. Module P := Physical.Phys16.
 (* O0 is 1RZ in the published table. Count the ones after the write and move. *)
 Definition score v := exists l r, c0 -[Old.tm]->* (O,(l,S0,r)) /\
   halted Old.tm (O,(l,S0,r)) /\ P.tape_ones (move_right (l,S1,r)) v.
 Lemma only_slot : forall q s, Old.tm(q,s)=None -> q=O /\ s=S0.
 Proof. destruct q,s; cbn; intuition discriminate. Qed.
 Lemma move_final c n : c0 -[Old.tm]->* c -> halted Old.tm c -> Old.ones c n -> score (n+1).
 Proof. intros Run H (q & ls & rs & s & E & Cnt). subst c. cbn [halted] in H.
  destruct (only_slot _ _ H) as [-> ->].
  exists (ls *> const S0),(rs *> const S0). split; [exact Run|]. split; [exact H|].
  change (n=P.M.count1 ls+P.M.sym_val S0+P.M.count1 rs) in Cnt.
  destruct rs as [|a r]; [exists (S1::ls),(@nil Sym),S0 | exists (S1::ls),r,a];
    split; try reflexivity; cbn [P.M.count1 P.M.sym_val] in *; lia.
 Qed.
 Lemma upper : exists p, score p /\ p<=threshold.
 Proof. destruct Old.score_exact as (k&q&a&j&c&H1&H2&H3&H4&Run&Halt&Count).
  exists (2*j+4+1). split; [exact (move_final _ _ Run Halt Count)|].
  rewrite ag in H1,H3. rewrite au in H3. exact (Nat.le_trans _ _ _ (C.J16_count_ub k a j H3 H4) (U.f_w2_mono _ _ (C.J16_Z_ub _ H1))). Qed.
End J16.
Module J17.
 Import BB8.Individual172. Module Old := V. Module P := Physical.Phys17.
 (* O0 is 1RZ in the published table. Count the ones after the write and move. *)
 Definition score v := exists l r, c0 -[Old.tm]->* (O,(l,S0,r)) /\
   halted Old.tm (O,(l,S0,r)) /\ P.tape_ones (move_right (l,S1,r)) v.
 Lemma only_slot : forall q s, Old.tm(q,s)=None -> q=O /\ s=S0.
 Proof. destruct q,s; cbn; intuition discriminate. Qed.
 Lemma move_final c n : c0 -[Old.tm]->* c -> halted Old.tm c -> Old.ones c n -> score (n+1).
 Proof. intros Run H (q & ls & rs & s & E & Cnt). subst c. cbn [halted] in H.
  destruct (only_slot _ _ H) as [-> ->].
  exists (ls *> const S0),(rs *> const S0). split; [exact Run|]. split; [exact H|].
  change (n=P.M.count1 ls+P.M.sym_val S0+P.M.count1 rs) in Cnt.
  destruct rs as [|a r]; [exists (S1::ls),(@nil Sym),S0 | exists (S1::ls),r,a];
    split; try reflexivity; cbn [P.M.count1 P.M.sym_val] in *; lia.
 Qed.
 Lemma upper : exists p, score p /\ p<=threshold.
 Proof. destruct Old.score_exact as (k&q&a&j&c&H1&H2&H3&H4&Run&Halt&Count).
  exists (2*j+4+1). split; [exact (move_final _ _ Run Halt Count)|].
  rewrite vg in H1. rewrite vu in H3. exact (Nat.le_trans _ _ _ (C.J17_count_ub k q a j H2 H3 H4) (U.f_w2_mono _ _ (C.J17_Z_ub _ _ H1 H2))). Qed.
End J17.
Lemma g6_lower k j : B.iter 6 B.G 5+4=3*k -> B.hoc 0 k 5+2*k+2=3*S j -> threshold<2*j+2.
Proof. intros H E. pose proof (B.bound_gen _ _ _ _ _ B.Y0_ge2 B.G6_5_bound H eq_refl E) as L.
 rewrite C.G6_f, C.G6_iter, (U.iter_ext B.f_omega U.f_omega C.G6_f_omega), C.G6_f_w2 in L. exact L. Qed.
Lemma final_order p q u b j i : p<=u -> q<=u -> u<2*b+2 -> 2*b+3<2*j+3 ->
 (2*j+3)+1<2*i+3 -> p<(2*j+2)+1 /\ q<(2*j+2)+1 /\ (2*j+2)+1+1<(2*i+2)+1.
Proof. intros; lia. Qed.
Theorem named_predecessors : exists p q s t,
 J16.score p /\ J17.score q /\ Physical.Phys16.physical G45Q16.tm s /\ Physical.Phys17.physical G45Q17.tm t /\
 p<s /\ q<s /\ s+1<t.
Proof. destruct J16.upper as (p&Hp&Up). destruct J17.upper as (q&Hq&Uq).
 destruct Residue.improves as (j&i&(R&H&Cnt)&(R'&H'&Cnt')&Gap&_&G6).
 destruct B.run as (k&v&a&b&E&_&F&K&_). subst a. specialize (G6 k b E K). pose proof (g6_lower k b E K) as L.
 exists p,q,((2*j+2)+1),((2*i+2)+1). split; [exact Hp|]. split;[exact Hq|].
 split; [exact (Physical.Phys16.lift _ Physical.Phys16.slot_ok _ _ R H Cnt)|].
 split; [exact (Physical.Phys17.lift _ Physical.Phys17.slot_ok _ _ R' H' Cnt')|].
 exact (final_order p q threshold b j i Up Uq L G6 Gap).
Qed.
Print Assumptions named_predecessors.
