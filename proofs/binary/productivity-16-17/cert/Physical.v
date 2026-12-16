(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import List Lia PeanoNat.
From BB8 Require Individual162 Individual172 G45Q16 G45Q17 BB16_G6 Compare45 Ceiling45.
From New18 Require Individual182 BB18_R4_5D.
Import ListNotations.

Module Phys16.
 Import BB8.Individual162. Module M := G45Q16.
 Local Open Scope nat_scope.
 Definition final1R (c:Q*tape) : option tape :=
   let '(q,(l,s,r)) := c in match q,s with
   | N, S0 => Some (move_right (l,S1,r)) | _, _ => None end.
 Definition tape_ones (t:tape) (n:nat) := exists (l r:list Sym) (s:Sym),
   t=(l *>const S0,s,r *>const S0) /\ n=M.count1 l+M.sym_val s+M.count1 r.
 Definition physical (table:TM) (n:nat) := exists c t, c0 -[table]->* c /\ halted table c /\ final1R c=Some t /\ tape_ones t n.
 Lemma lift table (slot_ok:forall q s, table(q,s)=None -> q=N /\ s=S0) c n :
   c0 -[table]->* c -> halted table c -> M.ones c n -> physical table (n+1).
 Proof. intros Run H (q & ls & rs & s & E & Cnt). subst c. cbn [halted] in H.
   destruct (slot_ok _ _ H) as [-> ->].
   eexists _,_. split;[exact Run|]. split;[exact H|]. split;[reflexivity|].
   destruct rs as [|a r]; [exists (S1::ls),(@nil Sym),S0 | exists (S1::ls),r,a];
   split; try reflexivity; cbn [M.count1 M.sym_val] in *; lia.
 Qed.
 Lemma slot_ok : forall q s, M.tm(q,s)=None -> q=N /\ s=S0.
 Proof. destruct q,s; cbn; intuition discriminate. Qed.
End Phys16.

Module Phys17.
 Import BB8.Individual172. Module M := G45Q17.
 Local Open Scope nat_scope.
 Definition final1R (c:Q*tape) : option tape :=
   let '(q,(l,s,r)) := c in match q,s with
   | N, S0 => Some (move_right (l,S1,r)) | _, _ => None end.
 Definition tape_ones (t:tape) (n:nat) := exists (l r:list Sym) (s:Sym),
   t=(l *>const S0,s,r *>const S0) /\ n=M.count1 l+M.sym_val s+M.count1 r.
 Definition physical (table:TM) (n:nat) := exists c t, c0 -[table]->* c /\ halted table c /\ final1R c=Some t /\ tape_ones t n.
 Lemma lift table (slot_ok:forall q s, table(q,s)=None -> q=N /\ s=S0) c n :
   c0 -[table]->* c -> halted table c -> M.ones c n -> physical table (n+1).
 Proof. intros Run H (q & ls & rs & s & E & Cnt). subst c. cbn [halted] in H.
   destruct (slot_ok _ _ H) as [-> ->].
   eexists _,_. split;[exact Run|]. split;[exact H|]. split;[reflexivity|].
   destruct rs as [|a r]; [exists (S1::ls),(@nil Sym),S0 | exists (S1::ls),r,a];
   split; try reflexivity; cbn [M.count1 M.sym_val] in *; lia.
 Qed.
 Lemma slot_ok : forall q s, M.tm(q,s)=None -> q=N /\ s=S0.
 Proof. destruct q,s; cbn; intuition discriminate. Qed.
End Phys17.

Module Phys18.
 Import New18.Individual182. Module M := BB18_R4_5D.
 Local Open Scope nat_scope.
 Definition final1R (c:Q*tape) : option tape :=
   let '(q,(l,s,r)) := c in match q,s with
   | K, S0 => Some (move_right (l,S1,r)) | _, _ => None end.
 Definition tape_ones (t:tape) (n:nat) := exists (l r:list Sym) (s:Sym),
   t=(l *>const S0,s,r *>const S0) /\ n=M.count1 l+M.sym_val s+M.count1 r.
 Definition physical (table:TM) (n:nat) := exists c t, c0 -[table]->* c /\ halted table c /\ final1R c=Some t /\ tape_ones t n.
 Lemma lift table (slot_ok:forall q s, table(q,s)=None -> q=K /\ s=S0) c n :
   c0 -[table]->* c -> halted table c -> M.ones c n -> physical table (n+1).
 Proof. intros Run H (q & ls & rs & s & E & Cnt). subst c. cbn [halted] in H.
   destruct (slot_ok _ _ H) as [-> ->].
   eexists _,_. split;[exact Run|]. split;[exact H|]. split;[reflexivity|].
   destruct rs as [|a r]; [exists (S1::ls),(@nil Sym),S0 | exists (S1::ls),r,a];
   split; try reflexivity; cbn [M.count1 M.sym_val] in *; lia.
 Qed.
 Lemma slot_ok : forall q s, M.tm(q,s)=None -> q=K /\ s=S0.
 Proof. destruct q,s; cbn; intuition discriminate. Qed.
End Phys18.
Local Open Scope nat_scope.
Lemma new_pair : G45Q16.X45 mod 9=2 -> exists s t,
  Phys16.physical G45Q16.tm s /\ Phys17.physical G45Q17.tm t /\ s+1<t.
Proof. intro H. destruct (Compare45.comparison H) as (j&i&(A&B&C)&(D&E&F)&I&_).
 exists ((2*j+2)+1),((2*i+2)+1). split; [exact (Phys16.lift _ Phys16.slot_ok _ _ A B C)|].
 split;[exact (Phys17.lift _ Phys17.slot_ok _ _ D E F)|lia]. Qed.
Lemma upper_pair : G45Q16.X45 mod 9=2 -> exists s t,
  Phys17.physical G45Q17.tm s /\ Phys18.physical BB18_R4_5D.tm t /\ s+1<t.
Proof. rewrite Compare45.xx. intro H. destruct (Ceiling45.orders_18 H) as (j&n&(A&B&C)&(c&D&E&F)&I).
 exists ((2*j+2)+1),(n+1). split; [exact (Phys17.lift _ Phys17.slot_ok _ _ A B C)|].
 split; [exact (Phys18.lift _ Phys18.slot_ok _ _ D E F)|lia]. Qed.
Print Assumptions new_pair. Print Assumptions upper_pair.
