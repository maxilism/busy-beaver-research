(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import ZArith List Lia Ring.
Import ListNotations.
Open Scope Z_scope.

Fixpoint ev (p:list Z) z := match p with []=>0 | a::l=>a+z*ev l z end.
Fixpoint plusp (p q:list Z) := match p,q with [],_=>q | _,[]=>p | a::l,b::k=>(a+b)::plusp l k end.
Definition scal a (p:list Z) := map (Z.mul a) p.
Fixpoint prod (p q:list Z) := match p with []=>[] | a::l=>plusp (scal a q) (0::prod l q) end.
Fixpoint compose (p q:list Z) := match p with []=>[] | a::l=>plusp [a] (prod q (compose l q)) end.
Lemma plus_ev p q z : ev (plusp p q) z=ev p z + ev q z.
Proof. revert q; induction p as [|a p IH]; intros [|b q]; cbn; try ring. rewrite IH; ring. Qed.
Lemma scal_ev a p z : ev (scal a p) z=a*ev p z.
Proof. unfold scal; induction p; cbn [map ev]; try rewrite IHp; ring. Qed.
Lemma prod_ev p q z : ev (prod p q) z=ev p z*ev q z.
Proof. induction p; [cbn;ring|]. cbn [prod]; rewrite plus_ev,scal_ev; cbn [ev]; rewrite IHp; ring. Qed.
Lemma comp_ev p q z : ev (compose p q) z=ev p (ev q z).
Proof. induction p; [reflexivity|]. cbn [compose]; rewrite plus_ev,prod_ev; cbn [ev]; rewrite IHp; ring. Qed.
Definition cplus a p := plusp [a] p.
Lemma cplus_ev a p z : ev (cplus a p) z=a+ev p z.
Proof. unfold cplus; rewrite plus_ev; cbn [ev]; ring. Qed.
Definition checks (m:Z) (p q:list Z) := forallb (fun a => (a mod m =? 0)) (plusp p (scal (-1) q)).
Lemma null_ev m p z : forallb (fun a => (a mod m =? 0)) p=true -> (m | ev p z).
Proof. destruct (Z.eq_dec m 0) as [->|N].
- induction p; cbn [forallb ev]; [intros; exists 0;ring|]. rewrite Bool.andb_true_iff,Z.eqb_eq,Zmod_0_r. intros [-> H]; destruct (IHp H) as [k ->]; exists 0;ring.
- induction p as [|a p IH]; [intros;exists 0;cbn [ev];ring|]. cbn [forallb]; rewrite Bool.andb_true_iff, Z.eqb_eq; intros [A B]. apply Z.mod_divide in A; [|exact N]. destruct A as [k A], (IH B) as [l H]; exists (k+z*l); cbn [ev]; rewrite A,H;ring. Qed.
Lemma checks_ok m p q z : checks m p q=true -> (m | ev p z-ev q z).
Proof. intro H; apply (null_ev _ _ z) in H; rewrite plus_ev,scal_ev in H; replace (ev p z-ev q z) with (ev p z+ -1*ev q z) by ring; exact H. Qed.
Lemma ev_shift p z k m : (m | ev p (z+k*m) - ev p z).
Proof. induction p as [|a p [l IH]]; [exists 0;cbn;ring|]. exists (z*l+k*ev p (z+k*m)); cbn [ev]; nia. Qed.
