(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import ZArith List Lia Ring.
From Disk Require Export Poly.
Import ListNotations. Open Scope Z_scope.
Definition cons0 a (l:list Z) := match l with []=>if Z.eqb a 0 then [] else [a] | _=>a::l end.
Fixpoint norm m (p:list Z) := match p with []=>[] | a::l=>cons0 (a mod m) (norm m l) end.
Fixpoint subst m (p q:list Z) := match p with []=>[] | a::l=>norm m (cplus a (prod q (subst m l q))) end.
Lemma ev_cons0 a l z : ev (cons0 a l) z=a+z*ev l z.
Proof. destruct l;cbn [cons0]; [destruct (a=?0) eqn:H|]; try reflexivity. apply Z.eqb_eq in H;subst;cbn [ev];ring. Qed.
Lemma norm_ev m p z (N:m<>0) : (m | ev (norm m p) z-ev p z).
Proof. induction p as [|a p [k IH]];[exists 0;cbn [norm ev];ring|]. cbn [norm ev]; rewrite ev_cons0, Zmod_eq_full by exact N; exists (z*k-a/m); nia. Qed.
Lemma subst_ev m p q z (N:m<>0) : (m | ev (subst m p q) z-ev p (ev q z)).
Proof. induction p as [|a p [k IH]];[exists 0;cbn [subst ev];ring|]. cbn [subst ev]; destruct (norm_ev m (cplus a (prod q (subst m p q))) z N) as [t H]; rewrite cplus_ev,prod_ev in H;exists (t+ev q z*k); nia. Qed.
