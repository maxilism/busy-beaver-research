(* maxilism | CC BY 4.0 *)
(** Signed congruences and a binary modular power evaluator. *)
From Coq Require Import ZArith Lia Ring.
Open Scope Z_scope.
Set Default Goal Selector "!".

Definition C m x y := exists q:Z, x=y+m*q.
Lemma reflC m x : C m x x.
Proof. exists 0. ring. Qed.
Lemma symC m x y : C m x y -> C m y x.
Proof. intros [q E]. exists (-q). rewrite E. ring. Qed.
Lemma transC m x y z : C m x y -> C m y z -> C m x z.
Proof. intros [q E] [r F]. exists (q+r). rewrite E,F. ring. Qed.
Lemma addC m x x' y y' : C m x x' -> C m y y' -> C m (x+y) (x'+y').
Proof. intros [q E] [r F]. exists (q+r). rewrite E,F. ring. Qed.
Lemma subC m x x' y y' : C m x x' -> C m y y' -> C m (x-y) (x'-y').
Proof. intros [q E] [r F]. exists (q-r). rewrite E,F. ring. Qed.
Lemma mulC m x x' y y' : C m x x' -> C m y y' -> C m (x*y) (x'*y').
Proof. intros [q E] [r F]. exists (q*y+r*x'). rewrite E,F. ring. Qed.
Lemma powC m x x' a : 0<=a -> C m x x' -> C m (x^a) (x'^a).
Proof.
  intros A D. revert a A. apply Z.le_ind.
  - intros ? ? ->. reflexivity.
  - rewrite !Z.pow_0_r. apply reflC.
  - intros k K I. rewrite !Z.pow_succ_r by assumption. apply mulC; assumption.
Qed.
Lemma timesC d m x y : C m x y -> C (d*m) (d*x) (d*y).
Proof. intros [q E]. exists q. rewrite E. ring. Qed.
Lemma cancelC d m x y : d<>0 -> C (d*m) (d*x) (d*y) -> C m x y.
Proof. intros H [q E]. exists q. apply (Z.mul_cancel_l _ _ d H). rewrite E. ring. Qed.
Lemma thinC d m x y : C (d*m) x y -> C m x y.
Proof. intros [q E]. exists (d*q). rewrite E. ring. Qed.
Lemma reduceC i j x y : 0<=i<=j -> C (5^j) x y -> C (5^i) x y.
Proof.
  intros B. replace j with (j-i+i) by lia. rewrite Z.pow_add_r by lia. apply thinC.
Qed.
Lemma pow5C i j x y : 0<=i -> 0<=j -> C (5^j) x y -> C (5^(i+j)) (5^i*x) (5^i*y).
Proof. intros I J. rewrite Z.pow_add_r by lia. apply timesC. Qed.
Lemma coprimeC m d x y : Z.gcd m d=1 -> C m (d*x) (d*y) -> C m x y.
Proof.
  intros G [q E]. assert (F: (m | d*(x-y))) by (exists q; rewrite Z.mul_sub_distr_l,E;ring).
  destruct (Z.gauss _ _ _ F G) as [p P]. exists p. lia.
Qed.
Lemma unitC k d x y : 0<=k -> Z.gcd 5 d=1 -> C (5^k) (d*x) (d*y) -> C (5^k) x y.
Proof.
  intros K D. revert k K x y. apply (Z.le_ind (fun k=>forall x y,C (5^k) (d*x) (d*y) -> C (5^k) x y)).
  - intros ? ? ->. reflexivity.
  - intros x y _. exists (x-y). rewrite Z.pow_0_r. ring.
  - intros k K IHk x y [q E]. rewrite Z.pow_succ_r in E |- * by assumption.
    assert (G:C 5 (d*x) (d*y)) by (exists (5^k*q);rewrite E;ring).
    destruct (coprimeC _ _ _ _ D G) as [p P].
    assert (H:C (5^k) (d*p) (d*0)).
    { exists q. apply (Z.mul_cancel_l _ _ 5 ltac:(lia)).
      rewrite P in E. replace (5*(d*p)) with (d*(y+5*p)-d*y) by ring. rewrite E. ring. }
    destruct (IHk _ _ H) as [t T]. exists t. rewrite P,T. ring.
Qed.
Lemma modC m x : m<>0 -> C m x (x mod m).
Proof. intros H. exists (x/m). rewrite Z.mod_eq by assumption. ring. Qed.
Lemma numC m x y : m<>0 -> (x-y) mod m=0 -> C m x y.
Proof. intros H A. apply Z.mod_divide in A as [q E];[exists q;lia|assumption]. Qed.
Ltac calcC := apply numC;vm_compute;congruence.

Fixpoint binpow (m x:Z) (e:positive) : Z :=
  match e with
  | xH => x mod m
  | xO t => let y:=binpow m x t in (y*y) mod m
  | xI t => let y:=binpow m x t in (y*y*x) mod m
  end.
Definition mp (m x a:Z) :=
  match a with Zpos t => binpow m x t | Z0 => 1 | Zneg _ => 0 end.
Lemma binpowC m x t : m<>0 -> C m (x^(Zpos t)) (binpow m x t).
Proof.
  intros H. induction t as [t I|t I|].
  - rewrite Pos2Z.inj_xI. replace (2*Zpos t) with (Zpos t + Zpos t) by lia.
    rewrite !Z.pow_add_r by lia. rewrite Z.pow_1_r. cbn [binpow].
    eapply transC;[|apply modC;exact H]. apply mulC;[apply mulC;assumption|apply reflC].
  - rewrite Pos2Z.inj_xO. replace (2*Zpos t) with (Zpos t + Zpos t) by lia.
    rewrite Z.pow_add_r by lia. cbn [binpow]. eapply transC;[|apply modC;exact H]. apply mulC;assumption.
  - rewrite Z.pow_1_r. apply modC,H.
Qed.
Lemma mpC m x a : m<>0 -> C m (x^a) (mp m x a).
Proof. intros H. destruct a;[apply reflC|apply binpowC,H|apply reflC]. Qed.
Lemma periodC m x r a q : 0<=r -> 0<=a -> 0<=q ->
    C m (x^a) 1 -> C m (x^(r+a*q)) (x^r).
Proof.
  intros R A Q P. rewrite Z.pow_add_r by nia. rewrite Z.pow_mul_r by assumption.
  replace (x^r) with (x^r*1) at 2 by ring. apply mulC;[apply reflC|].
  pose proof (powC _ _ _ q Q P) as T. rewrite Z.pow_1_l in T by assumption. exact T.
Qed.
