(* maxilism | CC BY 4.0 *)
(** From local, entirely scalar induction obligations to the public blank-A
    theorem. No assumed run to an exit, no assumed chain of N ordinary
    returns, no choice of an infinite sequence and no assumed K Residue. *)
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
From Physical Require Export Origin Prefix Ordinary Exit.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans.

Record boundary := Seam {
  levB:nat; pB:nat; xB:nat; hB:nat; vB:list nat
}.
Definition marksB u := [Z.of_nat (pB u); Z.of_nat (xB u)].
Definition stateB u := State (hB u) false (vB u).
Definition turns H v := (K H v - 42) / 36.

Definition opening a b k h t H r x v u :=
  3<=H /\ ginput v /\ margin r<=hd 4 v /\
  chain 37 x /\ x<=4*(2*H+6) /\ raw H v<levB u /\
  runPlans prefixPlans (markers a b k) (State (h-2) true t) (marksB u) (stateB u).
Definition gains u w :=
  exists j k l m,
    levB u+2<=j /\ levB u+2<=k /\ ginput l /\ ginput m /\
    raw j l<=4*pB w /\ raw k m<=8*levB w.
Definition ordinary_step u w :=
  runPlans ordinaryPlans (marksB u) (stateB u) (marksB w) (stateB w) /\ gains u w.
Definition exit_step u :=
  exists A b c h t, 0<b /\ 0<h /\ pB u-29<=A /\
    runPlans exitPlans (marksB u) (stateB u) (markers A b c) (State h false t).

(** I may existentially package all the affine rows, raw histories, order
    arguments and modular data used by a proof of the scalar induction. *)
Definition returns N u := exists I : nat->boundary->Prop,
  I 0 u /\
  (forall i b, i<N -> I i b -> exists c, I (S i) c /\ ordinary_step b c) /\
  (forall b, I N b -> exit_step b).
Definition scalar_certificate :=
  exists a b k h t H r x v u,
    Origin.initial a b k h t /\ opening a b k h t H r x v u /\ returns (turns H v) u.

Lemma count_exact H x v : ginput v -> chain 37 x -> x<=4*(2*H+6) ->
   K H v=36*turns H v+42 /\ exists b, turns H v=4*b+3.
Proof.
  intros V C L. pose proof (opening_size x H C L).
  pose proof (it_up _ omega_steep 37 38 ltac:(lia)).
  destruct (phase_class H v ltac:(lia) V) as [b [U W]]. unfold turns.
  rewrite W,(Nat.mul_comm 36 (4*b+3)),Nat.div_mul by lia. split;[lia|exists b;reflexivity].
Qed.

Definition extend (a:nat->nat) (i y:nat) := fun k => if k <=? i then a k else y.
Lemma extend_growth i a p u w : growth i a p -> a i=levB u -> 1<=levB u -> gains u w ->
  growth (S i) (extend a i (levB w)) (extend p i (pB w)).
Proof.
  intros G U L (j & k & l & m & J & K0 & V & W & X & Y) n E. unfold extend.
  destruct (n<=?i) eqn:B; [|apply Nat.leb_gt in B;lia].
  destruct (S n<=?i) eqn:D.
  - apply Nat.leb_le in D. exact (G n D).
  - apply Nat.leb_gt in D. replace n with i by lia. rewrite U.
    exists j,k,(raw j l),(raw k m). split;[exact J|]. split;[exact K0|].
    split;[apply raw_lower;[lia|exact V]|]. split;[apply raw_lower;[lia|exact W]|].
    exact (conj X Y).
Qed.
Definition there base u := running1RB base phaseWord (marksB u) (stateB u).
Lemma iterate_returns base N u B0 : B0<levB u -> there base u -> returns N u ->
  exists a p w, B0<a 0 /\ growth N a p /\ p N=pB w /\ there base w /\ exit_step w.
Proof.
  intros T R (I & Init & Step & End).
  assert (Loop : forall i, i<=N -> exists a p w,
      I i w /\ there base w /\ B0<a 0 /\ growth i a p /\
      a i=levB w /\ p i=pB w /\ 1<=levB w).
  { intros i. induction i as [|i IH];intros L.
    - exists (fun _ : nat=>levB u),(fun _ : nat=>pB u),u.
      split;[exact Init|]. split;[exact R|]. split;[exact T|].
      split;[intros n E;lia|]. split;[reflexivity|]. split;[reflexivity|lia].
    - destruct (IH ltac:(lia)) as (a & p & b & Ib & Reach & F & G & A & _ & B).
      destruct (Step i b L Ib) as (w & Iw & Run & Gain).
      pose proof (extend_growth i a p b w G A B Gain) as Next.
      exists (extend a i (levB w)),(extend p i (pB w)),w.
      split;[exact Iw|]. split.
      + exact (play1RB base _ _ _ ordinary_word _ _ _ _ Run Reach).
      + split;[exact F|]. split;[exact Next|].
        unfold extend. rewrite (proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r i)).
        split;[reflexivity|]. split;[reflexivity|].
        destruct Gain as (j & k & v & z & J & K0 & _ & Z0 & _ & W).
        pose proof (raw_lower k z ltac:(lia) Z0). unfold raw in W. lia. }
  destruct (Loop N (Nat.le_refl _)) as (a & p & w & Iw & Reach & F & G & _ & P & _).
  exists a,p,w. exact (conj F (conj G (conj P (conj Reach (End _ Iw))))).
Qed.

Theorem scalar_middle : scalar_certificate -> middle_segment.
Proof.
  intros (a & b & k & h & t & H & r & x & v & u & Init &
          (J & V & M & C & X & B & Prefix) & Cycle) d Entry.
  pose proof (origin_exact _ _ _ _ _ _ Init Entry) as E.
  destruct Init as (_ & _ & _ & _ & _ & T & _).
  set (base:=landing a b k h t).
  assert (L:running1RB base word1RB (markers a b k) (State (h-2) true t)).
  { split;[exact T|constructor]. }
  pose proof (play1RB base _ _ _ prefix_word _ _ _ _ Prefix L) as First.
  destruct (iterate_returns base (turns H v) u _ B First Cycle) as
    (seqA & seqP & w & Head & Growth & Last & Reach &
     A & q & c & g & z & Q0 & G0 & Lead & Exit).
  destruct (play1RB base _ _ _ exit_word _ _ _ _ Exit Reach) as [Z0 Path].
  unfold markers in Path. rewrite last_view,!Nat2Z.id in Path.
  destruct (normalize1RB _ _ Path) as [n End].
  exists H,r,x,(turns H v),v. exists seqA,seqP,n,A,q. exists c,g,z.
  split.
  - exact (conj J (conj V (conj M (conj C (conj X
        (conj (proj1 (count_exact H x v V C X)) (conj Head Growth))))))).
  - split;[exact Q0|]. split;[exact G0|]. split;[exact Z0|]. split.
    + rewrite Last. exact Lead.
    + rewrite E. exact End.
Qed.
Theorem scalar_bound : scalar_certificate ->
  exists T S, run_Z table1RB T S /\ diagonal (diagonal 38)<S<T.
Proof. intro H. exact (conditional_bound (scalar_middle H)). Qed.
