(* maxilism | CC BY 4.0 *)
(** The growth conclusion is conditional on a segment between two DD configurations.
    The run to the first and the run from the second are proved in Tape. *)
From Coq Require Import String Ascii.
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Tape Pulses.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque omega fin_fgh Nat.iter.

(** Here omega is f_omega and diagonal is f_(omega+1). *)
Definition diagonal x := Nat.iter x omega x.

Lemma diagonal_up x y : 2<=x -> x<=y -> diagonal x<=diagonal y.
Proof.
 intros L U. unfold diagonal.
 pose proof (it_mono _ omega_steep x y x L U).
 pose proof (it_base _ omega_steep omega_mono y x y L U). lia.
Qed.

Definition raw (j:nat) (v:list nat) := GTwo.second (f j v)+2*j+4.

Theorem raw_lower j v : 3<=j -> ginput v -> big j 2<=raw j v.
Proof.
 intros J V. unfold raw. pose proof (big_tail j ltac:(lia) v (input_ok _ V)) as T.
 assert (D:tl (f j v)<>[]).
 { pose proof (f_length j v). destruct (f j v) as [|a [|b t]].
   - cbn [length] in H. lia.
   - cbn [length] in H. lia.
   - discriminate. }
 pose proof (above_hd _ _ D T).
 pose proof (big_inc j ltac:(lia) 2 (hd 4 v) ltac:(lia) (proj2 (proj1 V))).
 unfold GTwo.second. lia.
Qed.

Inductive chain : nat -> nat -> Prop :=
 | first_raw : forall x, big 7 2<=x -> chain 0 x
 | next_raw : forall i x p y, chain i x -> x<=4*(2*p+6) ->
                              big p 2<=y -> chain (S i) y.

Lemma chain_size i x : chain i x -> 64*Nat.iter i omega 38+64<=x.
Proof.
 intros T. induction T as [x B|i x p y T U V L].
 - rewrite it0.
   pose proof (big_exp 7 5 ltac:(lia) ltac:(lia)).
   assert (38<=omega 5).
   { change (38<=fin_fgh 5 5).
     eapply Nat.le_trans;[|exact (f_index 2 5 5 ltac:(lia) ltac:(lia))].
     rewrite f2_pow. change (38<=160). lia. }
   lia.
 - pose proof (it_up _ omega_steep i 38 ltac:(lia)). rewrite its.
   pose proof (big_exp p (Nat.iter i omega 38) ltac:(lia) ltac:(lia)). lia.
Qed.

Theorem opening_size x H : chain 37 x -> x<=4*(2*H+6) ->
  Nat.iter 37 omega 38+3<=H.
Proof.
 intros C T. pose proof (chain_size _ _ C).
 pose proof (it_up _ omega_steep 37 38 ltac:(lia)). lia.
Qed.

Theorem gain a a' p' j k x y :
  2<=a -> a+2<=j -> a+2<=k ->
  big j 2<=x -> big k 2<=y -> x<=4*p' -> y<=8*a' ->
  8*omega a<=a' /\ 16*omega a<=p'.
Proof.
 intros A J K0 L M P U.
 pose proof (big_exp j a A J). pose proof (big_exp k a A K0). lia.
Qed.

Definition good_cycle (n:nat) (a p:nat -> nat) :=
 n<=a 0 /\ forall k, k<n ->
  8*omega (a k)<=a (S k) /\ 16*omega (a k)<=p (S k).

Theorem recurrence n a p : 7<=n -> good_cycle n a p ->
 forall i, i<=n -> Nat.iter i omega n<=a i /\ (1<=i -> 16*Nat.iter i omega n<=p i).
Proof.
 intros N [A G] i. induction i as [|i I]; intros D.
 - rewrite it0. split; [exact A|lia].
 - destruct (I ltac:(lia)) as [L _].
   destruct (G i D) as [U V].
   pose proof (it_up _ omega_steep i n ltac:(lia)).
   pose proof (omega_mono (Nat.iter i omega n) (a i) ltac:(lia) L). rewrite its. lia.
Qed.
(** At boundary i, a i is the common level of the two retained entries.
    The leftmost block consists of p i copies of P. *)
Definition growth (N:nat) (a p:nat -> nat) :=
  forall i, i<N -> exists j k u w,
      a i+2<=j /\ a i+2<=k /\ big j 2<=u /\ big k 2<=w /\
      u<=4*p (S i) /\ w<=8*a (S i).

Lemma depth_count H r v x n :
  3<=H -> ginput v -> margin r<=hd 4 v ->
  chain 37 x -> x<=4*(2*H+6) -> K H v=36*n+42 ->
  diagonal 38<n.
Proof.
 intros J V M C G E. pose proof (opening_size x H C G).
 pose proof (it_up _ omega_steep 37 38 ltac:(lia)).
 pose proof (K_big H r v J V M).
 pose proof (big_exp (H-1) (Nat.iter 37 omega 38) ltac:(lia) ltac:(lia)).
 unfold diagonal. rewrite its. lia.
Qed.

Theorem score_bound H r v x n a p score :
  3<=H -> ginput v -> margin r<=hd 4 v ->
  chain 37 x -> x<=4*(2*H+6) -> K H v=36*n+42 ->
  raw H v<a 0 -> growth n a p -> 3*(p n-29)<=score ->
  diagonal (diagonal 38)<score.
Proof.
 intros J V M C L E B G W.
 pose proof (depth_count H r v x n J V M C L E) as D.
 assert (T:7<=diagonal 38) by
   (unfold diagonal;pose proof (it_up _ omega_steep 38 38 ltac:(lia));lia).
 assert (A:n<=a 0) by (unfold raw in B;pose proof (seed_ceiling H r v J V M);lia).
 assert (I:forall i, i<=n -> 2<=a i).
 { intros i. induction i as [|i U];intro F;[lia|].
   specialize (U (Nat.le_trans i (S i) n (Nat.le_succ_diag_r i) F)).
   destruct (G i F) as [j [k [u [w [J1 [K1 [X1 [Y1 [P1 A1]]]]]]]]].
   pose proof (proj1 (gain _ _ _ _ _ _ _ U J1 K1 X1 Y1 P1 A1)).
   pose proof (omega_steep (a i) U). lia. }
 assert (R0:good_cycle n a p).
 { split;[exact A|]. intros i F.
   destruct (G i F) as [j [k [u [w [J1 [K1 [X1 [Y1 [P1 A1]]]]]]]]].
   exact (gain _ _ _ _ _ _ _ (I i (Nat.le_trans i (S i) n (Nat.le_succ_diag_r i) F)) J1 K1 X1 Y1 P1 A1). }
 pose proof (proj2 (recurrence n a p ltac:(lia) R0 n ltac:(lia)) ltac:(lia)).
 pose proof (diagonal_up (diagonal 38) n ltac:(lia) ltac:(lia)).
 pose proof (it_up _ omega_steep n n ltac:(lia)).
 unfold diagonal in *. lia.
Qed.

(** This hypothesis is the part of the argument supplied by the tape and
    counter analysis. It specifies both the run and the growth data needed
    to bound the number of leading copies of P at the final sweep. *)
Definition middle_segment : Prop :=
  forall d, entry1RB d ->
  exists (H r x N:nat) (v:list nat) (a p:nat -> nat) (n A b c h:nat) (t:list nat),
    (3<=H /\ ginput v /\ margin r<=hd 4 v /\
     chain 37 x /\ x<=4*(2*H+6) /\ K H v=36*N+42 /\
     raw H v<a 0 /\ growth N a p) /\
    0<b /\ 0<h /\ valid t /\ p N-29<=A /\
    d -[parse table1RB]->> n / normalized (DD (pl blank (exit1RB A b c)) h false t).

Theorem conditional_bound :
  middle_segment ->
  exists T S, run_Z table1RB T S /\ diagonal (diagonal 38)<S<T.
Proof.
 intros Path. destruct restart1RB as [d [Entry [s Start]]].
 destruct (Path d Entry) as
   (H & r & x & N & v & a & p & n & A & b & c & h & t &
     (J & V & M & C & L & E & B & G) & B0 & H0 & W & P & R).
 destruct (terminal1RB_bounds (s+n) (p N) A b c h t B0 H0 W P
   (multistep_trans _ _ _ _ _ _ Start R)) as [Run [[Size Time] _]].
 exists (s+n+clock1RB b c h t), (score1RB A b c h t).
 split;[exact Run|]. split;[|exact Time].
 exact (score_bound H r v x N a p _ J V M C L E B G Size).
Qed.

Print table1RB.
Check conditional_bound.
Print Assumptions score_bound.
Print Assumptions conditional_bound.
