(** Compare the two actual blank-tape runs, not just their lower bounds.
    BusyCoq stops before J0 in both tables. The conventional 1RZ instruction
    writes one more 1 on the scanned zero, hence the two additions below. *)
From TenParity Require BlankRun.
From BB8 Require Individual102 BB10_n1 BB10_n1_bound BB10_n1_fgh.

Module P := BlankRun.
Module PTM := P.Individual102.Permute.Flip.Compute.TM.
Module NTM := Individual102.Individual102.Permute.Flip.Compute.TM.

(* Compare functions, never normalize the enormous closed argument. *)
Local Transparent BB10_n1_fgh.fgh P.fgh BB10_n1.arrow P.arrow.
Lemma same_hierarchy : BB10_n1_fgh.f_omega1 = P.f_omega1.
Proof. reflexivity. Qed.
Lemma same_arrows : BB10_n1.arrow = P.arrow.
Proof. reflexivity. Qed.

Theorem ten_parity_beats_n1 : exists cp Np cn Nn,
  PTM.evstep P.tm PTM.c0 cp /\ PTM.halted P.tm cp /\ P.ones cp Np /\
  NTM.evstep BB10_n1.tm NTM.c0 cn /\ NTM.halted BB10_n1.tm cn /\
  BB10_n1_bound.ones cn Nn /\ Nn + 1 < Np + 1.
Proof.
  destruct BB10_n1_fgh.fgh_level as [cn [Nn [Hrun [Hhalt [Hones [_ Hup]]]]]].
  rewrite same_hierarchy, same_arrows in Hup.
  destruct (P.ten_parity_beats_n1_score Nn Hup) as [cp [Np [Hp [Hh [Ho Hlt]]]]].
  exists cp, Np, cn, Nn.
  exact (conj Hp (conj Hh (conj Ho (conj Hrun (conj Hhalt (conj Hones Hlt)))))).
Qed.

Print Assumptions ten_parity_beats_n1.
