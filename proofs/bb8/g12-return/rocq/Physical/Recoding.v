(* maxilism | CC BY 4.0 *)
(** Establish the actual first boundary and preserve the nonmodular
    invariant through any ordinary pass. *)
From Physical Require Export Restore LaunchTest InitialFit LoopTest LastPass.
Set Default Goal Selector "!".
Open Scope Z_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans dispatch modulus h0 x0 j0 Mz Qz.
Lemma divide_eq l d x : divides d x=true ->
   number l x=d*number l (quotient x d).
Proof. intro H. pose proof (agrees_ok _ _ H l) as E. rewrite scale_ok in E. auto. Qed.
Lemma read_fit y p x l s u :
  honest y l s -> vals l [p;x]=marksB u -> s=stateB u ->
  fits_test (Some (y,[p;x]))=true -> fits false u.
Proof.
  intros (H & k & r & M) Eq -> B. cbn [fits_test] in B.
  repeat rewrite andb_true_iff in B. destruct B as [[A B] D].
  pose proof (divide_eq l _ _ A) as H1.
  pose proof (divide_eq l _ _ B) as X1.
  pose proof (divide_eq l _ _ D) as J1.
  rewrite offset_ok,(height M) in H1. rewrite offset_ok in X1.
  rewrite row3_ok,(tally M) in J1. unfold axis3 in J1.
  unfold vals,marksB in Eq. cbn [map] in Eq. injection Eq as _ X.
  cbn [remH flag vec stateB] in H1,J1. rewrite X in X1,J1.
  unfold fits,hinput,xinput,jinput.
  exists (number l (quotient (offset (regH y) (-h0 false)) modulus)),
     (number l (quotient (offset x (-x0 false)) (4*modulus))),
     (number l (quotient (row3 false x (indexJ y)) (64*modulus))).
  split;[rewrite <-H1;ring|]. split;[rewrite <-X1;ring|].
  rewrite <-J1. replace (16*modulus*number l (quotient (offset x (- x0 false)) (4*modulus))) with (4*(4*modulus*number l (quotient (offset x (- x0 false)) (4*modulus)))) by ring. rewrite <-X1. ring.
Qed.
Open Scope nat_scope.
Definition phase0 a b k h t u :=
  Origin.initial a b k h t /\
  runPlans prefixPlans (markers a b k) (State (h-2) true t) (marksB u) (stateB u).
Theorem initial_ready : exists a b k h t u,
  phase0 a b k h t u /\ ready u /\ fits false u.
Proof.
  destruct restart1RB as (d & Entry & _).
  destruct Entry as (x & m & f0 & hist & lev & r & i & j & c & g & v & z & Entry).
  cbv zeta in Entry.
  destruct Entry as (Dr & _ & _ & _ & _ & Safe & Vals & _ & _ & _ & _ & _ & _ & G & U & _ & _ & [D _] & _ & _ & _ & Hon & _ & _).
  destruct scalar_origin as (a & b & k & h & t & Init).
  destruct (initial_cut _ _ _ _ _ Init) as [s C].
  pose proof Init as (_ & _ & _ & _ & HH & T & _).
  destruct (cut_inj _ _ _ _ _ _ _ _ _ _ HH T G U (same_cut _ _ _ _ _ _ _ _ _ _ _ _ C D))
    as [E1 [E2 [E3 [E4 E5]]]]. subst i j c g v.
  destruct (profile_ok _ launch_ok) as (y & p & q & F & Tests).
  pose proof launch_fits as Test. rewrite F in Test.
  unfold launch in F. rewrite Dr in F.
  destruct (drive_scalar altMach honest sound_alt _ _ _ _ _ _ _ Hon Safe F)
    as (l & w & Y & _ & Run).
  destruct (at_boundary _ _ _ _ _ Tests Y) as (u & R & V & S & _).
  pose proof (read_fit _ _ _ _ _ _ Y V S Test) as Fit.
  rewrite Vals,V,S in Run. exists a,b,k,h,t,u. exact (conj (conj Init Run) (conj R Fit)).
Qed.
Definition advanceP u d := Seam (levB u) (pB u+d) (xB u) (hB u) (vB u).
Lemma ready_add u d : ready u -> ready (advanceP u d).
Proof. intros [P A]. split;[cbn [advanceP pB];lia|exact A]. Qed.
Definition passB u w :=
  runPlans ordinaryPlans (marksB u) (stateB u) (marksB w) (stateB w).
Theorem ordinary_ready u : ready u -> fits false u ->
  exists w, passB u w /\ ready w /\ pB u+94<=pB w.
Proof.
  intros R F. destruct (profile_ok _ loop_ok) as (y & p & q & D & Tests).
  destruct (chart_run _ _ _ _ (encode _ _ R F) D) as (l & s & H & _ & Run).
  destruct (at_boundary _ _ _ _ _ Tests H) as (v & V & E & W & _).
  rewrite E,W in Run. set (w:=advanceP v (pB u-100)).
  assert (Y:bump (extra u) (marksB v)=marksB w).
  { pose proof (proj1 R). unfold w,advanceP,marksB,bump,extra. cbn [pB xB]. f_equal;lia. }
  rewrite Y in Run. exists w. split;[exact Run|]. split;[apply ready_add;exact V|].
  pose proof (leading_ordinary _ _ _ Run) as B.
  change (Z.of_nat (pB u)+94<=Z.of_nat (pB w))%Z in B. lia.
Qed.
