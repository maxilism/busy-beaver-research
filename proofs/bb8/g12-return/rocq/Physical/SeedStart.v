(* maxilism | CC BY 4.0 *)
(** The G12 history, carried chain, and the two actual resets are all
    recovered from the same pass on the public plan lists. *)
From Physical Require Export SeedReset.
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses Bound.
From Residue Require Import Digits.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table launch
  prefixPlans ordinaryPlans exitPlans firstPlans Qz Mz f
  seed_early seed_late seed_plan seed_pre seed_post
  seed_scan.

Lemma seed_before_ok a b k h t x m w c :
  Origin.initial a b k h t -> seed_g12=Some (x,m,w,c) ->
  exists l, honest (restart_table x) l (State (h-2) true t) /\
     safe (vals l m) /\ vals l m=markers a b k /\ seed_track c (number l w).
Proof.
  intros (Initial & _ & _ & _ & [_ L] & _) Run.
  unfold seed_g12 in Run.
  destruct honest_start as [l0 Start].
  destruct (seed_scan_ok _ sound_machine plans seed_before 0 0 start_table [] (lit 0) x m w c _ _
      Start (Forall_nil _) I Run) as (l & s & (J & j & r & M) & K & Tr & _ & P0).
  destruct (runPlans_det _ _ _ _ _ P0 _ _ Initial) as [B E]. subst s.
  change (models x l h false t J j r) in M.
  exists l. split;[|exact (conj K (conj B Tr))]. exists J,j,r.
  change (models (restart_table x) l (h-2) true t J j r).
  constructor.
  - exact (wallet_ok M).
  - cbn [restart_table regH]. rewrite offset_ok,(height M). lia.
  - reflexivity.
  - cbn [restart_table indexJ]. rewrite offset_ok,(tally M).
    pose proof (inherited (peeks x)). destruct (flower (fringe M)) as [D _].
    unfold vlevel. lia.
  - exact (latest_level M).
  - exact (fringe M).
  - exact (entries M).
Qed.

Local Opaque seed_g12.
Lemma seed_cut_ok a b k h t y n :
  Origin.initial a b k h t -> seed_cut=Some (y,n) ->
  exists l s g c w x,
    runPlans seed_early (markers a b k) (State (h-2) true t) (vals l n) s /\
    follows seed_pre s (State g true (c::w)) /\
    honest y l (State g true (c::w)) /\ safe (vals l n) /\
    ready_zero y=true /\ chain 37 x /\ x<=4*(2*length w+6).
Proof.
  intros Init Run. unfold seed_cut,seed_here in Run.
  destruct seed_g12 as [[[[u m] p] i]|] eqn:G;[|discriminate].
  destruct (seed_before_ok _ _ _ _ _ _ _ _ _ Init G) as (l0 & A & Safe & Marks & Track).
  destruct (seed_scan _ _ _ _ _ _ _ _) as [[[[v q] z] j]|] eqn:Scan;[|discriminate].
  destruct (seed_scan_ok _ sound_alt _ _ _ _ _ _ _ _ _ _ _ _ _
     A Safe Track Scan) as (l1 & s & B & S0' & Tr & _ & Early).
  rewrite Marks in Early.
  destruct (pass _ _ _ _) as [[y' [|z' n']]|] eqn:Step;try discriminate Run.
  destruct (_ && _) eqn:D;[|discriminate]. injection Run as <- <-.
  repeat rewrite andb_true_iff in D. destruct D as [[Count Ready] Less].
  apply Nat.eqb_eq in Count. subst j. destruct Tr as (x & C & W).
  destruct (pass_ok _ _ sound_alt _ _ _ _ _ _ _ B Step)
      as (l & [g fl vec0] & Hon & Val & F).
  change (number l z'::vals l n'=number l1 z::vals l1 q) in Val.
  injection Val as Z0 N. rewrite <-N in Early,S0'.
  destruct Hon as (J & H & r & M).
  change (models y' l g fl vec0 J H r) in M.
  destruct vec0 as [|c w];[exfalso;apply (fvalid (fringe M))|].
  destruct (ready_ok _ _ _ _ _ _ _ _ _ M Ready) as [Flag [_ [V _]]]. subst fl.
  exists l,s,g,c,w,x. split;[exact Early|]. split;[exact F|]. split.
  - exists J,H,r. exact M.
  - split;[exact S0'|]. split;[exact Ready|]. split;[exact C|].
    pose proof (leq_ok _ _ _ Less _ (funds (wallet_ok M)) (count_vars (wallet_ok M))) as R.
    unfold seed_limit in R. rewrite offset_ok,scale_ok,V,Z0,W in R. lia.
Qed.

Lemma seed_double x m : boost x=true ->
  pass altMach double_reset x m=double_try x m.
Proof.
  intro T.
  assert (A:next_part8 double_reset x=(plain Ordinary.two_part,[])).
  { cbn [next_part8 dip_tail next_part double_reset reset app]. rewrite T. reflexivity. }
  change (replay8 7 double_reset x m=double_try x m).
  cbn [replay8]. rewrite A.
  change (match double_try x m with
          | Some (y,n)=> Some (y,n) | None=>None end=double_try x m).
  destruct (double_try x m) as [[y n]|];reflexivity.
Qed.

Lemma seed_present : exists y n, seed_at=Some (y,n).
Proof.
  pose proof seed_checked as Test. unfold seed_test,seed_done in Test.
  destruct seed_at as [[y n]|] eqn:At;[exists y,n;reflexivity|discriminate Test].
Qed.
Local Opaque seed_cut.
Lemma seed_cut_data y n : seed_at=Some (y,n) ->
  exists u m, seed_cut=Some (u,m) /\ boost u=true /\ size u=75 /\ double_try u m=Some (y,n).
Proof.
  intro At. pose proof seed_witness as Test.
  unfold seed_at in At. unfold seed_witness_test in Test.
  destruct seed_cut as [[u m]|];[|discriminate Test].
  apply andb_true_iff in Test as [B D]. apply Nat.eqb_eq in D.
  rewrite seed_double in At by exact B. exists u,m. auto.
Qed.
Local Opaque seed_at.
Theorem seed_segment_start a b k h t : Origin.initial a b k h t ->
  exists H d x v y n l r, seed_segment a b k h t H d x v y n l r.
Proof.
  intro Init. destruct seed_present as (y & n & At).
  destruct (seed_cut_data _ _ At) as (u & m & Cut & Boost & Size & Try).
  destruct (seed_cut_ok _ _ _ _ _ _ _ Init Cut)
      as (l & s & g & c & w & x & Early & Pre & (J & k0 & r & M) & Safe & Ready & C & Gap).
  change (models u l g true (c::w) J k0 r) in M.
  unfold double_try in Try. rewrite Ready,Boost in Try.
  destruct (front_code _ _) as [[p d]|] eqn:Code;[|discriminate Try].
  destruct (depicts_open _ _ _ _ _ _ _ _ _ (entries M) (latest_level M) Code)
    as (i & P & Raised).
  destruct (ready_ok _ _ _ _ _ _ _ _ _ M Ready) as (_ & Odd & Level & Face).
  pose proof (inherited (peeks u)) as D.
  destruct (retained_count (peeks u)) as [|j];[lia|].
  apply andb_true_iff in Boost as [G B]. apply Nat.ltb_lt in G.
  pose proof (wallet_ok M) as W.
  destruct (current W) as (o & q & Old & _ & Hot & _).
  pose proof (border (fbudget Face) _ _ _ _ Old (member Raised) G) as Y.
  change (gap o<=c) in Y.
  pose proof (leq_ok _ _ _ B l (funds W) (count_vars W)) as L.
  rewrite (height M),Hot in L.
  destruct (seed_produce _ _ _ _ _ g _ _ _ Face ltac:(lia) eq_refl Odd Y ltac:(lia))
    as (I & M' & r' & b' & t' & Fr & Ext & F & More & Two & Both & Len & R & E & Follow).
  set (H:=length w) in *. set (v:=seedF H g w) in *. set (d':=r+2*(g+1)) in *.
  destruct (seed_renew _ _ _ _ _ _ _ _ _ _ _ _ _
     (funded_sub _ _ _ _ Ext W) Level R Len F Two Both More Try)
      as (l' & Tr & Marks & Head & Power & Hi & Count).
  destruct (seed_source _ _ _ _ _ _ Fr (Nat.le_refl _)) as (H4 & _ & V & Low).
  assert (Bound:K H v<=top H (d'+2)).
  { eapply Nat.le_trans;[exact (seed_ceiling H d' v ltac:(lia) V Low)|].
    exact (second_cap _ _ (fupper (frame_f _ _ _ _ _ _ Fr ltac:(lia)))). }
  assert (Raw:Digits.raw H v=Z.of_nat (b'+2*H+6)).
  { change (Z.of_nat (Bound.raw H v)=Z.of_nat (b'+2*H+6)). rewrite E. reflexivity. }
  exists H,d',x,v. exists y,n,l'. exists (State (b'-2) false t').
  split;[exact H4|]. split;[exact V|]. split;[exact Low|]. split;[exact C|].
  split;[exact Gap|]. split.
  - exists (vals l m),s,g,c. exists w,I,(new_epoch u (after_zero u)).
    exact (conj Early (conj Pre (conj eq_refl (conj eq_refl (conj Fr Bound))))).
  - split;[exact Bound|]. split;[exact At|]. split;[exact Tr|]. rewrite Marks.
    split;[exact Safe|]. split.
    + exists s. split;[exact Early|]. eapply follows_cat;[exact Pre|exact Follow].
    + rewrite Raw. split;[exact Head|]. split;[exact Power|]. split;[exact Hi|].
      rewrite Count,(count_vars W). exact Size.
Qed.
