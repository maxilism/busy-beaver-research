(* maxilism | CC BY 4.0 *)
(** Connect the numerical prefix check to both runPlans and the literal
    blank execution. The endpoint witnesses all come from one drive. *)
From Physical Require Export Verified Origin.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans firstPlans.


Definition advanced a b k h t y n l s :=
  Origin.initial a b k h t /\
  (exists x m, drive machine plans start_table []=Some(x,m) /\
      drive altMach firstPlans (restart_table x) m=Some(y,n)) /\
  honest y l s /\ safe (vals l n) /\
  runPlans firstPlans (markers a b k) (State (h-2) true t) (vals l n) s.
Theorem advanced_exists : exists a b k h t y n l s, advanced a b k h t y n l s.
Proof.
  destruct restart1RB as (d & Entry & _).
  destruct Entry as (x & m & f0 & hist & lev & r & i & j & c & g & u & z & Entry).
  cbv zeta in Entry.
  destruct Entry as (Dr & _ & _ & _ & _ & Safe & Vals & _ & _ & _ & _ & _ & _ & G & U & _ & _ & [D _] & _ & _ & _ & Hon & _ & _).
  destruct scalar_origin as (a & b & k & h & t & Init).
  destruct (initial_cut _ _ _ _ _ Init) as [s C].
  pose proof Init as (_ & _ & _ & _ & H & T & _).
  destruct (cut_inj _ _ _ _ _ _ _ _ _ _ H T G U (same_cut _ _ _ _ _ _ _ _ _ _ _ _ C D))
    as [E1 [E2 [E3 [E4 E5]]]]. subst i j c g u.
  pose proof initial_progress as P0. unfold progressed in P0. rewrite Dr in P0.
  destruct (drive altMach firstPlans (restart_table x) m) as [[y n]|] eqn:Q; [|discriminate].
  destruct (drive_scalar altMach honest sound_alt _ _ _ _ _ _ _ Hon Safe Q)
    as (l & v & Y & S0' & Run).
  exists a,b,k,h,t. exists y,n,l,v.
  rewrite Vals in Run. split;[exact Init|]. split;[exists x,m;auto|].
  exact (conj Y (conj S0' Run)).
Qed.
Lemma progressed_size : forall a b k h t y n l s, advanced a b k h t y n l s ->
  length (vals l n)=2 /\ flag s=false /\ target 89 < vlevel false (vec s).
Proof.
  intros a b k h t y n l [g z u] (_ & (x & m & Dr & Q) & (hist & lev & r & M) & _).
  change (models y l g z u hist lev r) in M. cbn [vec flag].
  pose proof initial_progress as D. unfold progressed in D. rewrite Dr,Q in D.
  repeat rewrite andb_true_iff in D. destruct D as [[[I F] L] J].
  apply Nat.eqb_eq in I,L. rewrite (flag_ok M) in F. destruct z; [discriminate|].
  split; [unfold vals; rewrite length_map;exact L|]. split; [reflexivity|].
  pose proof (wallet_ok M) as W.
  pose proof (less_ok _ _ _ J l (funds W) (count_vars W)) as A.
  rewrite scale_ok,(tally M) in A. pose proof (record_best W) as B. rewrite I in B. lia.
Qed.
Lemma first_word_checked : route1RB word1RB firstPlans phaseWord.
Proof. exact (route_app1RB _ _ _ _ _ prefix_word ordinary_word). Qed.

Theorem first_return : exists p x h t n,
  valid t /\ target 89 < vlevel false t /\
  c0 -[parse table1RB]->> n /
    normalized (DD (pl blank (view phaseWord [Z.of_nat p; Z.of_nat x])) h false t).
Proof.
  destruct advanced_exists as (a & b & k & g & u & y & m & l & [h z t] & D).
  destruct (progressed_size _ _ _ _ _ _ _ _ _ D) as [Len [F Level]].
  cbn [flag] in F. subst z. destruct D as (J & _ & _ & Safe & Run).
  destruct restart1RB as (d & Entry & j & Start).
  rewrite (origin_exact _ _ _ _ _ _ J Entry) in Start.
  destruct J as (_ & _ & _ & _ & _ & T & _).
  set (base:=landing a b k g u).
  assert (L:running1RB base word1RB (markers a b k) (State (g-2) true u)).
  { split;[exact T|constructor]. }
  destruct (play1RB base _ _ _ first_word_checked _ _ _ _ Run L) as [V Path].
  destruct (normalize1RB _ _ Path) as [n End].
  destruct (vals l m) as [|p [|x [|d0 tail]]]; cbn [length] in Len;try discriminate.
  destruct (safe_uncons _ _ Safe) as [P S]. destruct (safe_uncons _ _ S) as [X _].
  exists (Z.to_nat p),(Z.to_nat x),h,t,(j+n). rewrite !Z2Nat.id by lia.
  split; [exact V|]. split;[exact Level|]. exact (multistep_trans _ _ _ _ _ _ Start End).
Qed.

Lemma live_score l h t : valid t ->
  exists m, ones (normalized (DD (pl blank l) h false t)) m /\ vlevel false t<m.
Proof.
  intro T. destruct (valid_ready false _ T) as [A B].
  destruct (body1RB _ A ltac:(intro E;discriminate (B E))) as [_ D].
  exists (bitScore (l ++ dword h false t) + bitScore []). split.
  - apply normalize_ones. unfold DD. rewrite <-pl_cat. exact (score_pl_pr F _ []).
  - unfold dword,vlevel. rewrite !bitScore_cat. change (bitScore W) with 4. lia.
Qed.

(** An unconditional lower bound on the number of executed instructions AND
    on the population at one reachable checkpoint, not a statement of halt. *)
Theorem blank_checkpoint : exists n d m,
  c0 -[parse table1RB]->> n / d /\ ones d m /\ target 89 < m /\ m<=n.
Proof.
  destruct first_return as (p & x & h & t & n & T & Level & Run).
  destruct (live_score (view phaseWord [Z.of_nat p;Z.of_nat x]) h t T) as [m [W J]].
  assert (O:ones c0 0) by (exists A,([]:list Sym),([]:list Sym),S0;split;reflexivity).
  destruct (steps_ones _ _ _ _ _ Run O) as [z [V L]].
  pose proof (ones_unique _ _ _ W V). exists n. eexists. exists m.
  split; [exact Run|]. split; [exact W|]. split;lia.
Qed.
