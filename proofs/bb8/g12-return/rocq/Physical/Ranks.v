(* maxilism | CC BY 4.0 *)
(** From independent linear inequalities to a reusable chart. *)
From Physical Require Export Profile.
Set Default Goal Selector "!".
Open Scope Z_scope.
Lemma Mz_pos : 0<Mz.
Proof. vm_compute. reflexivity. Qed.
Local Opaque Qz Mz separation modulus target.
Lemma row3_ok l b x j : number l (row3 b x j)=axis3 b (number l x) (number l j).
Proof. unfold row3,axis3. rewrite lsub_ok,scale_ok,!offset_ok. ring. Qed.
Lemma link u v x y :
 separation*(v+1)<=u -> 2*Mz*u<=x -> y<=8*Mz*v -> separation*y<=4*x.
Proof.
  intros A B D. pose proof Mz_pos. pose proof sep_small.
  eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[lia|exact D]|].
  replace (separation*(8*Mz*v)) with (4*(2*Mz*(separation*v))) by ring.
  apply Z.mul_le_mono_nonneg_l;[lia|].
  eapply Z.le_trans;[|exact B]. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma axis_sound n b h x j l : (3<=n)%nat -> spaced l -> length l=n ->
  axis_test n b h x j=true -> ranks b (number l h) (number l x) (number l j).
Proof.
  intros N F L E. unfold axis_test in E. repeat rewrite andb_true_iff in E.
  destruct E as [[[[A B] U] V] W].
  pose proof (leq_ok _ _ _ A _ F L) as A1.
  pose proof (leq_ok _ _ _ B _ F L) as B1. pose proof (leq_ok _ _ _ U _ F L) as U1.
  pose proof (leq_ok _ _ _ V _ F L) as V1. pose proof (leq_ok _ _ _ W _ F L) as W1.
  rewrite offset_ok in A1,B1,U1,V1. rewrite row3_ok in W1,V1.
  destruct l as [|r [|s [|t rest]]];cbn [length] in L;try lia.
  destruct (sp_tail _ _ F) as [Fs R]. destruct (sp_tail _ _ Fs) as [Ft S].
  destruct (sp_tail _ _ Ft) as [Fr T]. cbn [hd] in R,S,T.
  assert (L1:number (r::s::t::rest) probe1=2*Mz*r) by (change (0+(2*Mz*r+0)=2*Mz*r);ring).
  assert (L2:number (r::s::t::rest) probe2=8*Mz*s) by (change (0+(0*r+(8*Mz*s+0))=8*Mz*s);ring).
  assert (L3:number (r::s::t::rest) probe3=2*Mz*s) by (change (0+(0*r+(2*Mz*s+0))=2*Mz*s);ring).
  assert (L4:number (r::s::t::rest) probe4=32*Mz*t) by (change (0+(0*r+(0*s+(32*Mz*t+0)))=32*Mz*t);ring).
  assert (L5:number (r::s::t::rest) probe5=64*modulus*t) by (change (0+(0*r+(0*s+(64*modulus*t+0)))=64*modulus*t);ring).
  rewrite L1 in A1. rewrite L2 in B1. rewrite L3 in U1. rewrite L4 in V1. rewrite L5 in W1.
  split;[eapply link;[exact R|lia|lia]|]. split.
  - replace ((16*(number (r::s::t::rest) x-x0 b))) with (4*(4*(number (r::s::t::rest) x-x0 b))) by ring.
    apply (link (4*s) (4*t));[pose proof sep_small;nia|nia|nia].
  - eapply Z.le_trans;[|exact W1]. rewrite Z.mul_comm.
    apply Z.mul_le_mono_nonneg_l;[pose proof mod_pos;lia|].
    pose proof (sp_pos _ Fr). pose proof sep_small. nia.
Qed.
