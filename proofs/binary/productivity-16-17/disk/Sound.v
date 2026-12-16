(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import ZArith List Lia Ring.
From Disk Require Export Checker.
Import ListNotations. Open Scope Z_scope.
Lemma Lne : L<>0. Proof. discriminate. Qed.
Lemma dne : den<>0. Proof. vm_compute;discriminate. Qed.
Lemma stride_pos : 0<stride. Proof. reflexivity. Qed.
Lemma Lfactor : L=stride*den. Proof. vm_compute. reflexivity. Qed.
Local Opaque stride L den.
Lemma disk_value T x : disk T x=value (row T (x mod stride)) (x/stride) mod L.
Proof. unfold disk,value; destruct (row T (x mod stride));reflexivity. Qed.
Lemma at_coord T b z : disk T (b+z*stride)=value (row T (b mod stride)) (b/stride+z) mod L.
Proof. rewrite disk_value,Z.mod_add,Z.div_add by (pose proof stride_pos;lia); reflexivity. Qed.
Lemma same_pack b v w : (den | v-w) -> (b+stride*v) mod L=(b+stride*w) mod L.
Proof. intros [k H];replace (b+stride*v) with ((b+stride*w)+k*L) by (rewrite Lfactor; nia); apply Z.mod_add,Lne. Qed.
Lemma disk_period T x k : disk T (x+k*L)=disk T x.
Proof. replace (x+k*L) with (x+(k*den)*stride) by (rewrite Lfactor;ring); rewrite at_coord,disk_value. unfold value;apply same_pack,ev_shift. Qed.
Lemma disk_red T x : disk T (x mod L)=disk T x.
Proof. rewrite Zmod_eq_full by apply Lne. replace (x-x/L*L) with (x+(-(x/L))*L) by ring. apply disk_period. Qed.
Lemma disk_redoff T x off : disk T (x mod L+off)=disk T (x+off).
Proof. rewrite Zmod_eq_full by apply Lne. replace (x-x/L*L+off) with (x+off+(-(x/L))*L) by ring. apply disk_period. Qed.
Lemma test_ok f g z : test f g=true -> value f z mod L=value g z mod L.
Proof. unfold test,value; rewrite Bool.andb_true_iff,Z.eqb_eq; intros [E H];rewrite E;apply same_pack,checks_ok,H. Qed.
Lemma next_ok T r z : 0<=r<stride -> disk T ((r+z*stride)+1)=value (next T r) z mod L.
Proof. intro B; replace (r+z*stride+1) with ((r+1)+z*stride) by ring;rewrite at_coord;unfold next. destruct (row T ((r+1) mod stride)) as [b p];unfold value;cbn [fst snd]. destruct (r+1=?stride) eqn:E.
- apply Z.eqb_eq in E;rewrite E,Z.div_same by (pose proof stride_pos;lia). symmetry;apply same_pack;pose proof (subst_ev den p [1;1] z dne) as H; cbn [ev] in H;replace (1+z*(1+z*0)) with (1+z) in H by ring;exact H.
- apply Z.eqb_neq in E;rewrite Z.div_small by lia;reflexivity. Qed.
Lemma linear_ok f z : value (linear f) z = 4*value f z+10.
Proof. destruct f as [b p];unfold linear,value;cbn [fst snd];rewrite cplus_ev,scal_ev. pose proof (Z.div_mod (4*b+10) stride ltac:(pose proof stride_pos;lia));nia. Qed.
Lemma outer_ok U off f z : value (outer U off f) z mod L=disk U (value f z mod L+off).
Proof. rewrite disk_redoff. destruct f as [b p]; unfold value at 2;cbn [fst snd];replace (b+stride*ev p z+off) with ((b+off)+ev p z*stride) by ring;rewrite at_coord. unfold outer;destruct (row U ((b+off) mod stride)) as [c q];unfold value;cbn [fst snd];apply same_pack;pose proof (subst_ev den q (cplus ((b+off)/stride) p) z dne) as H;rewrite cplus_ev in H;exact H. Qed.
Lemma match_step T F x : check T F=true -> disk T (x+1)=value (F (row T (x mod stride))) (x/stride) mod L.
Proof. intro H; pose proof (Z.mod_pos_bound x stride stride_pos) as B;pose proof (Z.div_mod x stride ltac:(pose proof stride_pos;lia)) as D;replace (x+1) with ((x mod stride+(x/stride)*stride)+1) by lia. rewrite next_ok by exact B; apply test_ok,obtain;assumption. Qed.
Lemma linear_step T x : check T linear=true -> disk T (x+1)=(4*disk T x+10) mod L.
Proof. intro H;rewrite (match_step _ _ _ H),linear_ok,disk_value; generalize (value (row T (x mod stride)) (x/stride)); intro a; rewrite (Zmod_eq_full a L Lne). replace (4*(a-a/L*L)+10) with ((4*a+10)+(-4*(a/L))*L) by ring. rewrite Z.mod_add by apply Lne;reflexivity. Qed.
Lemma outer_step T U off x : check T (outer U off)=true -> disk T (x+1)=disk U (disk T x+off).
Proof. intro H; rewrite (match_step _ _ _ H),outer_ok,(disk_value T x);reflexivity. Qed.
