(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import ZArith Lia List.
From BB8 Require G45Q16.
From Cert Require Import Raw.
Module M := G45Q16.
Open Scope Z_scope.

Definition c (n:nat) := M.hc 0 n 3.
Lemma last_h n m x : M.hc m (S n) x = M.h (m+n) (M.hc m n x).
Proof.
 revert m x; induction n as [|n IH]; intros.
 - rewrite Nat.add_0_r. reflexivity.
 - rewrite M.hc_S, IH. rewrite (M.hc_S m n x).
   replace (S m+n)%nat with (m+S n)%nat by lia. reflexivity.
Qed.
Lemma next_c n : c (S n) = M.h n (c n).
Proof. unfold c. apply last_h. Qed.
Lemma c2 : c 2 = 38%nat. Proof. reflexivity. Qed.
Lemma iter_s n (f:nat->nat) x : M.iter (S n) f x = f (M.iter n f x).
Proof. reflexivity. Qed.
Local Opaque M.iter M.h M.hc c.
Definition step4 z := P4 (z+2).
Fixpoint small_orbit (n:nat) : Z := match n with O => 2 | S n' => step4 (small_orbit n') end.

Lemma enter_cycle : small_orbit 45 = tail 44.
Proof. vm_compute. reflexivity. Qed.

(* step4 is evaluated only on the finite cycle witnesses. *)
Lemma stay_cycle z : step4 (tail z) = tail (z+1).
Proof.
 unfold tail. set (k := (z-8) mod 3).
 assert (K : 0<=k<3) by (unfold k; apply Z.mod_pos_bound; lia).
 replace ((z+1-8) mod 3) with ((k+1) mod 3) by (unfold k; lia).
 assert (k=0 \/ k=1 \/ k=2) as [-> | [-> | ->]] by lia;
 vm_compute; reflexivity.
Qed.
Lemma tail_shift a b q : a = b + 3*q -> tail a = tail b.
Proof. intros H. unfold tail. replace ((a-8) mod 3) with ((b-8) mod 3) by lia. reflexivity. Qed.
Lemma orbit_after d : small_orbit (d+45) = tail (Z.of_nat d + 44).
Proof.
 induction d as [|d IH]. exact enter_cycle.
 change (step4 (small_orbit (d+45)) = tail (Z.of_nat (S d)+44)). rewrite IH, stay_cycle, Nat2Z.inj_succ. f_equal. lia.
Qed.

Section FromLow.
Hypothesis low2 : forall x:nat, Z.of_nat (M.h 2 x) mod L = P2 (Z.of_nat x).
Hypothesis low3 : forall x:nat, Z.of_nat (M.h 3 x) mod L = P3 (Z.of_nat x+2).
Hypothesis low4 : forall x:nat, Z.of_nat (M.h 4 x) mod L = P4 (Z.of_nat x+2).
Hypothesis red4 : forall z, P4 (z mod L) = P4 z.
Lemma step4_red z : step4 (z mod L) = step4 z.
Proof.
 unfold step4. rewrite <- (red4 (z mod L+2)), Z.add_mod_idemp_l, red4; [reflexivity|unfold L; discriminate].
Qed.
Lemma orbit_sound n : Z.of_nat (M.iter n (M.h 4) 2%nat) mod L = small_orbit n.
Proof.
 induction n as [|n IH]. reflexivity.
 rewrite iter_s, low4. change (step4 (Z.of_nat (M.iter n (M.h 4) 2%nat)) = step4 (small_orbit n)). rewrite <- IH. symmetry. apply step4_red.
Qed.
Lemma h5_large x : (100<=x)%nat -> Z.of_nat (M.h 5 x) mod L = tail (Z.of_nat x + 1).
Proof.
 intros H; rewrite (M.h_S 4), orbit_sound.
 replace (x+2)%nat with ((x-43)+45)%nat by lia.
 rewrite orbit_after. f_equal; lia.
Qed.
(* At rank successor the penultimate iterate is already large. Its
   residue mod 3 is x, by the unbounded P1 invariant, so no small-input
   table is needed in this induction. *)
Lemma all_large d x : (100<=x)%nat -> Z.of_nat (M.h (5+d) x) mod L = tail (Z.of_nat x+1).
Proof.
 revert x; induction d as [|d IH]; intros x Hx. apply h5_large; auto.
 replace (5+S d)%nat with (S (5+d)) by lia. rewrite M.h_S.
 replace (x+2)%nat with (S (x+1)) by lia. rewrite iter_s.
 destruct (M.iter_P1 _ (M.h_P1 (5+d)%nat) (x+1)%nat 2%nat) as [q E].
 rewrite IH by lia. apply (tail_shift _ _ (1+Z.of_nat q)). lia.
Qed.
Lemma big_by_mod v : 100 <= Z.of_nat v mod L -> (100<=v)%nat.
Proof. intro H. pose proof (Z.mod_le (Z.of_nat v) L (Nat2Z.is_nonneg _) ltac:(unfold L; lia)). lia. Qed.
Lemma c_large d : (100 <= c (3+d))%nat.
Proof.
 induction d as [|d IH].
 - change (100<=c (S 2))%nat. rewrite next_c, c2.
   apply big_by_mod. rewrite low2. vm_compute; discriminate.
 - replace (3+S d)%nat with (S (3+d)) by lia. rewrite next_c. destruct (M.h_P1 (3+d)%nat (c (3+d))) as [q E]. lia.
Qed.
Theorem higher_tail i : (8<=i)%nat -> Z.of_nat (M.hc 0 i 3) mod L = tail (Z.of_nat i).
Proof.
 destruct i as [|n]; [lia|]. intros Hn. change (Z.of_nat (c (S n)) mod L = tail (Z.of_nat (S n))).
 rewrite next_c. replace n with (5+(n-5))%nat at 1 by lia. rewrite all_large.
 - destruct (M.hc_mod n 0%nat 3%nat) as [q E]. change (c n = 3+n+3*q)%nat in E.
   apply (tail_shift _ _ (1+Z.of_nat q)). lia.
 - replace n with (3+(n-3))%nat by lia. apply c_large.
Qed.
End FromLow.

From Base Require Low.
From Disk Require Laws.
Theorem exact_tail : forall i:nat, (8<=i)%nat ->
  Z.of_nat (M.hc 0 i 3) mod L = tail (Z.of_nat i).
Proof.
 destruct (Low.low_bundle Laws.P2_0 Laws.P3_0 Laws.P4_0 Laws.P2_S Laws.P3_S Laws.P4_S
                         Laws.P2_red Laws.P3_red) as [H2 [_ H4]].
 exact (higher_tail H2 H4 Laws.P4_red).
Qed.
