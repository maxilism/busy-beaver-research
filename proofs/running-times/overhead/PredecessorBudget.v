(* Original clock joins by maxilism. CC BY 4.0 for original work. *)
From Coq Require Import Lia PeanoNat.
From BB8 Require BB16_G6 BB16_G6_cmp JZ_UB.
From Overhead Require Absorb.
Module B := BB16_G6. Module C := BB16_G6_cmp. Module U := JZ_UB.
Local Open Scope nat_scope.
Definition threshold := U.f_w2 (U.iter 4 U.f_omega (U.f 15 2)).
Local Opaque B.G B.hoc C.K_G C.K_hoc U.f_w2 U.iter U.f U.f_omega.
Local Strategy opaque [B.G B.hoc C.K_G C.K_hoc U.f_w2 U.iter U.f U.f_omega].

(* Only the first premise bounds machine time. It comes from the charged
   digit-decrement trees; the other premises are the reached run witnesses. *)
Theorem old16_clock T A k : T <= 2^(3*(A+100)^2) ->
  A = B.hoc 1 k (B.G 44) -> B.G 44 + 4 = 3*(k+3) -> T <= threshold.
Proof.
  intros HT E H. subst A. unfold threshold.
  eapply (Absorb.clock_absorb _ _ (S (1+k)) (k+B.G 44+20)); [exact HT| | | |].
  - pose proof (C.J_hoc_ub k 1 (B.G 44)). lia.
  - lia.
  - lia.
  - exact (C.J16_Z_ub k H).
Qed.
Theorem old17_clock T A k q : T <= 2^(3*(A+100)^2) ->
  A = C.K_hoc 1 (S k) 4 -> B.iter 5 C.K_G 4 + 6 = 9*S q+1 ->
  k=3*q+1 -> T <= threshold.
Proof.
  intros HT E H K. subst A. unfold threshold.
  eapply (Absorb.clock_absorb _ _ (S (1+S k)) (S k+4+20)); [exact HT| | | |].
  - pose proof (C.K_hoc_ub (S k) 1 4). lia.
  - lia.
  - lia.
  - replace (S k+4+20) with (S k+24) by lia. exact (C.J17_Z_ub q k H K).
Qed.
Print Assumptions old16_clock.
Print Assumptions old17_clock.
