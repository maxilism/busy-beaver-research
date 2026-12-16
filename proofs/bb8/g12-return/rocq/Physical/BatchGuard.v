(* maxilism | CC BY 4.0 *)
(** Apply the verified equality of the two dispatchers once. The
    guard needs to preserve only the three old chart variables. *)
From Physical Require Export Batch GuardTest Join.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque GSeed.seed GSeed.tower omega Nat.iter target drive
  commonA commonV first_word final_word plans start_table
  prefixPlans ordinaryPlans exitPlans firstPlans dispatch launch
  Qz Mz separation modulus chart xChart hChart jChart aChart.

Theorem batch_from_guard1RB :
 (forall floor bound base,
   sound (Protected.altMach (length base)) (tracked1RB floor bound base)) ->
 batch1RB_obligation.
Proof.
 intros Sound. refine (batch_from1RB _). intros floor base L.
 pose proof (Sound floor 0 base) as H. rewrite L in H.
 rewrite <-check_loop1RB. intros y n l r E M S.
 exact (drive_scalar _ _ H _ _ _ _ _ _ _ M S E).
Qed.
