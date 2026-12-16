(* maxilism | CC BY 4.0 *)
From Physical Require Export SeedData.
Set Default Goal Selector "!".
Open Scope nat_scope.
Theorem seed_layout :
  prefixPlans=seed_early++seed_plan::seed_late /\
  recur seed_plan=None /\
  script seed_plan=seed_pre++double_reset++seed_post.
Proof. vm_compute. repeat split. Qed.
Theorem seed_checked : seed_test=true.
Proof. vm_compute. reflexivity. Qed.
