(* maxilism | CC BY 4.0 *)
(** A three-variable chart for the two 1RB return branches.
    The false chart is centered on the ordinary residue, true on the exit. *)
From Physical Require Export Unique.
Set Default Goal Selector "!".
Open Scope Z_scope.
Definition modulus := 2^112 * 3^8 * 5^40.
Definition dx := 6065146857495244928556453086690518093185584568729600000000000000000.
Definition dh := 3065573711505868784811125106737035321288496775168000000000000000000.
Definition dj := 7564933430489933000429117076667259479134128465510400000000000000000.
Definition x0 (b:bool) := 3 + if b then dx else 0.
Definition h0 (b:bool) := -30 + if b then dh else 0.
Definition j0 (b:bool) := 11+20*Qz + if b then dj else 0.
Definition pChart := lit 100.
Definition xChart b := Lin (x0 b) [0;4*modulus].
Definition hChart b := Lin (h0 b) [modulus].
Definition jChart b := Lin (j0 b) [0;16*modulus;64*modulus].
Definition aChart b := offset (lsub (jChart b) (scale 2 (xChart b))) 1.
Definition purseChart b := Wallet 3 0 0 (hChart b) (lit 0) (xChart b) 0.
Definition chart b := Table (purseChart b) (jChart b) (hChart b) false (aChart b) 1 (twin (aChart b)).
Definition marksChart b := [pChart;xChart b].
Definition shortB u := [100;Z.of_nat (xB u)].
Definition codedB b u := (100<=pB u)%nat /\ exists l, honest (chart b) l (stateB u) /\
  vals l (marksChart b) = shortB u /\ number l (aChart b) = Z.of_nat (levB u).
Definition dispatch (b:bool) := drive altMach (if b then exitPlans else ordinaryPlans) (chart b) (marksChart b).
Definition xinput u := Z.of_nat (xB u).
Definition hinput u := Z.of_nat (hB u).
Definition jinput u := Z.of_nat (vlevel false (vB u)).
Definition axis3 b x j := j - j0 b - 4*(x-x0 b).
Definition ranks b h x j :=
  separation * (x-x0 b+4*modulus) <= 4*(h-h0 b) /\
  separation * (axis3 b x j+64*modulus) <= 16*(x-x0 b) /\
  separation * (64*modulus) <= axis3 b x j.
Definition ready u :=
  (100<=pB u)%nat /\ 16*Z.of_nat (target 0)<=xinput u /\
  Z.of_nat (levB u)=jinput u-2*xinput u+1 /\
  (10<=hB u)%nat /\
  (exists H r, frame H (levB u) r 1 3 (vB u) /\ two H 1 (levB u) (levB u) (vB u) /\ H 0%nat (hB u)) /\
  forall b, ranks b (hinput u) (xinput u) (jinput u).
Definition fits b u := exists a c d,
  hinput u=h0 b+modulus*a /\ xinput u=x0 b+4*modulus*c /\
  jinput u=j0 b+16*modulus*c+64*modulus*d.
Lemma mod_pos : 0<modulus.
Proof. vm_compute. reflexivity. Qed.
Local Opaque modulus separation Qz Mz target.
Lemma chart_spaced b h x j a c d :
  ranks b h x j -> h=h0 b+modulus*a -> x=x0 b+4*modulus*c ->
  j=j0 b+16*modulus*c+64*modulus*d -> spaced [a;c;d].
Proof.
  intros (A & B & D) -> -> ->. unfold axis3 in B,D.
  pose proof mod_pos.
  assert (L:separation<=d).
  { apply Z.mul_le_mono_pos_r with (p:=64*modulus);[lia|]. nia. }
  assert (M:separation*(d+1)<=c).
  { apply Z.mul_le_mono_pos_l with (p:=64*modulus);[lia|].
    replace (64*modulus*(separation*(d+1))) with
      (separation*(j0 b+16*modulus*c+64*modulus*d-j0 b-4*(x0 b+4*modulus*c-x0 b)+64*modulus)) by ring.
    eapply Z.le_trans;[exact B|]. apply Z.eq_le_incl;ring. }
  assert (N:separation*(c+1)<=a).
  { apply Z.mul_le_mono_pos_l with (p:=4*modulus);[lia|].
    replace (4*modulus*(separation*(c+1))) with (separation*(x0 b+4*modulus*c-x0 b+4*modulus)) by ring.
    eapply Z.le_trans;[exact A|]. apply Z.eq_le_incl;ring. }
  constructor; [constructor; [constructor; [constructor|]|]|];cbn [hd];lia.
Qed.
Theorem encode b u : ready u -> fits b u -> codedB b u.
Proof.
  intros (P & X & J & G & (H & r & Fr & T & Heat) & L) (a & c & d & R & S & W).
  set (l:=[a;c;d]).
  pose proof (chart_spaced _ _ _ _ _ _ _ (L b) R S W) as Sp.
  assert (Hr:number l (hChart b)=hinput u).
  { rewrite R. change (h0 b+(modulus*a+0)=h0 b+modulus*a). ring. }
  assert (Xr:number l (xChart b)=xinput u).
  { rewrite S. change (x0 b+(0*a+(4*modulus*c+0))=x0 b+4*modulus*c). ring. }
  assert (Jr:number l (jChart b)=jinput u).
  { rewrite W. change (j0 b+(0*a+(16*modulus*c+(64*modulus*d+0)))=j0 b+16*modulus*c+64*modulus*d). ring. }
  assert (Ar:number l (aChart b)=Z.of_nat (levB u)).
  { unfold aChart. rewrite offset_ok,lsub_ok,scale_ok,Xr,Jr,J. reflexivity. }
  assert (AH:a<=hinput u).
  { pose proof (sp_pos _ Sp) as U. cbn [hd] in U.
    pose proof (sp_up _ _ Sp) as Q. pose proof (sp_pos _ (proj1 (sp_tail _ _ Sp))) as B.
    cbn [hd] in Q,B. assert (30<modulus) by (vm_compute;reflexivity).
    assert (-30<=h0 b) by (destruct b;vm_compute;discriminate || reflexivity). nia. }
  assert (F:funded H l (purseChart b)).
  { constructor.
    - exact Sp.
    - reflexivity.
    - discriminate.
    - exists (hB u). split;[exact Heat|]. change (c<=hinput u).
      pose proof (sp_up _ _ Sp) as Q. cbn [hd] in Q. lia.
    - exists (hB u),0%nat. split;[exact Heat|]. split.
      + unfold large. split;lia.
      + exact (conj Hr (conj eq_refl AH)).
    - rewrite <-Xr in X. exact X. }
  split;[exact P|]. exists l. split.
  - exists H,(levB u),r. constructor;[exact F|exact Hr|reflexivity|exact Jr|exact Ar|exact Fr|].
    exists (levB u). exact (conj Ar T).
  - split;[|exact Ar]. unfold vals,marksChart,shortB. cbn [map]. rewrite Xr. reflexivity.
Qed.
