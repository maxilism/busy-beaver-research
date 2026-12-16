(* maxilism | CC BY 4.0 *)
(** A signed row certificate built from the actual launch and loop
    tables.  The valuation slots are newest first, in the order of
    GCert.Linear.  Coefficients are checked as integers after scaling.
    A separate equation checks the move from 40*Qz to center_for k. *)
From G12 Require Import GResidue.
From GCert Require Import Frame.
From Branch Require Import Pulses.
From Physical Require Export ChartBound.
From Residue Require Import Active Connect Projections.
Set Default Goal Selector "!".
Open Scope Z_scope.
Definition scale1RB := 2^96*3^2.
Definition fixed_projected k x y :=
  exists r, deep_row k r /\ scale1RB*(x-y)=total r.
Definition fixed_low k u := forall i, exists r, shallow k r /\
  scale1RB*(5^35*(aden*Active.offset k u i - anum i*projection k u))=total r.
Lemma scale1RB_unit : Z.gcd 5 scale1RB = 1.
Proof. vm_compute. reflexivity. Qed.
Lemma drop1RB k x y : fixed_projected k x y -> projected k x y.
Proof. intros [r Q]. exists scale1RB,r. exact (conj scale1RB_unit Q). Qed.
Lemma dropLow1RB k u : fixed_low k u -> low_rows k u.
Proof. intros F i. destruct (F i) as [r Q]. exists scale1RB,r. exact (conj scale1RB_unit Q). Qed.

Definition raw1RB z := 40*(Qz+Mz*z).
Definition slots1RB k t :=
  exists j v, (4<=j)%nat /\ ginput v /\ (k+23<=K j v)%nat /\
              raw1RB t=Digits.raw j v.
Definition output1RB y x l b :=
  number l x = xinput b /\ number l (regH y) = hinput b /\
  number l (indexJ y) = jinput b /\ number l (high y) = Z.of_nat (levB b).
Definition seed1RB H v u :=
  exists y p x l t z,
    launch = Some (y,[p;x]) /\ output1RB y x (l++t::z) u /\
    length l=39%nat /\ Forall (slots1RB (K H v)) l /\ raw1RB t=Digits.raw H v.
Definition batch1RB k b c :=
  exists y p x l z,
    dispatch false = Some (y,[p;x]) /\ output1RB y x (l++z) c /\
    length l=55%nat /\ Forall (slots1RB k) l /\
    output1RB (chart false) (xChart false) z b.

Definition linear1RB x h j a := Linear.offset
  (ladd (ladd (scale (-24) x) (scale (-10) h)) (ladd (scale (-40) j) (scale 25 a)))
  (62+15*(20*Qz)).
Definition scalar1RB y x := linear1RB x (regH y) (indexJ y) (high y).
Definition axis1RB y x i := match i with
  | cx => Linear.offset x (-3)
  | ch => Linear.offset (regH y) 30
  | cj => Linear.offset (indexJ y) (-11-20*Qz)
  | ca => Linear.offset (high y) (-6-20*Qz)
  end.
Definition slope1RB i : Z := match i with cx | ch => 0 | cj | ca => -1 end.
Definition denom1RB := 40*Mz.
Definition coeffs1RB n f := map (fun a => (scale1RB*a)/denom1RB) (firstn n (coef f)).
Definition check1RB n f e :=
  let q := coeffs1RB n f in
  agrees (scale scale1RB f) (Lin 0 (map (Z.mul denom1RB) q)) &&
  (scale1RB*e =? -2*fold_right Z.add 0 q).
Fixpoint delay1RB (n:nat) f := match n with O => f | S m => lift (delay1RB m f) end.
Definition low1RB n y x i :=
  check1RB n (scale (5^35)
    (lsub (scale aden (axis1RB y x i)) (scale (anum i) (scalar1RB y x))))
    (5^35*(aden*slope1RB i - anum i*15)).
Definition entry1RB y x :=
  check1RB 39 (lsub (scale (5^26*2^56) (scalar1RB y x))
    (scale dnum (delay1RB 39 (Lin 0 [denom1RB])))) (5^26*2^56*15+2*dnum).
Definition return1RB y x :=
  check1RB 55 (lsub (scale (5^36*2^76) (scalar1RB y x))
    (scale lnum (delay1RB 55 (scalar1RB (chart false) (xChart false)))))
    (5^36*2^76*15-lnum*15).
Definition test1RB n main D :=
  match D with
  | Some (y,[p;x]) => main y x && forallb (low1RB n y x) [cx;ch;cj;ca]
  | _ => false end.
