(* maxilism. CC BY 4.0 (original contributions). *)
From Coq Require Import ZArith List Lia.
From Cert Require Export Raw. From Disk Require Export ModPoly.
Import ListNotations. Open Scope Z_scope.
Definition film := (Z*poly)%type.
Definition value (f:film) z := fst f+stride*ev (snd f) z.
Definition next T r : film := let '(b,p) := row T ((r+1) mod stride) in
 (b,if (r+1 =? stride) then subst den p [1;1] else p).
Definition linear (f:film) :film := let '(b,p):=f in let v:=4*b+10 in (v mod stride,cplus (v/stride) (scal 4 p)).
Definition outer (U:tab) off (f:film) :film := let '(b,p):=f in let '(c,q):=row U ((b+off) mod stride) in
 (c, subst den q (cplus ((b+off)/stride) p)).
Definition test (f g:film) := andb (fst f =? fst g) (checks den (snd f) (snd g)).
Definition check T F := forallb (fun n => let r:=Z.of_nat n in test (next T r) (F (row T r))) (seq 0 54).
Lemma obtain T F r : check T F=true -> 0<=r<stride -> test (next T r) (F (row T r))=true.
Proof. unfold check; rewrite forallb_forall; intros H B. specialize (H (Z.to_nat r));rewrite Z2Nat.id in H by lia;apply H;apply in_seq;unfold stride in B;lia. Qed.
