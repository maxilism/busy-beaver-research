-- maxilism | CC BY 4.0 for original contributions
import HighRead
import HighBounds

/- At the new key any observed cell must be the inserted one.
   At earlier keys use functionality of the original graph. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}
variable {S : Form [t]} {p q : V g (word t)} {m l i : VN g}
variable {y v u : V g t} {z : V g (cell t)}

theorem Insert.atEnd (a : Insert Γ S p q m l y) (w : limit S + 40 ≤ M)
    (lo : leN m i ∈ Γ) (b : Form.mem q z ∈ Γ) (c : code z i v ∈ Γ) :
    RPrv M P (100*typeSlot t+324) Γ (Eqv v y) := by
  have r : 7*typeSlot t+100 ≤ M := by unfold limit at w; omega
  have h : sz ((Form.mem p z).or (code z m y)) ≤ M := by
    have k := codeSize z m y
    simp only [sz_or,sz,cell,typeSlot]; omega
  refine RPrv.have' _ h ((plusGet a.grow b).mono (by omega)) ?_
  refine RPrv.orE (.head _) ?_ ?_
  · refine RPrv.have' (ltN i m) (Nat.zero_le _)
      (keyBound w (.tail _ (.tail _ a.old)) (.head _) (.tail _ (.tail _ c))) ?_
    exact .arithF fun _ r => Nat.not_lt_of_le (r _ (.tail _ (.tail _ (.tail _ lo)))) (r _ (.head _))
  · exact (codeValue r (.tail _ (.tail _ c)) (.head _)).mono (by omega)

theorem Insert.onlyRead (a : Insert Γ S p q m l y) (w : limit S + 40 ≤ M)
    (lo : leN m i ∈ Γ) (hi : ltN i l ∈ Γ) (h : readAt S q l i v ∈ Γ) :
    RPrv M P (100*typeSlot t+329) Γ (Eqv v y) := by
  unfold readAt present at h
  refine RPrv.andE h (RPrv.orE (.tail _ (.head _)) ?_ (RPrv.exE (.head _) ?_))
  · exact .arithF fun _ r => Nat.not_lt_of_le (r _ (.head _)) (r _ (.tail _ (.tail _ (.tail _ hi))))
  rw [Eqv_up]
  refine RPrv.andE (.head _) ?_
  exact (((((((a.add _).add _).add _).up (cell t)).add _).add _).add _).atEnd w
    (.tail _ (.tail _ (.tail _ (more_mem (cell t) (.tail _ (.tail _ (.tail _ lo)))))))
    (.head _) (.tail _ (.head _))

theorem singleValues (s : single (fiber S p m i) ∈ Γ)
    (b : readAt S p m i v ∈ Γ) (c : readAt S p m i u ∈ Γ) :
    RPrv M P 7 Γ (Eqv v u) := by
  rw [← renId (single (fiber S p m i))] at s
  have e (x : V g t) : (fiber S p m i).ren (put idR x) = readAt S p m i x := by
    simp only [fiber,readRen]; rfl
  rw [← e v] at b
  rw [← e u] at c
  exact singleAt (fiber S p m i) idR v u s b c

theorem Insert.readEq (a : Insert Γ S p q m l y) (w : limit S + 40 ≤ M)
    (hi : ltN i l ∈ Γ) (b : readAt S q l i v ∈ Γ) (c : readAt S q l i u ∈ Γ) :
    RPrv M P (100*typeSlot t+335) Γ (Eqv v u) := by
  have r : typeSlot t+6 ≤ M := by unfold limit at w; omega
  refine numCases (fun x => x m ≤ x i) (fun x => x i < x m) (by intro x; omega) (by omega) ?_ ?_
  · refine RPrv.have' (Eqv v y) (Nat.le_trans (sz_Eqv _ _) r)
      (((a.add _).onlyRead w (.head _) (.tail _ hi) (.tail _ b)).mono (by omega)) ?_
    refine RPrv.have' (Eqv u y) (Nat.le_trans (sz_Eqv _ _) r)
      ((((a.add _).add _).onlyRead w (.tail _ (.head _)) (.tail _ (.tail _ hi))
        (.tail _ (.tail _ c))).mono (by omega)) ?_
    refine RPrv.have' (Eqv y u) (Nat.le_trans (sz_Eqv _ _) r)
      ((eqSymm (.head _)).mono (by omega)) ?_
    exact (eqTrans (.tail _ (.tail _ (.head _))) (.head _)).mono (by omega)
  · have h : sz (single (fiber S p m i)) ≤ M := by
      have f := fiberSize S p m i
      have e := singleSize (fiber S p m i)
      unfold limit at f w; omega
    have s (x : V g t) : sz (readAt S p m i x) ≤ M := by
      have f := readSize S p m i x
      unfold limit at w; omega
    refine RPrv.have' _ h ((singlePos (.tail _ a.old) (.head _)).mono (by omega)) ?_
    refine RPrv.have' _ (s v)
      ((((a.add _).add _).oldRead w (.tail _ (.head _)) (.tail _ (.tail _ b))).mono (by omega)) ?_
    refine RPrv.have' _ (s u)
      (((((a.add _).add _).add _).oldRead w (.tail _ (.tail _ (.head _)))
        (.tail _ (.tail _ (.tail _ c)))).mono (by omega)) ?_
    exact (singleValues (.tail _ (.tail _ (.head _))) (.tail _ (.head _))
      (.head _)).mono (by omega)

theorem Insert.functional (a : Insert Γ S p q m l y) (w : limit S + 40 ≤ M) :
    RPrv M P (100*typeSlot t+500) Γ (functional S q l) := by
  apply RPrv.allI
  apply RPrv.impI
  apply RPrv.allI
  apply RPrv.allI
  apply RPrv.impI
  apply RPrv.impI
  unfold fiber Form.up keepArg
  rw [readRen,readRen]
  exact (((((((a.up n).add _).up t).up t).add _).add _).readEq w
    (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.head _)).mono (by omega)

#print axioms Insert.functional
end FiniteTypes.Ordered.High
