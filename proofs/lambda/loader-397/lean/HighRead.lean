-- maxilism | CC BY 4.0 for original contributions
import HighGraph
import HighCell

/- Insertion preserves exactly the reads below the old length.
   Padding admits any allowed letter. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}
variable {S : Form [t]} {p q : V g (word t)} {m l i : VN g} {y v : V g t} {z : V g (cell t)}

theorem moveCode (i j : VN g) (e : eqF i j ∈ Γ) (b : code z i v ∈ Γ) :
    RPrv M P 1 Γ (code z j v) := by
  let f : Form (n::g) := code (.s z) .z (.s v)
  have h (x : VN g) : f.atV x = code z x v := by simp only [f,Form.atV,codeRen]; rfl
  rw [← h i] at b
  rw [← h j]
  exact RPrv.replace f i j e b

theorem Insert.keepRead (a : Insert Γ S p q m l y) (u : ltN i m ∈ Γ)
    (e : readAt S p m i v ∈ Γ) : RPrv M P 16 Γ (readAt S q l i v) := by
  unfold readAt present at e ⊢
  refine RPrv.andE e (RPrv.andI (.hyp (.head _)) ?_)
  refine RPrv.orE (.tail _ (.head _)) ?_ (RPrv.orR (RPrv.exE (.head _) (RPrv.exHere ?_)))
  · exact .arithF fun _ h => Nat.not_lt_of_le (h _ (.head _)) (h _ (.tail _ (.tail _ (.tail _ u))))
  refine RPrv.andE (.head _) (RPrv.andI ?_ (.hyp (.tail _ (.head _))))
  exact plusPut (.tail _ (.tail _ (.tail _ (plusUp (cell t) (.tail _ (.tail _ (.tail _ a.grow)))))))
    (RPrv.orL (.hyp (.head _)))

theorem Insert.lastRead (a : Insert Γ S p q m l y) (w : limit S + 40 ≤ M)
    (e : eqF m i ∈ Γ) : RPrv M P (100*typeSlot t+303) Γ (readAt S q l i y) := by
  let f := code (.z : V (cell t::g) (cell t)) (.s m) (.s y)
  have c : 7*typeSlot t+100 ≤ M := by unfold limit at w; omega
  have r : sz (Form.ex (cell t) f) ≤ M := by
    have h := codeSize (.z : V (cell t::g) (cell t)) (.s m) (.s y)
    simp only [f,sz,cell,typeSlot] at h ⊢; omega
  unfold readAt present
  refine RPrv.andI (.hyp a.letter) ?_
  refine RPrv.have' _ r ((codeExists m y c).mono (by omega)) ?_
  refine RPrv.orR (RPrv.exE (.head _) (RPrv.exHere (RPrv.andI ?_ ?_)))
  · exact plusPut (.tail _ (plusUp (cell t) (.tail _ a.grow))) (RPrv.orR (.hyp (.head _)))
  · exact (moveCode (.s m) (.s i) (.tail _ (more_mem (cell t) (.tail _ e))) (.head _)).mono (by omega)

theorem Insert.hasRead (a : Insert Γ S p q m l y) (w : limit S + 40 ≤ M)
    (i : VN g) : RPrv M P (100*typeSlot t+310) Γ (.ex t (fiber S q l i)) := by
  have h : 1 ≤ M := by omega
  refine numCases (fun r => r l ≤ r i) (fun r => r i < r l) (by intro r; omega) h ?_ ?_
  · refine RPrv.exI y ?_
    rw [fiberAt]
    exact RPrv.andI (.hyp (.tail _ a.letter)) (RPrv.orL (.hyp (.head _)))
  refine numCases (fun r => r m ≤ r i) (fun r => r i < r m) (by intro r; omega) h ?_ ?_
  · refine RPrv.have' (eqF m i) (Nat.zero_le _) ?_ (RPrv.exI y ?_)
    · apply RPrv.arith
      intro r b
      have e : r m ≤ r i := b _ (.head _)
      have f : r i < r l := b _ (.tail _ (.head _))
      have s : r l = r m + 1 := b _ (.tail _ (.tail _ a.succ))
      omega
    · rw [fiberAt]
      exact ((((a.add _).add _).add _).lastRead w (.head _)).mono (by omega)
  · have e : sz (Form.ex t (fiber S p m i)) ≤ M := by
      have b := fiberSize S p m i
      simp only [sz]; unfold limit at b w; omega
    refine RPrv.have' _ e ((completeAt (.tail _ (.tail _ a.old)) i).mono (by omega)) ?_
    refine RPrv.exE (.head _) (RPrv.exHere ?_)
    exact ((((((a.add _).add _).add _).up t).add _).keepRead
      (.tail _ (more_mem t (a:=ltN i m) (.tail _ (.head _)))) (.head _)).mono (by omega)

theorem Insert.covered (a : Insert Γ S p q m l y) (w : limit S + 40 ≤ M) :
    RPrv M P (100*typeSlot t+500) Γ (complete S q l) := by
  apply RPrv.allI
  exact ((a.up n).hasRead w .z).mono (by omega)

theorem Insert.earlier (a : Insert Γ S p q m l y) (w : limit S + 40 ≤ M)
    (u : ltN i m ∈ Γ) (b : Form.mem q z ∈ Γ) (c : code z i v ∈ Γ) :
    RPrv M P (100*typeSlot t+304) Γ (Form.mem p z) := by
  have r : 7*typeSlot t+100 ≤ M := by unfold limit at w; omega
  have h : sz ((Form.mem p z).or (code z m y)) ≤ M := by
    have k := codeSize z m y
    simp only [sz_or,sz,cell,typeSlot]; omega
  refine RPrv.have' _ h ((plusGet a.grow b).mono (by omega)) ?_
  refine RPrv.orE (.head _) (.hyp (.head _)) ?_
  refine RPrv.have' (eqF i m) (Nat.zero_le _) (codeKey r (.tail _ (.tail _ c)) (.head _)) ?_
  apply RPrv.arithF
  intro x d
  have e : x i = x m := d _ (.head _)
  have j : x i < x m := d _ (.tail _ (.tail _ (.tail _ u)))
  omega

theorem Insert.oldRead (a : Insert Γ S p q m l y) (w : limit S + 40 ≤ M)
    (u : ltN i m ∈ Γ) (e : readAt S q l i v ∈ Γ) :
    RPrv M P (100*typeSlot t+314) Γ (readAt S p m i v) := by
  unfold readAt present at e ⊢
  refine RPrv.andE e (RPrv.andI (.hyp (.head _)) ?_)
  refine RPrv.orE (.tail _ (.head _)) ?_ (RPrv.orR (RPrv.exE (.head _) (RPrv.exHere ?_)))
  · apply RPrv.arithF
    intro r h
    have j : r i < r m := h _ (.tail _ (.tail _ (.tail _ u)))
    have k : r l ≤ r i := h _ (.head _)
    have s : r l = r m+1 := h _ (.tail _ (.tail _ (.tail _ a.succ)))
    omega
  refine RPrv.andE (.head _) (RPrv.andI ?_ (.hyp (.tail _ (.head _))))
  exact (((((((a.add _).add _).add _).up (cell t)).add _).add _).add _).earlier w
    (.tail _ (.tail _ (.tail _ (more_mem (cell t) (.tail _ (.tail _ (.tail _ u))))))) (.head _)
    (.tail _ (.head _))

#print axioms Insert.covered
end FiniteTypes.Ordered.High
