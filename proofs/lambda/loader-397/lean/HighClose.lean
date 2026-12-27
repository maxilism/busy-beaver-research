-- maxilism | CC BY 4.0 for original contributions
import HighDomain
import HighValid

/- Once the graph union exists, admissibility of the new letter is
   enough to keep the result in the same alphabet. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}

def unionExists (S : Form [t]) (m : VN g) :=
  Form.all t (total (words S (.s m)) (extend (Le.num t) (.s m) .z))

def insertBody (S : Form [t]) (p : V g (word t)) (m l : VN g) (y : V g t) :=
  (plus (.s p) .z (.s m) (.s y)).conj (graph S .z (.s l))

def closedUnderAppend (S : Form [t]) (m l : VN g) :=
  Form.all t ((allowed S .z).imp (.all (word t) ((words S (.s m)).imp
    (.ex (word t) (insertBody S .z (.s (.s m)) (.s (.s l)) (.s .z))))))

theorem unionSize (S : Form [t]) (m : VN g) : sz (unionExists S m) ≤ limit S + 60 := by
  have e := extendSize (Le.num t) (.s m : VN (t::g)) .z
  have b : sz (words S (.s m : VN (t::g))) ≤ limit S + 27 := graphSize _ _ _
  have a : 7*typeSlot t+100 ≤ limit S := Nat.le_max_right _ _
  simp only [unionExists,total,hasSet,sz_all,sz_imp,sz,sz_setDef,cell,typeSlot] at e ⊢
  omega

theorem closeSize (S : Form [t]) (m l : VN g) :
    sz (closedUnderAppend S m l) ≤ limit S + 60 := by
  have a : sz (words S (.s m : VN (t::g))) ≤ limit S + 27 := graphSize _ _ _
  have b := graphSize S (.z : V (word t::word t::t::g) (word t)) (.s (.s (.s l)))
  have c := codeSize (.z : V (cell t::word t::word t::t::g) (cell t))
    (.s (.s (.s (.s m)))) (.s (.s (.s .z)))
  have s : sz S ≤ limit S := Nat.le_max_left _ _
  have u : 7*typeSlot t+100 ≤ limit S := Nat.le_max_right _ _
  simp only [closedUnderAppend,insertBody,plus,allowed,sz_ren,sz_IsSet,sz_or,
    sz_all,sz_imp,sz,word,cell,typeSlot] at a b c ⊢
  omega

private theorem asPlus (t : Lev) (m : VN g) :
    setDef (extend (Le.num t) (.s m) .z) =
      plus (.s .z : V (word t::word t::t::g) (word t)) .z (.s (.s (.s m))) (.s (.s .z)) := by
  change IsSet .z ((extend (Le.num t) (.s m : VN (t::g)) .z).ren (keepArg (cell t) (word t))) = _
  simp only [extend,Form.or,Form.ren,Pair_ren,Emb_ren]
  rfl

theorem closeInsert (S : Form [t]) (m l : VN g) (w : limit S + 40 ≤ M)
    (e : unionExists S m ∈ Γ) (s : succF m l ∈ Γ) :
    RPrv M P (100*typeSlot t+520) Γ (closedUnderAppend S m l) := by
  let k := word t
  let f := extend (Le.num t) (.s m : VN (t::g)) .z
  let A := words S (.s m : VN (t::g))
  let b := A.imp (hasSet f)
  apply RPrv.allI
  apply RPrv.impI
  refine RPrv.allE (a:=(total A f).ren (keepArg t t)) (.tail _ (more_mem t e)) .z ?_
  rw [again]
  apply RPrv.allI
  refine RPrv.allE (a:=b.ren (keepArg k k)) (.head _) .z ?_
  rw [again]
  apply RPrv.impI
  refine RPrv.impE (a:=A) (b:=hasSet f) (.tail _ (.head _)) (.hyp (.head _)) ?_
  refine RPrv.exE (a:=setDef f) (.head _) (RPrv.exHere ?_)
  unfold f
  rw [asPlus]
  refine RPrv.andI (.hyp (.head _)) ?_
  refine (Insert.valid (p:=.s .z) (m:=.s (.s (.s m))) (y:=.s (.s .z))
    ⟨?_,.head _,?_,?_⟩ w).mono (by omega)
  · exact .tail _ (graphUp k (.tail _ (.head _)))
  · exact .tail _ (more_mem k (.tail _ (.tail _ (.tail _
      (more_mem k (.tail _ (.tail _ (more_mem t s))))))))
  · exact .tail _ (allowedUp k (.tail _ (.tail _ (.tail _
      (allowedUp k (.tail _ (.head _)))))))

#print axioms closeInsert
end FiniteTypes.Ordered.High
