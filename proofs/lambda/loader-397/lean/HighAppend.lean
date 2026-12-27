-- maxilism | CC BY 4.0 for original contributions
import HighClose

/- The only ordering hypotheses are on the letters. Prefix induction binds
   the inserted letter. The projected class has no larger free variables. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}
variable {S : Form [t]} {T : Form [t,t]}

def cost (S : Form [t]) := 2*limit S + 100*typeSlot t + 530

theorem contenderSize (S : Form [t]) (T : Form [t,t]) (m : VN g) :
    sz (contenders (Le.num t) m (words S (.s m)) (index S T (.s m))) ≤ scale S T + 56 := by
  let A := words S (.s m : VN (t::g))
  let D := index S T (.s m : VN (t::g))
  have b : sz A ≤ limit S + 27 := graphSize _ _ _
  have c : sz D ≤ scale S T + 10 := indexSize _ _ _
  have a : 7*typeSlot t+100 ≤ limit S := Nat.le_max_right _ _
  have f : sz (failures (Le.num t) m A) ≤ limit S+37 := by
    have h := extendSize (Le.num t) (.s m : VN (t::g)) .z
    simp only [failures,bad,hasSet,sz,sz_setDef,cell,typeSlot]; omega
  refine Nat.le_trans (firstBound (shift (failures (Le.num t) m A) twice)
    (lex (shift A twice) (moved D twice) pos)) ?_
  have b' := lexSize (shift A twice) (moved D twice) pos
  change max (typeSlot (word t)) (max (sz (shift (failures (Le.num t) m A) twice))
      (sz (lex (shift A twice) (moved D twice) pos))) + 7 ≤ _
  rw [show sz (shift (failures (Le.num t) m A) twice) = sz (failures (Le.num t) m A) from sz_ren _ _]
  have am : sz (shift A twice) = sz A := sz_ren _ _
  have dm : sz (moved D twice) = sz D := sz_ren _ _
  have h : limit S ≤ scale S T := Nat.le_max_left _ _
  simp only [cell,typeSlot]
  omega

theorem OrderedOn.union (o : OrderedOn Γ S T) (m : VN g) (lo : high g ≤ 3)
    (w : scale S T + 100 ≤ M) : RPrv M P (cost S) Γ (unionExists S m) := by
  let D := index S T (.s m : VN (t::g))
  let A := words S (.s m : VN (t::g))
  let C := coords S (.s m : VN (t::g))
  have a : 7*typeSlot t+100 ≤ limit S := Nat.le_max_right _ _
  have b : limit S ≤ scale S T := Nat.le_max_left _ _
  have c : sz T ≤ scale S T := Nat.le_max_right _ _
  have g' : OrderedOn (stage t Γ) S T := (((o.up n).up n).add _).up t
  refine (coordinateAppend (d:=2*limit S+100*typeSlot t+342) (Le.num t)
    m m A C (order T) lo ?_ ?_ ?_ ?_ ?_).mono ?_
  · have h : sz A ≤ limit S + 27 := graphSize _ _ _
    have r : sz C ≤ limit S + 1 := fiberSize _ _ _ _
    rw [show sz (order (g:=n::t::g) T) = sz T from sz_ren _ _]
    omega
  · rw [orderRen]; exact .hyp (g'.up n).trans
  · exact (o.up t).separate (.s m) (by omega)
  · unfold shift A C
    rw [show (words S (.s m : VN (t::g))).ren (lift (word t) (lift t twice)) =
        words S (.s (.s (.s m))) from wordsRen S _ _,coordRen]
    exact (coverage S _ _).mono (by omega)
  · unfold image C
    rw [orderRen,coordRen]
    refine (g'.imageMin _ _ _ ?_ ?_).mono (by omega)
    · have := typeSlot_pos t
      simp only [high,typeSlot]; omega
    · have h := contenderSize S T m
      change max (scale S T) (sz (contenders (Le.num t) m A D)) + 43 ≤ M
      unfold A D; omega
  · unfold cost; omega

theorem OrderedOn.append (o : OrderedOn Γ S T) (m l : VN g) (lo : high g ≤ 3)
    (w : scale S T + 100 ≤ M) (s : succF m l ∈ Γ) :
    RPrv M P (cost S+1) Γ (closedUnderAppend S m l) := by
  have b : limit S ≤ scale S T := Nat.le_max_left _ _
  refine RPrv.have' _ (Nat.le_trans (unionSize S m) (by omega))
    (o.union m lo w) ?_
  exact (closeInsert S m l (by omega) (.head _) (.tail _ s)).mono (by unfold cost; omega)

#print axioms OrderedOn.append
end FiniteTypes.Ordered.High
