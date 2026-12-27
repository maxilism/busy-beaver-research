-- maxilism | CC BY 4.0 for original contributions
import HighBounds

/- On valid words, comparisons both ways through the length force equality.
   The order only compares allowed letters. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}
variable {S : Form [t]} {T : Form [t,t]}
variable {p q : V g (word t)} {m i : VN g} {v : V g t} {z : V g (cell t)}

def ahead (S : Form [t]) (T : Form [t,t]) (p q : V g (word t)) (m i : VN g) :=
  dominates (fiber S p m i) (fiber S q m i) (order T)

def sweep (S : Form [t]) (T : Form [t,t]) (p q : V g (word t)) (m : VN g) :=
  upto (ahead S T (.s p) (.s q) (.s m) .z) m

def scale (S : Form [t]) (T : Form [t,t]) := max (limit S) (sz T)

theorem aheadRen (S : Form [t]) (T : Form [t,t]) (p q : V g (word t))
    (m i : VN g) (ρ : Ren g h) :
    (ahead S T p q m i).ren ρ = ahead S T (ρ p) (ρ q) (ρ m) (ρ i) := by
  let Y := fiber S q m i
  have e : (Y.ren (keepArg t t)).ren (lift t (lift t ρ)) =
      (Y.ren (lift t ρ)).ren (keepArg t t) :=
    ren_two _ _ _ _ _ (by intro j x; cases x <;> rfl)
  have o : (order T).ren (lift t (lift t ρ)) = order T := orderRen T ρ
  unfold Y at e
  simp only [ahead,dominates,via,beats,Form.ren,allRen,impRen,e,fiberRen,o]

theorem sweepRen (S : Form [t]) (T : Form [t,t]) (p q : V g (word t)) (m : VN g)
    (ρ : Ren g h) : (sweep S T p q m).ren ρ = sweep S T (ρ p) (ρ q) (ρ m) := by
  simp only [sweep,upto,allRen,impRen,ltN,Form.ren,aheadRen]; rfl

theorem aheadSize (S : Form [t]) (T : Form [t,t]) (p q : V g (word t)) (m i : VN g) :
    sz (ahead S T p q m i) ≤ scale S T + 10 := by
  have a := fiberSize S p m i
  have b := fiberSize S q m i
  have h : 7*typeSlot t + 100 ≤ limit S := Nat.le_max_right _ _
  simp only [ahead,scale,dominates,via,beats,order,binary,sz,sz_all,sz_imp,sz_ren]
  omega

theorem antiUp (k : Lev) (a : anti (order T) ∈ Γ) : anti (order T) ∈ more k Γ := by
  have u := more_mem k a
  unfold Form.up at u
  rw [antiRen,show (order T).ren (lift t (lift t (wk k : Ren g (k::g)))) = order T from orderRen _ _] at u
  exact u

theorem sweepUp (k : Lev) (a : sweep S T p q m ∈ Γ) :
    sweep S T (.s p) (.s q) (.s m) ∈ more k Γ := by
  have u := more_mem k a
  unfold Form.up at u
  rwa [sweepRen] at u

theorem atPos (a : sweep S T p q m ∈ Γ) (l : ltN i m ∈ Γ) :
    RPrv M P 3 Γ (ahead S T p q m i) := by
  have e := atIndex (M:=M) (P:=P) (d:=0) (ahead S T (.s p) (.s q) (.s m) .z) i m a (.hyp l)
  unfold Form.atV at e
  rw [aheadRen] at e
  exact e

theorem tieCell (w : scale S T+40 ≤ M)
    (a : anti (order T) ∈ Γ) (b : graph S p m ∈ Γ)
    (e : sweep S T p q m ∈ Γ) (f : sweep S T q p m ∈ Γ)
    (r : Form.mem p z ∈ Γ) (c : code z i v ∈ Γ)
    (h : allowed S v ∈ Γ) (j : ltN i m ∈ Γ) :
    RPrv M P (2*limit S + 100*typeSlot t+320) Γ (.mem q z) := by
  have sw : 7*typeSlot t+100 ≤ limit S := Nat.le_max_right _ _
  have lw : limit S+40 ≤ M := by unfold scale at w; omega
  have x := fiberSize S p m i
  have y := fiberSize S q m i
  have s := singleSize (fiber S p m i)
  refine RPrv.have' (single (fiber S p m i)) (by omega) ((singlePos b j).mono (by omega)) ?_
  refine RPrv.have' _ (Nat.le_trans (aheadSize S T p q m i) (by omega))
    (((atPos e j).thin fun _ u => .tail _ u).mono (by omega)) ?_
  refine RPrv.have' _ (Nat.le_trans (aheadSize S T q p m i) (by omega))
    (((atPos f j).thin fun _ u => .tail _ (.tail _ u)).mono (by omega)) ?_
  refine RPrv.have' ((fiber S p m i).atV v) (by rw [sz_atV]; omega) ?_ ?_
  · rw [fiberAt]
    exact ((readFrom (m:=m) r c h).thin fun _ u => .tail _ (.tail _ (.tail _ u))).mono (by omega)
  refine RPrv.have' ((fiber S q m i).atV v) (by rw [sz_atV]; omega) ?_ ?_
  · refine (transferValue _ _ (order T) v (by omega) ?_ (.tail _ (.tail _ (.head _)))
      (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)).mono (by omega)
    exact .tail _ (.tail _ (.tail _ (.tail _ a)))
  · rw [fiberAt S q]
    refine (readCell (S:=S) (v:=v) (i:=i) (m:=m) (by omega) (.head _) ?_ ?_).mono (by omega)
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ c))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ j))))

theorem tieMove (w : scale S T+40 ≤ M)
    (a : anti (order T) ∈ Γ) (b : graph S p m ∈ Γ)
    (e : sweep S T p q m ∈ Γ) (f : sweep S T q p m ∈ Γ) (r : Form.mem p z ∈ Γ) :
    RPrv M P (2*limit S + 100*typeSlot t+325) Γ (.mem q z) := by
  have l := locatedSize S z m
  refine RPrv.have' (located S z m) (by unfold scale at w; omega) ((locate b r).mono (by omega)) ?_
  unfold located
  refine RPrv.exE (.head _) (RPrv.andE (.head _) ?_)
  refine RPrv.exE (.tail _ (.head _)) (RPrv.andE (.head _) ?_)
  refine tieCell (p:=.s (.s p)) (m:=.s (.s m)) (i:=.s .z) (v:=.z) w ?_ ?_ ?_ ?_ ?_
    (.tail _ (.head _)) (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
  · exact .tail _ (.tail _ (.tail _ (antiUp t (.tail _ (.tail _ (.tail _ (antiUp n (.tail _ a))))))))
  · exact .tail _ (.tail _ (.tail _ (graphUp t (.tail _ (.tail _ (.tail _ (graphUp n (.tail _ b))))))))
  · exact .tail _ (.tail _ (.tail _ (sweepUp t (.tail _ (.tail _ (.tail _ (sweepUp n (.tail _ e))))))))
  · exact .tail _ (.tail _ (.tail _ (sweepUp t (.tail _ (.tail _ (.tail _ (sweepUp n (.tail _ f))))))))
  · exact .tail _ (.tail _ (.tail _ (more_mem t (.tail _ (.tail _ (.tail _ (more_mem n (.tail _ r))))))))

theorem graphEq (w : scale S T+40 ≤ M) (a : anti (order T) ∈ Γ)
    (b : graph S p m ∈ Γ) (c : graph S q m ∈ Γ)
    (e : sweep S T p q m ∈ Γ) (f : sweep S T q p m ∈ Γ) :
    RPrv M P (2*limit S + 100*typeSlot t+330) Γ (same p q) := by
  apply RPrv.allI
  apply RPrv.iffI
  · exact tieMove w (.tail _ (antiUp _ a)) (.tail _ (graphUp _ b))
      (.tail _ (sweepUp _ e)) (.tail _ (sweepUp _ f)) (.head _)
  · exact tieMove w (.tail _ (antiUp _ a)) (.tail _ (graphUp _ c))
      (.tail _ (sweepUp _ f)) (.tail _ (sweepUp _ e)) (.head _)

#print axioms graphEq
end FiniteTypes.Ordered.High
