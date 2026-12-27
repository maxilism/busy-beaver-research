-- maxilism | CC BY 4.0 for original contributions
import HighGraph

/- A definable subclass whose parameters are low can be collected once.
   Restricting that set to the alphabet preserves its members and minima. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t : Lev} {M P d : Nat} {Γ : Hyps g}

def wo (S : Form [t]) (T : Form [t,t]) : Form g :=
  .all (pwr t) (minimum ((allowed S .z).conj (.mem (.s .z) .z)) (order T))

theorem woRen (S : Form [t]) (T : Form [t,t]) (ρ : Ren g h) :
    (wo S T).ren ρ = wo S T := by
  have e : (order T).ren (lift t (lift t (lift (pwr t) ρ))) = order T :=
    orderRen T (lift (pwr t) ρ)
  simp only [wo,allRen,minRen,Form.ren,allowedRen,e]
  rfl

theorem woSize (S : Form [t]) (T : Form [t,t]) :
    sz (wo (g:=g) S T) ≤ max (max (sz S) (sz T)) (typeSlot t) + 20 := by
  have b := minBound ((allowed S (.z : V (t::pwr t::g) t)).conj (.mem (.s .z) .z)) (order T)
  rw [wo,sz_all]
  simp only [allowed,order,binary,sz,sz_ren,typeSlot] at b ⊢
  omega

theorem minTransfer (X Y : Form (t::g)) (T : Form (t::t::g))
    (e : Form.all t (X.iffF Y) ∈ Γ) (a : minimum Y T ∈ Γ) :
    RPrv M P 23 Γ (minimum X T) := by
  apply RPrv.impI
  refine RPrv.impE (a:=.ex t Y) (b:=.ex t (first Y T)) (.tail _ a) ?_ ?_
  · refine RPrv.exE (.head _) (RPrv.exHere ?_)
    refine RPrv.allE (a:=(X.iffF Y).ren (keepArg t t))
      (.tail _ (more_mem t (.tail _ e))) .z ?_
    rw [again]
    exact RPrv.iff1 (.head _) (.hyp (.tail _ (.head _)))
  refine RPrv.exE (.head _) (RPrv.exHere ?_)
  refine RPrv.andE (a:=Y) (b:=.all t (beats Y T)) (.head _) ?_
  refine RPrv.allE (a:=(X.iffF Y).ren (keepArg t t)) (.tail _ (.tail _ (.tail _
    (more_mem t (.tail _ (.tail _ e)))))) .z ?_
  rw [again]
  refine RPrv.andI (RPrv.iff2 (.head _) (.hyp (.tail _ (.head _)))) ?_
  apply RPrv.allI
  apply RPrv.impI
  refine RPrv.allE (a:=(beats Y T).ren (keepArg t t)) (.tail _ (.tail _ (.tail _ (.head _)))) .z ?_
  rw [again]
  refine RPrv.mp (a:=Y.ren (keepArg t t)) (.head _) ?_
  have r := more_mem t (more_mem t e)
  let b := (X.iffF Y).ren (keepArg t t)
  refine RPrv.allE (a:=b.ren (keepArg t t)) ?_ .z ?_
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ r)))))))
  rw [again]
  exact RPrv.iff1 (a:=X.ren (keepArg t t)) (.head _) (.hyp (.tail _ (.tail _ (.head _))))

private theorem guardSet (S : Form [t]) (X : Form (t::g)) (p : V g (pwr t))
    (a : IsSet p X ∈ Γ) (s : Form.all t (X.imp (allowed S .z)) ∈ Γ) :
    RPrv M P 13 Γ (.all t (X.iffF ((allowed S .z).conj (.mem (.s p) .z)))) := by
  apply RPrv.allI
  let f := (Form.mem (.s p) .z).iffF X
  let b := X.imp (allowed S .z)
  refine RPrv.allE (a:=f.ren (keepArg t t)) (more_mem t a) .z ?_
  rw [again]
  refine RPrv.allE (a:=b.ren (keepArg t t)) (.tail _ (more_mem t s)) .z ?_
  rw [again]
  refine RPrv.iffI (RPrv.andI (RPrv.mp (.tail _ (.head _)) (.hyp (.head _))) ?_) ?_
  · exact RPrv.iff2 (.tail _ (.tail _ (.head _))) (.hyp (.head _))
  · refine RPrv.andE (.head _) ?_
    exact RPrv.iff1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.hyp (.tail _ (.head _)))

theorem woMinLow (S : Form [t]) (T : Form [t,t]) (X : Form (t::g))
    (lo : Low (typeSlot t) X)
    (w : max (max (sz S) (sz T)) (max (sz X) (typeSlot t)) + 40 ≤ M)
    (e : wo S T ∈ Γ) (sub : RPrv M P d Γ (.all t (X.imp (allowed S .z)))) :
    RPrv M P (d+80) Γ (minimum X (order T)) := by
  let B := Form.all t (X.imp (allowed S .z))
  let k := pwr t
  let X' := X.ren (keepArg t k)
  let Y := (allowed S (.z : V (t::k::g) t)).conj (.mem (.s .z) .z)
  let b := minimum Y (order T)
  have s : sz B ≤ M := by
    simp only [B,sz_all,sz_imp,allowed,sz_ren]; omega
  have l : sz (Form.all t (X'.iffF Y)) ≤ M := by
    simp only [X',Y,allowed,sz_all,sz_iff,sz,sz_ren]; omega
  refine RPrv.have' B s (sub.mono (by omega)) ?_
  refine RPrv.collectI X lo (by omega) ?_
  have r : (minimum X (order T)).up k = minimum X' (order T) := by
    unfold Form.up
    rw [minRen]
    rw [show (order T).ren (lift t (lift t (wk k : Ren g (k::g)))) = order T from orderRen T (wk k)]
    rfl
  rw [r]
  refine RPrv.allE (a:=b.ren (keepArg k k)) (.tail _ (more_mem k (.tail _ e))) .z ?_
  rw [again]
  refine RPrv.have' _ l ?_ ?_
  · refine (guardSet S X' .z (.tail _ (.head _)) ?_).mono (by omega)
    have u : B.up k = .all t (X'.imp (allowed S .z)) := by
      simp only [B,X',Form.up,allRen,impRen,allowedRen]
      rfl
    rw [← u]
    exact .tail _ (.tail _ (.head _))
  · exact (minTransfer X' Y (order T) (.head _) (.tail _ (.head _))).mono (by omega)

theorem woMin (S : Form [t]) (T : Form [t,t]) (X : Form (t::g))
    (lo : high g ≤ typeSlot t)
    (w : max (max (sz S) (sz T)) (max (sz X) (typeSlot t)) + 40 ≤ M)
    (e : wo S T ∈ Γ) (sub : RPrv M P d Γ (.all t (X.imp (allowed S .z)))) :
    RPrv M P (d+80) Γ (minimum X (order T)) :=
  woMinLow S T X (.here _ lo) w e sub

#print axioms woMin
end FiniteTypes.Ordered.High
