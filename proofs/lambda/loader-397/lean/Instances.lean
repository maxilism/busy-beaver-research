-- maxilism | CC BY 4.0 for original contributions
import Minimum

/- Instantiation in the restricted calculus. The relation slot nearest
   the head is the right argument. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered
open Lev BBZ.Free
variable {g h l : Ctx} {k t s : Lev} {M P d : Nat} {Γ : Hyps h} {c : Form h}

abbrev idR : Ren g g := fun v => v
abbrev above (k : Lev) (ρ : Ren g h) : Ren g (k::h) := thenR ρ (wk k)

theorem inst (a : Form (t::g)) (ρ : Ren g h) (p : V h t) :
    (a.ren (lift t ρ)).atV p = a.ren (put ρ p) := by
  unfold Form.atV
  rw [ren_ren]
  exact ren_ext _ _ _ (by intro i v; cases v <;> rfl)

theorem top (a : Form (t::g)) (ρ : Ren g h) :
    a.ren (lift t ρ) = a.ren (put (above t ρ) .z) :=
  ren_ext _ _ _ (by intro i v; cases v <;> rfl)

theorem under₁ (k : Lev) (a : Form (t::g)) (ρ : Ren g h) (p : V h t) :
    (a.ren (put ρ p)).up k = a.ren (put (above k ρ) (.s p)) := by
  unfold Form.up
  rw [ren_ren]
  exact ren_ext _ _ _ (by intro i v; cases v <;> rfl)

theorem under₂ (k : Lev) (a : Form (s::t::g)) (ρ : Ren g h) (p : V h t) (q : V h s) :
    (a.ren (put (put ρ p) q)).up k = a.ren (put (put (above k ρ) (.s p)) (.s q)) := by
  unfold Form.up
  rw [ren_ren]
  apply ren_ext
  intro i v
  cases v with
  | z => rfl
  | s v => cases v <;> rfl

theorem up₀ (k : Lev) {a : Form g} {ρ : Ren g h} (e : a.ren ρ ∈ Γ) :
    a.ren (above k ρ) ∈ more k Γ := by
  have f := more_mem k e
  unfold Form.up at f
  rw [ren_ren] at f
  exact f

theorem up₁ (k : Lev) {a : Form (t::g)} {ρ : Ren g h} {p : V h t}
    (e : a.ren (put ρ p) ∈ Γ) :
    a.ren (put (above k ρ) (.s p)) ∈ more k Γ := by
  rw [← under₁]
  exact more_mem k e

theorem up₂ (k : Lev) {a : Form (s::t::g)} {ρ : Ren g h} {p : V h t} {q : V h s}
    (e : a.ren (put (put ρ p) q) ∈ Γ) :
    a.ren (put (put (above k ρ) (.s p)) (.s q)) ∈ more k Γ := by
  rw [← under₂]
  exact more_mem k e

theorem openEx (a : Form (t::g)) (ρ : Ren g h) (e : (Form.ex t a).ren ρ ∈ Γ)
    (r : RPrv M P d (a.ren (put (above t ρ) .z)::more t Γ) (c.up t)) :
    RPrv M P (d+1) Γ c := by
  apply RPrv.exE (a:=a.ren (lift t ρ)) e
  rwa [top]

theorem giveEx (a : Form (t::g)) (ρ : Ren g h) (p : V h t)
    (r : RPrv M P d Γ (a.ren (put ρ p))) : RPrv M P (d+1) Γ ((Form.ex t a).ren ρ) := by
  apply RPrv.exI (a:=a.ren (lift t ρ)) p
  rwa [inst]

theorem openAll (a : Form (t::g)) (ρ : Ren g h) (p : V h t)
    (e : (Form.all t a).ren ρ ∈ Γ)
    (r : RPrv M P d (a.ren (put ρ p)::Γ) c) : RPrv M P (d+2) Γ c := by
  apply RPrv.allE (a:=a.ren (lift t ρ)) e p
  rwa [inst]

theorem giveAll (a : Form (t::g)) (ρ : Ren g h)
    (r : RPrv M P d (more t Γ) (a.ren (put (above t ρ) .z))) :
    RPrv M P (d+2) Γ ((Form.all t a).ren ρ) := by
  apply RPrv.allI (a:=a.ren (lift t ρ))
  rwa [top]

theorem dropSlot (a : Form (s::g)) (ρ : Ren g h) (p : V h t) (q : V h s) :
    (a.ren (keepArg s t)).ren (put (put ρ p) q) = a.ren (put ρ q) := by
  rw [ren_ren]
  exact ren_ext _ _ _ (by intro i v; cases v <;> rfl)

def beats (F : Form (t::g)) (L : Form (t::t::g)) :=
  (F.ren (keepArg t t)).imp L

def via (X Y : Form (t::g)) (T : Form (t::t::g)) := X.conj (.all t (beats Y T))

theorem viaWin (X F : Form (t::g)) (L : Form (t::t::g)) (ρ : Ren g h) (p q : V h t)
    (fp : (via X F L).ren (put ρ p) ∈ Γ) (fq : F.ren (put ρ q) ∈ Γ) :
    RPrv M P 4 Γ (L.ren (put (put ρ p) q)) := by
  refine RPrv.andE (a:=X.ren (put ρ p)) (b:=(Form.all t (beats F L)).ren (put ρ p)) fp ?_
  refine openAll (beats F L) (put ρ p) q (.tail _ (.head _)) ?_
  refine RPrv.mp (a:=(F.ren (keepArg t t)).ren (put (put ρ p) q)) (.head _) ?_
  rw [dropSlot]
  exact .hyp (.tail _ (.tail _ (.tail _ fq)))

theorem enterVia (X F : Form (t::g)) (L : Form (t::t::g)) (ρ : Ren g h) (p : V h t)
    (fp : RPrv M P d Γ (X.ren (put ρ p)))
    (r : RPrv M P d (F.ren (put (above t ρ) .z)::more t Γ)
      (L.ren (put (put (above t ρ) (.s p)) .z))) :
    RPrv M P (d+5) Γ ((via X F L).ren (put ρ p)) := by
  refine RPrv.andI (fp.mono (by omega)) ?_
  refine giveAll (beats F L) (put ρ p) ?_
  have e : (beats F L).ren (put (above t (put ρ p)) .z) =
      (beats F L).ren (put (put (above t ρ) (.s p)) .z) := by
    apply ren_ext
    intro i v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  rw [e]
  refine RPrv.impI (a:=(F.ren (keepArg t t)).ren (put (put (above t ρ) (.s p)) .z))
    (b:=L.ren (put (put (above t ρ) (.s p)) .z)) ?_
  rwa [dropSlot]

theorem win (F : Form (t::g)) (L : Form (t::t::g)) (ρ : Ren g h) (p q : V h t)
    (fp : (first F L).ren (put ρ p) ∈ Γ) (fq : F.ren (put ρ q) ∈ Γ) :
    RPrv M P 4 Γ (L.ren (put (put ρ p) q)) :=
  viaWin F F L ρ p q fp fq

theorem enterFirst (F : Form (t::g)) (L : Form (t::t::g)) (ρ : Ren g h) (p : V h t)
    (fp : RPrv M P d Γ (F.ren (put ρ p)))
    (r : RPrv M P d (F.ren (put (above t ρ) .z)::more t Γ)
      (L.ren (put (put (above t ρ) (.s p)) .z))) :
    RPrv M P (d+5) Γ ((first F L).ren (put ρ p)) :=
  enterVia F F L ρ p fp r

theorem renId (a : Form g) : a.ren idR = a :=
  Form.ident _ _ (by intro i v; rfl)

end FiniteTypes.Ordered
