-- maxilism | CC BY 4.0 for original contributions
import Projection

/- One more coordinate breaks ties among winners of the previous round. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered
open Lev BBZ.Free
variable {g h : Ctx} {t i s : Lev} {M P d : Nat} {Γ : Hyps h}

def across (L : Form (t::t::g)) : Form (t::t::t::g) :=
  (L.up t).imp ((L.ren (lift t (lift t (wk t)))).imp
    (L.ren (lift t (wk t))))

def transitive (L : Form (t::t::g)) : Form g :=
  .all t (.all t (.all t (across L)))

def follows (L D K : Form (t::t::g)) :=
  L.imp (((L.ren exchange).imp D).imp K)

def advances (L D K : Form (t::t::g)) : Form g :=
  .all t (.all t (follows L D K))

theorem acrossEq (L : Form (t::t::g)) :
    let ρ : Ren g (t::t::t::g) := thenR (wk t) (thenR (wk t) (wk t))
    let p : V (t::t::t::g) t := .s (.s .z)
    let q : V (t::t::t::g) t := .s .z
    let r : V (t::t::t::g) t := .z
    across L = (L.ren (put (put ρ p) q)).imp
      ((L.ren (put (put ρ q) r)).imp (L.ren (put (put ρ p) r))) := by
  intro ρ p q r
  unfold across Form.up
  congr 1
  · apply ren_ext
    intro i v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  · congr 1 <;> apply ren_ext <;> intro i v <;>
      cases v with
      | z => rfl
      | s v => cases v <;> rfl

theorem chain (L : Form (t::t::g)) (ρ : Ren g h) (p q r : V h t)
    (tr : (transitive L).ren ρ ∈ Γ)
    (pq : L.ren (put (put ρ p) q) ∈ Γ)
    (qr : RPrv M P d Γ (L.ren (put (put ρ q) r))) :
    RPrv M P (d+9) Γ (L.ren (put (put ρ p) r)) := by
  let a := across L
  refine openAll (.all t (.all t a)) ρ p tr ?_
  refine openAll (.all t a) (put ρ p) q (.head _) ?_
  refine openAll a (put (put ρ p) q) r (.head _) ?_
  let σ : Ren (t::t::t::g) h := put (put (put ρ p) q) r
  have e : a.ren σ = (L.ren (put (put ρ p) q)).imp
      ((L.ren (put (put ρ q) r)).imp (L.ren (put (put ρ p) r))) := by
    change ((L.ren (wk t)).ren σ).imp (((L.ren (lift t (lift t (wk t)))).ren σ).imp
      ((L.ren (lift t (wk t))).ren σ)) = _
    rw [ren_ren,ren_ren,ren_ren]
    congr 1
    · congr 1 <;> apply ren_ext <;> intro j v <;>
        cases v with
        | z => rfl
        | s v => cases v <;> rfl
  change RPrv _ _ _ (a.ren σ :: _) _
  rw [e]
  refine RPrv.impE (.head _) (.hyp (.tail _ (.tail _ (.tail _ pq)))) ?_
  refine RPrv.mp (.head _) ?_
  exact qr.thin fun _ j => .tail _ (.tail _ (.tail _ (.tail _ j)))

theorem tied (B : Form (t::g)) (L : Form (t::t::g)) (ρ : Ren g h) (p q : V h t)
    (tr : (transitive L).ren ρ ∈ Γ)
    (wp : (first B L).ren (put ρ p) ∈ Γ)
    (bq : B.ren (put ρ q) ∈ Γ) (qp : L.ren (put (put ρ q) p) ∈ Γ) :
    RPrv M P 18 Γ ((first B L).ren (put ρ q)) := by
  refine enterFirst B L _ _ (.hyp bq) ?_
  refine chain L _ _ (.s p) _ (.tail _ (up₀ t tr)) (.tail _ (up₂ t qp)) ?_
  exact win B L _ _ _ (.tail _ (up₁ t wp)) (.head _)

theorem advance (L D K : Form (t::t::g)) (ρ : Ren g h) (p q : V h t)
    (ad : (advances L D K).ren ρ ∈ Γ)
    (pq : RPrv M P d Γ (L.ren (put (put ρ p) q)))
    (next : RPrv M P d (L.ren (put (put ρ q) p)::Γ) (D.ren (put (put ρ p) q))) :
    RPrv M P (d+9) Γ (K.ren (put (put ρ p) q)) := by
  let a := follows L D K
  let σ : Ren (t::t::g) h := put (put ρ p) q
  refine openAll (.all t a) ρ p ad ?_
  refine openAll a (put ρ p) q (.head _) ?_
  have e : a.ren σ = (L.ren σ).imp
      (((L.ren (put (put ρ q) p)).imp (D.ren σ)).imp (K.ren σ)) := by
    change (L.ren σ).imp ((((L.ren exchange).ren σ).imp (D.ren σ)).imp (K.ren σ)) = _
    rw [ren_ren]
    congr 3
    apply ren_ext
    intro j v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  change RPrv _ _ _ (a.ren σ :: _) _
  rw [e]
  refine RPrv.impE (.head _) ((pq.thin fun _ j => .tail _ (.tail _ j)).mono (by omega)) ?_
  refine RPrv.mp (.head _) (RPrv.impI ?_)
  apply next.thin
  intro b j
  rcases List.mem_cons.mp j with rfl|j
  · exact .head _
  · exact .tail _ (.tail _ (.tail _ (.tail _ j)))

theorem inClass (B : Form (t::g)) (L : Form (t::t::g)) (ρ : Ren g h) (p : V h t)
    (e : (first B L).ren (put ρ p) ∈ Γ) :
    RPrv M P 1 Γ (B.ren (put ρ p)) :=
  .andE (a:=B.ren (put ρ p)) (b:=(Form.all t (beats B L)).ren (put ρ p)) e (.hyp (.head _))

theorem advanceWinner (B : Form (t::g)) (L D K : Form (t::t::g)) (ρ : Ren g h) (p : V h t)
    (tr : (transitive L).ren ρ ∈ Γ)
    (ad : (advances L D K).ren ρ ∈ Γ)
    (e : (first (first B L) D).ren (put ρ p) ∈ Γ)
    (l : sz (first B L) ≤ M) :
    RPrv M P 34 Γ ((first B K).ren (put ρ p)) := by
  let F := first B L
  refine RPrv.andE (a:=F.ren (put ρ p)) (b:=(Form.all t (beats F D)).ren (put ρ p)) e ?_
  refine enterFirst B K ρ p ((inClass B L ρ p (.head _)).mono (by decide)) ?_
  refine advance L D K _ _ _ (.tail _ (up₀ t (.tail _ (.tail _ ad)))) ?_ ?_
  · exact (win B L _ _ _ (.tail _ (up₁ t (.head _))) (.head _)).mono (by decide)
  refine RPrv.have' (F.ren (put (above t ρ) .z)) (by rw [sz_ren]; exact l) ?_ ?_
  · refine tied B L _ (.s p) _ ?_ ?_ (.tail _ (.head _)) (.head _)
    · exact .tail _ (.tail _ (up₀ t (.tail _ (.tail _ tr))))
    · exact .tail _ (.tail _ (up₁ t (.head _)))
  · refine (win F D _ _ _ ?_ (.head _)).mono (by decide)
    exact .tail _ (.tail _ (.tail _ (up₁ t (.tail _ (.tail _ e)))))

theorem refineMinimum (B : Form (t::g)) (L D K : Form (t::t::g))
    {Δ : Hyps g} (tr : transitive L ∈ Δ) (ad : advances L D K ∈ Δ)
    (old : minimum B L ∈ Δ) (next : minimum (first B L) D ∈ Δ)
    (l : sz (first B L) ≤ M) : RPrv M P 42 Δ (minimum B K) := by
  let F := first B L
  apply RPrv.impI
  refine RPrv.impE (a:=.ex t B) (b:=.ex t F) (.tail _ old) (.hyp (.head _)) ?_
  refine RPrv.impE (a:=.ex t F) (b:=.ex t (first F D)) (.tail _ (.tail _ next)) (.hyp (.head _)) ?_
  refine RPrv.exE (.head _) (RPrv.exHere ?_)
  have id : ∀ a : Form (t::g), a.ren (put (wk t) .z) = a :=
    fun a => Form.ident _ _ (by intro j v; cases v <;> rfl)
  rw [← id (first B K),← id (first F D)]
  refine advanceWinner B L D K (wk t) .z ?_ ?_ (.head _) l
  · exact .tail _ (more_mem t (.tail _ (.tail _ (.tail _ tr))))
  · exact .tail _ (more_mem t (.tail _ (.tail _ (.tail _ ad))))

#print axioms refineMinimum
end FiniteTypes.Ordered
