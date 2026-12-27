-- maxilism | CC BY 4.0 for original contributions
import HighMany

/- A least failure cannot be zero or the successor of a smaller failure.
   The parameters of the predicate may have arbitrary finite type. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {M P d : Nat} {Γ : Hyps g} {Δ : Hyps h}

private def failed (a : Form (n::g)) := (allowed numbers (.z : VN (n::g))).conj a.neg
private def initial (a : Form (n::g)) := Form.all n ((zeroF .z).imp a)
private def advance (a : Form (n::g)) := Form.all n (.all n
    ((a.up n).imp ((succF (.s .z) .z).imp (a.ren (keepArg n n)))))

private theorem beforeFailure (a : Form (n::g)) (ρ : Ren g h) (i x : VN h)
    (e : (first (failed a) natOrder).ren (put ρ x) ∈ Δ)
    (u : succF i x ∈ Δ) (w : sz a + 5 ≤ M) : RPrv M P 6 Δ (a.ren (put ρ i)) := by
  refine RPrv.contra ?_ (by rw [sz_ren]; omega)
  refine RPrv.have' ((failed a).ren (put ρ i)) ?_ ?_ ?_
  · simp only [sz_ren,failed,allowed,numbers,sz]; omega
  · exact RPrv.andI (.arith fun _ _ => True.intro) (.hyp (.head _))
  refine RPrv.have' (leN x i) (Nat.zero_le _)
    (win (failed a) natOrder ρ x i (.tail _ (.tail _ e)) (.head _)) ?_
  apply RPrv.arithF
  intro v r
  have k : v x ≤ v i := r _ (.head _)
  have j : v x = v i + 1 := r _ (.tail _ (.tail _ (.tail _ u)))
  omega

private theorem stepAt (a : Form (n::g)) (ρ : Ren g h) (i x : VN h)
    (s : (advance a).ren ρ ∈ Δ) (u : succF i x ∈ Δ)
    (p : RPrv M P 6 Δ (a.ren (put ρ i))) : RPrv M P 12 Δ (a.ren (put ρ x)) := by
  let f := (a.up n).imp ((succF (.s .z) .z).imp (a.ren (keepArg n n)))
  refine openAll (.all n f) ρ i s ?_
  refine openAll f (put ρ i) x (.head _) ?_
  have eq : f.ren (put (put ρ i) x) =
      (a.ren (put ρ i)).imp ((succF i x).imp (a.ren (put ρ x))) := by
    unfold f
    simp only [impRen,dropSlot]
    unfold Form.up
    rw [ren_ren]
    rfl
  rw [eq]
  refine RPrv.impE (.head _) (p.thin fun _ j => .tail _ (.tail _ j)) ?_
  exact RPrv.mp (.head _) (.hyp (.tail _ (.tail _ (.tail _ u))))

private theorem leastSuccess (a : Form (n::g)) (ρ : Ren g h) (x : VN h)
    (b : (initial a).ren ρ ∈ Δ) (s : (advance a).ren ρ ∈ Δ)
    (e : (first (failed a) natOrder).ren (put ρ x) ∈ Δ)
    (w : sz a + 5 ≤ M) : RPrv M P 16 Δ (a.ren (put ρ x)) := by
  refine numCases (fun v => v x = 0) (fun v => 0 < v x)
    (fun v => Nat.eq_zero_or_pos _) (by omega) ?_ ?_
  · refine openAll ((zeroF .z).imp a) ρ x (.tail _ b) ?_
    exact RPrv.mp (a:=zeroF x) (.head _) (.hyp (.tail _ (.head _)))
  refine RPrv.number (.var x) (fun r => r .z = r (.s x) - 1) (Nat.zero_le _)
    (fun v => ⟨v x-1,Nat.sub_le _ _,rfl⟩) ?_
  rw [under₁]
  refine RPrv.have' (succF .z (.s x)) (Nat.zero_le _) ?_ ?_
  · apply RPrv.arith
    intro v r
    have j : v .z = v (.s x) - 1 := r _ (.head _)
    have k : 0 < v (.s x) := r _ (.tail _ (.head _))
    change v (.s x) = v .z + 1
    omega
  refine stepAt a (above n ρ) .z (.s x) (.tail _ (.tail _ (up₀ n (.tail _ s)))) (.head _) ?_
  exact beforeFailure a (above n ρ) .z (.s x)
    (.tail _ (.tail _ (up₁ n (.tail _ e)))) (.head _) w

theorem inductAny (a : Form (n::g)) (x : VN g) (u : wo numbers numberOrder ∈ Γ)
    (l : max 121 (max (high g) (sz a)) + 100 + 16*g.length ≤ M)
    (p : RPrv M P d (zeroF .z::more n Γ) a)
    (q : RPrv M P d (succF (.s .z) .z::a.up n::more n (more n Γ))
      (a.ren (keepArg n n))) : RPrv M P (d+200+6*g.length) Γ (a.atV x) := by
  have b : RPrv M P (d+4) Γ (initial a) := .allI (.impI p)
  have s : RPrv M P (d+8) Γ (advance a) := .allI (.allI (.impI (.impI q)))
  have m : RPrv M P (90+6*g.length) Γ (minimum (failed a) natOrder) := by
    refine manyMin numbers numberOrder a.neg ?_ u
    have r : scale numbers numberOrder ≤ 121 := by decide
    simp only [sz]
    omega
  refine RPrv.mono (d:=d+6*g.length+120) ?_ (by omega)
  refine RPrv.have' (initial a) ?_ (b.mono (by omega)) ?_
  · simp only [initial,sz_all,sz_imp,zeroF,sz,typeSlot]; omega
  refine RPrv.have' (advance a) ?_ ((s.thin fun _ i => .tail _ i).mono (by omega)) ?_
  · simp only [advance,sz_all,sz_imp,succF,sz,sz_ren,sz_up,typeSlot]; omega
  refine RPrv.have' (minimum (failed a) natOrder) ?_
    ((m.thin fun _ i => .tail _ (.tail _ i)).mono (by omega)) ?_
  · refine Nat.le_trans (minBound _ _) ?_
    change max 3 (max (sz (failed a)) 0) + 11 ≤ M
    simp only [failed,allowed,sz_ren,numbers,sz]
    omega
  refine RPrv.contra ?_ (by rw [sz_atV]; omega)
  refine RPrv.impE (a:=.ex n (failed a)) (b:=.ex n (first (failed a) natOrder))
    (.tail _ (.head _)) ?_ ?_
  · exact RPrv.exI x (.andI (.arith fun _ _ => True.intro) (.hyp (.head _)))
  refine RPrv.exE (.head _) ?_
  refine RPrv.have' a (by omega) ?_ ?_
  · have r (f : Form (n::g)) : f.ren (put (wk n) .z) = f :=
      Form.ident _ _ (by intro j v; cases v <;> rfl)
    conv => rhs; rw [← r a]
    refine RPrv.mono (d:=16) ?_ (by omega)
    refine leastSuccess a (wk n) .z ?_ ?_ ?_ (by omega)
    · exact .tail _ (more_mem n (a:=initial a)
        (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    · exact .tail _ (more_mem n (a:=advance a) (.tail _ (.tail _ (.tail _ (.head _)))))
    · rw [r (first (failed a) natOrder)]
      exact .head _
  refine RPrv.andE (a:=failed a) (.tail _ (.head _)) ?_
  refine RPrv.andE (b:=a.neg) (.head _) ?_
  exact RPrv.negE (.tail _ (.head _)) (.hyp (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

#print axioms inductAny
end FiniteTypes.Ordered.High
