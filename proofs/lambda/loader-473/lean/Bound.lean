-- maxilism | CC BY 4.0
import AdqD

/-! From a typing derivation to a refutation tree of explicit size: `Bd.tree`.
    Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
variable {g h l : Ctx} {i j k : Lev} {M P m d : Nat} {Γ Δ : Hyps g} {κ κ' a b : Kind} {G G' : List Kind}

/-- f is total. -/
def totF (f : Nat → Nat) {g : Ctx} : Form g := .all n (.ex n (.ar fun v => v .z = f (v (.s .z))))
theorem totF_ren (f : Nat → Nat) (σ : Ren g h) : (totF f : Form g).ren σ = totF f := rfl
theorem sz_totF (f : Nat → Nat) : sz (totF f : Form g) = 7 := rfl

namespace Prv
variable {c : Form g}
theorem tot0 (hP : 1 ≤ P) : Prv M P (d+4) Γ (totF (fgh 0)) := by
  refine .allI (d:=d+2) (.number (d:=d+1) (.more (.var .z)) (fun v => v .z = v (.s .z)+1) (by simp only [depth]; omega) (fun v => ⟨_,Nat.le_refl _,rfl⟩) ?_)
  exact .exI (.z : V (n::n::g) n) (.arith fun v h => h (fun v => v .z = v (.s .z)+1) (.head _))
theorem totS {f : Nat → Nat} (hM : 7 ≤ M) (m : totF f ∈ Γ) : Prv M P (d+10) Γ (totF fun x => rep f x x) := by
  refine .mono (.allI (d:=d+8) ?_) (Nat.le_refl _)
  refine Prv.induct (Γ:=more n Γ) (.ex n (.ar fun v => v .z = rep f (v (.s .z)) (v (.s (.s .z))))) .z (Nat.le_trans (show 5 ≤ 7 by decide) hM) ?_ ?_
  · refine .mono (.exI (d:=0) (.s .z) (.arith fun v h => ?_)) (by omega)
    have h0 : v .z = 0 := h (fun v => v .z = 0) (.head _)
    show v (.s .z) = rep f (v .z) (v (.s .z))
    rw [h0]; rfl
  · refine .exE (d:=d+6) (a:=.ar fun v => v .z = rep f (v (.s (.s .z))) (v (.s (.s (.s .z))))) (.tail _ (.head _)) ?_
    have m' : (totF f : Form (n::n::n::n::g)) ∈ more n (more n (more n (more n Γ))) :=
      more_mem n (more_mem n (more_mem n (more_mem n m)))
    refine .mono (.allCut (d:=d+4) (B:=.ex n (.ar fun v => v .z = f (v (.s .z)))) (.tail _ (.tail _ (.tail _ m'))) .z rfl ?_) (by omega)
    refine .exE (d:=d+3) (.head _) (.mono (.exI (d:=0) (.z : V (n::n::n::n::n::g) n) (.arith fun v h => ?_)) (by omega))
    have hz : v .z = f (v (.s .z)) := h (fun v => v .z = f (v (.s .z))) (.head _)
    have hy : v (.s .z) = rep f (v (.s (.s (.s .z)))) (v (.s (.s (.s (.s .z))))) :=
      h (fun v => v (.s .z) = rep f (v (.s (.s (.s .z)))) (v (.s (.s (.s (.s .z)))))) (.tail _ (.tail _ (.head _)))
    have hk : v (.s (.s .z)) = v (.s (.s (.s .z)))+1 :=
      h (fun v => v (.s (.s .z)) = v (.s (.s (.s .z)))+1) (.tail _ (.tail _ (.tail _ (.head _))))
    show v .z = rep f (v (.s (.s .z))) (v (.s (.s (.s (.s .z)))))
    rw [hk,hz,hy]; rfl
/-- The functions of the fast-growing hierarchy are total. -/
theorem totJ (hM : 7 ≤ M) (hP : 1 ≤ P) (j : Nat) {Γ : Hyps g} : Prv M P (11*j+4) Γ (totF (fgh j)) := by
  induction j generalizing Γ with
  | zero => exact .tot0 (d:=0) hP
  | succ j ih => exact .mono (.have' (d:=11*j+10) (totF (fgh j)) (by rw [sz_totF]; omega) (ih.mono (by omega)) (.mono (.totS (d:=0) hM (.head _)) (by omega))) (by omega)

/-- Candidates for all type variables. -/
theorem candsK {s : Nat} (hM : 3*s+200 ≤ M) (hP : 5 ≤ P) : (G : List Kind) → (hG : ∀ κ ∈ G, 100*κ.w+200 ≤ s) → {d : Nat} → {g : Ctx} → {Γ : Hyps g} → {c : Form g} →
    (q : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (ρ : Env G h), Ext Γ σ Θ → Cands Θ ρ → Prv M P d Θ (c.ren σ)) →
    Prv M P (d+G.length*(3*(s*s)+s+200)) Γ c
  | [], _, d, _, Γ, c, q => by
    have t := q (fun v => v) Γ .nil Ext.id (fun _ X => nomatch X)
    rw [Form.ident _ _ (fun _ => rfl)] at t
    exact t.mono (Nat.le_add_right _ _)
  | κ::G, hG, d, g, Γ, c, q => by
    have hk := hG κ (.head _)
    refine .mono (candsK (d:=d+3*(s*s)+s+200) hM hP G (fun κ m => hG κ (.tail _ m)) (fun {h} σ Θ ρ e hc => ?_)) (by rw [List.length_cons,Nat.succ_mul (List.length _)]; omega)
    refine .withDf (d:=d) κ ρ hc (by omega) hP hk fun {h'} τ Ξ X e2 mX => ?_
    rw [ren_ren]
    exact q (fun v => τ (σ v)) Ξ (.cons X (ρ.ren τ)) (e.comp e2) ((hc.ext e2).cons mX)

/-- Variable 0 is a value for every term variable. -/
theorem valsK {s : Nat} {ρ : Env G g} {x : VN g} (hM : 3*s+200 ≤ M) (hP : 5 ≤ P) : (E : List (Con G .st)) → (hE : ∀ A ∈ E, A.m ≤ s) → {d : Nat} → {Γ : Hyps g} →
    (hc : Cands Γ ρ) → (hx : .ar (fun v => v x = code false (.var 0)) ∈ Γ) →
    (q : ∀ Θ : Hyps g, (∀ b, b ∈ Γ → b ∈ Θ) → Vals Θ E ρ (E.map fun _ => x) → Prv M P d Θ c) →
    Prv M P (d+1+E.length*(s*s+20)) Γ c
  | [], _, d, Γ, hc, hx, q => (q Γ (fun _ h => h) ⟨rfl,fun i A y a _ => by simp at a⟩).mono (by omega)
  | A::E, hE, d, Γ, hc, hx, q => by
    have hA := hE A (.head _)
    have hq : A.m*A.m ≤ s*s := Nat.mul_le_mul hA hA
    refine .mono (valsK (d:=d+s*s+20) hM hP E (fun A m => hE A (.tail _ m)) hc hx fun Θ i hv => ?_) (by rw [List.length_cons,Nat.succ_mul (List.length _)]; omega)
    refine .mono (.haveCC (d:=d+12) A ρ (hc.sub i) (by omega) hP ?_) (by omega)
    refine .have' (d:=d+11) (In A ρ x) (Nat.le_trans (sz_In _ _ _) (by omega)) (.mono (.inX (d:=0) (.head _) (.tail _ (i _ hx))) (by omega)) ?_
    refine .mono (.have' (d:=d) (.ar fun v => ∃ t, v x = code false t) (Nat.zero_le _) (.arith fun v h => ⟨_,h (fun v => v x = code false (.var 0)) (.tail _ (.tail _ (i _ hx)))⟩) ?_) (by omega)
    exact q _ (fun _ h => .tail _ (.tail _ (.tail _ (i _ h)))) ((hv.sub fun _ h => .tail _ (.tail _ (.tail _ h))).cons (.tail _ (.head _)) (.head _))
end Prv

/-- What the tree of r says about i: a number at least f₇(max(m,i)) for some bound m of the lengths of all reductions from r. -/
def Rr (r : Tm) (i w : Nat) : Prop := ∃ m, Len r m ∧ fgh 7 (max m i) ≤ w
/-- r has a typing derivation in J whose measures are all at most k. -/
def Bd (k : Nat) (r : Tm) : Prop := 100 ≤ k ∧ ∃ (G : List Kind) (E : List (Con G .st)) (C : Con G .st),
  G.length ≤ k ∧ (∀ κ ∈ G, 100*κ.w+200 ≤ k) ∧ E.length ≤ k ∧ (∀ A ∈ E, A.m ≤ k) ∧ r.size ≤ k ∧ J k k G E r C

def hBd (k : Nat) : Nat := (k+1)*kk k + k*(3*(k*k)+k+200) + k*(k*k+20) + k*k + 200

theorem Bd.prv {k : Nat} {r : Tm} (p : Bd k r) : Prv (6*k+1000) (2*k+10) (hBd k) [] (bound (Rr r)) := by
  obtain ⟨hk,G,E,C,gl,gw,el,ew,rs,p⟩ := p
  have main : Adq (6*k+1000) (2*k+10) ((k+1)*kk k) G E r C := fun {_ _} => adq p hk (Nat.le_refl (6*k+1000)) (P:=2*k+10) (by omega)
  have pC := p.le
  have pq : C.m*C.m ≤ k*k := Nat.mul_le_mul pC pC
  have gl' := Nat.mul_le_mul_right (3*(k*k)+k+200) gl
  have el' := Nat.mul_le_mul_right (k*k+20) el
  unfold hBd
  generalize (k+1)*kk k = H at *
  have M7 : 7 ≤ 6*k+1000 := by omega
  show Prv _ _ _ [] (.all n (.ex n (.ar fun v => Rr r (v (.s .z)) (v .z))))
  refine .mono (.allI (d:=H+k*(3*(k*k)+k+200)+k*(k*k+20)+k*k+190) (.have' (d:=H+k*(3*(k*k)+k+200)+k*(k*k+20)+k*k+189) (totF (fgh 7)) (by rw [sz_totF]; omega)
    (.mono (.totJ M7 (by omega) 7) (by omega)) ?_)) (by omega)
  refine .mono (.candsK (d:=H+k*(k*k+20)+k*k+189) (s:=k) (by omega) (by omega) G gw fun {h} σ Θ ρ e hc => ?_) (by omega)
  refine .mono (.xK (d:=H+k*(k*k+20)+k*k+180) (by omega) fun {h1} σ1 Θ1 x e1 hx => ?_) (by omega)
  refine .mono (.valsK (s:=k) (d:=H+k*k+170) (ρ:=ρ.ren σ1) (by omega) (by omega) E ew (hc.ext e1) hx fun Θ2 i2 hv => ?_) (by omega)
  refine .mono (.numIb (d:=H+k*k+160) false r (E.map fun _ => x) (by omega) fun {h3} σ3 Θ3 z e3 hz => ?_) (by omega)
  have e13 : Ext Θ1 σ3 Θ3 := fun b m => e3 b (i2 b m)
  have hc3 : Cands Θ3 ((ρ.ren σ1).ren σ3) := (hc.ext e1).ext e13
  have e03 := (e.comp e1).comp e13
  refine .mono (.haveCC (d:=H+100) C _ hc3 (by omega) (by omega) ?_) (by omega)
  refine .mono (.snE (d:=H+90) (z:=z) (by omega) (.mono (.i1 (d:=H+20) (z:=z) (.head _) (((main _ _ z (hv.ext e3) hc3 hz).thin fun _ h => .tail _ h).mono (by omega))) (by omega)) ?_) (by omega)
  let i0 : VN h3 := σ3 (σ1 (σ .z))
  refine .mono (.number (d:=H+80) (.join (.var .z) (.var (.s i0))) (fun v => v .z = max (v (.s .z)) (v (.s (.s i0)))) (Nat.le_trans (Nat.le_of_eq rfl) (Nat.zero_le _)) (fun v => ⟨_,Nat.le_refl _,rfl⟩) ?_) (by omega)
  have ht : (totF (fgh 7) : Form h3) ∈ Θ3 := e03 _ (.head _)
  have ht' : (totF (fgh 7) : Form (n::n::h3)) ∈ more n (more n Θ3) := more_mem n (more_mem n ht)
  refine .mono (.allCut (d:=H+60) (B:=.ex n (.ar fun v => v .z = fgh 7 (v (.s .z)))) (.tail _ (more_mem n (.tail _ (more_mem n (.tail _ ht))))) .z rfl ?_) (by omega)
  refine .mono (.exE (d:=H+50) (.head _) ?_) (by omega)
  refine .mono (.exI (d:=0) (a:=.ar fun v => Rr r (v (.s (.s (.s (.s i0))))) (v .z)) (.z : V (n::n::n::h3) n) (.arith fun v h => ?_)) (by omega)
  have q1 : v .z = fgh 7 (v (.s .z)) := h (fun v => v .z = fgh 7 (v (.s .z))) (.head _)
  have q2 : v (.s .z) = max (v (.s (.s .z))) (v (.s (.s (.s i0)))) :=
    h (fun v => v (.s .z) = max (v (.s (.s .z))) (v (.s (.s (.s i0))))) (.tail _ (.tail _ (.head _)))
  have q3 : sys.len (v (.s (.s (.s z)))) (v (.s (.s .z))) :=
    h (fun v => sys.len (v (.s (.s (.s z)))) (v (.s (.s .z)))) (.tail _ (.tail _ (.tail _ (arMem (f:=fun v => sys.len (v (.s (.s z))) (v (.s .z))) (arMem (f:=fun v => sys.len (v (.s z)) (v .z)) (.head _))))))
  have q4 := h _ (.tail _ (.tail _ (.tail _ (arMem (arMem (.tail _ (arMem (.tail _ hz))))))))
  obtain ⟨b,t,b1,b2⟩ := q3
  obtain ⟨_,rfl⟩ := code_inj (b1.symm.trans q4)
  show Rr r (v (.s (.s (.s i0)))) (v .z)
  exact ⟨_,b2.sub_back,by rw [q1,q2]; exact Nat.le_refl _⟩

/-- The threshold for the witness (`size_witness`). -/
theorem Bd.tree {k : Nat} {r : Tm} (p : Bd k r) : ∃ K P d, threshold K P d ≤ 2^(4*k+40) ∧ Tree K P d [(bound (Rr r)).neg] := by
  refine ⟨wid (6*k+1000),2*k+10,hBd k,?_,p.prv ⟨by omega,by show 0 ≤ _; omega,fun b h => by cases h⟩ (Nat.le_trans (show 7 ≤ 1000 by decide) (by omega))⟩
  have e1 : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have e2 : (k+1)*(k+1) ≤ 2^k*2^k := Nat.mul_le_mul e1 e1
  have e4 := Nat.mul_le_mul e2 e2
  have f : 2^(4*k+40) = 2^k*2^k*(2^k*2^k)*2^40 := by rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]; congr 1; omega
  have big : 2^20 ≤ 2^40 := Nat.pow_le_pow_right (by decide) (by decide)
  rw [f]
  generalize 2^40 = Z at *
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ e4)
  have n1 : (k+1)*(k+1) = k*k+2*k+1 := by rw [Nat.add_mul,Nat.mul_add]; omega
  have n2 : (k+1)*(k+1) ≤ (k+1)*(k+1)*((k+1)*(k+1)) := Nat.le_mul_of_pos_left _ (by omega)
  have h1 : hBd k ≤ (k+1)*(5000*((k+1)*(k+1))) := by
    have a1 : (k+1)*kk k ≤ (k+1)*(3000*((k+1)*(k+1))) := Nat.mul_le_mul_left _ (by unfold kk; omega)
    have a2 : k*(3*(k*k)+k+200) ≤ (k+1)*(200*((k+1)*(k+1))) := Nat.mul_le_mul (by omega) (by omega)
    have a3 : k*(k*k+20) ≤ (k+1)*(20*((k+1)*(k+1))) := Nat.mul_le_mul (by omega) (by omega)
    have a4 : k*k+200 ≤ (k+1)*(200*((k+1)*(k+1))) := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
    have a5 : (k+1)*(5000*((k+1)*(k+1))) = (k+1)*(3000*((k+1)*(k+1)))+(k+1)*(200*((k+1)*(k+1)))+(k+1)*(20*((k+1)*(k+1)))+(k+1)*(200*((k+1)*(k+1)))+(k+1)*(1580*((k+1)*(k+1))) := by
      rw [← Nat.mul_add,← Nat.mul_add,← Nat.mul_add,← Nat.mul_add]; refine congrArg (fun t => (k+1)*t) ?_; omega
    unfold hBd; omega
  have h2 : (4*(2*k+10)+14)*hBd k ≤ (54*(k+1))*((k+1)*(5000*((k+1)*(k+1)))) := Nat.mul_le_mul (by omega) h1
  have h3 : (54*(k+1))*((k+1)*(5000*((k+1)*(k+1)))) = 270000*((k+1)*(k+1)*((k+1)*(k+1))) := by
    rw [Nat.mul_assoc 54,← Nat.mul_assoc (k+1) (k+1),Nat.mul_left_comm _ 5000,← Nat.mul_assoc 54]
  unfold threshold wid
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ big)
  have h4 := Nat.le_trans h2 (Nat.le_of_eq h3)
  clear h1 h2 h3 f big e1 e2 e4
  omega
end FiniteTypes
