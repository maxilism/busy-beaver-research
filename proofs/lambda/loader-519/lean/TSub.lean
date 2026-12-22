-- maxilism | CC BY 4.0
import TCon

/-! The substitution lemma and conversion for the interpretation of constructors, proved in the
    calculus with explicit heights. Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
variable {g h l : Ctx} {i j k : Lev} {M P d d' : Nat} {Γ Δ : Hyps g} {κ κ' a b : Kind}

namespace Prv
variable {A A' D D' c : Form g}
/-- The size of the goal may be used. -/
theorem bySz (f : sz A ≤ M → Prv M P d Γ A) : Prv M P d Γ A := fun s z => f z s z
theorem bySm (f : Small M Γ → Prv M P d Γ A) : Prv M P d Γ A := fun s z => f s s z
theorem iffRefl : Prv M P (d+3) Γ (A.iffF A) := .iffI (.hyp (.head _)) (.hyp (.head _))
theorem iffSymm (p : Prv M P d Γ (A.iffF D)) : Prv M P (d+6) Γ (D.iffF A) :=
  .bySz fun z => .have' (d:=d+5) (A.iffF D) (by rw [sz_iff] at *; omega) (.mono p (by omega))
    (.mono (.iffI (d:=2) (.iff2 (d:=0) (.tail _ (.head _)) (.hyp (.head _))) (.iff1 (d:=0) (.tail _ (.head _)) (.hyp (.head _)))) (by omega))
theorem cConj (p : Prv M P d Γ (A.iffF A')) (q : Prv M P d Γ (D.iffF D')) :
    Prv M P (d+10) Γ ((A.conj D).iffF (A'.conj D')) := by
  refine .bySz fun z => .have' (d:=d+9) (A.iffF A') (by simp only [sz_iff,sz] at *; omega) (.mono p (by omega)) ?_
  refine .have' (d:=d+8) (D.iffF D') (by simp only [sz_iff,sz] at *; omega) (.mono (q.thin fun _ h => .tail _ h) (by omega)) ?_
  refine .mono (.iffI (d:=4) (.andE (d:=3) (.head _) (.andI (d:=2) ?_ ?_)) (.andE (d:=3) (.head _) (.andI (d:=2) ?_ ?_))) (by omega)
  · exact .iff1 (d:=0) (a:=A) (b:=A') (by inn) (.hyp (by inn))
  · exact .iff1 (d:=0) (a:=D) (b:=D') (by inn) (.hyp (by inn))
  · exact .iff2 (d:=0) (a:=A) (b:=A') (by inn) (.hyp (by inn))
  · exact .iff2 (d:=0) (a:=D) (b:=D') (by inn) (.hyp (by inn))
theorem cImp (p : Prv M P d Γ (A.iffF A')) (q : Prv M P d Γ (D.iffF D')) :
    Prv M P (d+13) Γ ((A.imp D).iffF (A'.imp D')) := by
  refine .bySz fun z => .have' (d:=d+12) (A.iffF A') (by simp only [sz_iff,sz_imp] at *; omega) (.mono p (by omega)) ?_
  refine .have' (d:=d+11) (D.iffF D') (by simp only [sz_iff,sz_imp] at *; omega) (.mono (q.thin fun _ h => .tail _ h) (by omega)) ?_
  refine .mono (.iffI (d:=7) (.impI (d:=5) ?_) (.impI (d:=5) ?_)) (by omega)
  · exact .iff1 (d:=3) (a:=D) (b:=D') (by inn) (.mp (d:=2) (a:=A) (b:=D) (by inn) (.iff2 (d:=0) (a:=A) (b:=A') (by inn) (.hyp (.head _))))
  · exact .iff2 (d:=3) (a:=D) (b:=D') (by inn) (.mp (d:=2) (a:=A') (b:=D') (by inn) (.iff1 (d:=0) (a:=A) (b:=A') (by inn) (.hyp (.head _))))
theorem allHere {B : Form (k::g)} (m : Form.all k B ∈ Γ) : Prv M P (d+1) (more k Γ) B := by
  have t := Prv.all (M:=M) (P:=P) (d:=d) (a:=B.ren (lift k (wk k))) (more_mem k m) .z
  exact cast (congrArg (Prv M P (d+1) (more k Γ)) (again B)) t
theorem cAll {B B' : Form (k::g)} (p : Prv M P d (more k Γ) (B.iffF B')) : Prv M P (d+10) Γ ((Form.all k B).iffF (Form.all k B')) := by
  have go : ∀ {Θ : Hyps g} (b : Form g), (∀ x, x ∈ Γ → x ∈ Θ) → ∀ x, x ∈ more k Γ → x ∈ more k (b::Θ) := by
    intro Θ b s x m
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    exact more_mem k (.tail _ (s _ hu))
  refine .bySz fun z => .iffI (d:=d+7) (.allI (d:=d+5) ?_) (.allI (d:=d+5) ?_)
  · refine .have' (d:=d+4) (B.iffF B') (by simp only [sz_iff,sz_all] at *; omega) (.mono (p.thin (go _ fun _ h => h)) (by omega)) ?_
    exact .mono (.iff1 (d:=1) (.head _) (.thin (.allHere (d:=0) (.head _)) fun _ h => .tail _ h)) (by omega)
  · refine .have' (d:=d+4) (B.iffF B') (by simp only [sz_iff,sz_all] at *; omega) (.mono (p.thin (go _ fun _ h => h)) (by omega)) ?_
    exact .mono (.iff2 (d:=1) (.head _) (.thin (.allHere (d:=0) (.head _)) fun _ h => .tail _ h)) (by omega)
theorem cEx {B B' : Form (k::g)} (p : Prv M P d (more k Γ) (B.iffF B')) : Prv M P (d+10) Γ ((Form.ex k B).iffF (Form.ex k B')) := by
  have go : ∀ (b : Form g) (b' : Form (k::g)) x, x ∈ more k Γ → x ∈ b'::more k (b::Γ) := by
    intro b b' x m
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    exact .tail _ (more_mem k (.tail _ hu))
  refine .bySz fun z => .iffI (d:=d+7) (.exE (d:=d+6) (.head _) (.exHere (d:=d+5) ?_)) (.exE (d:=d+6) (.head _) (.exHere (d:=d+5) ?_))
  · refine .have' (d:=d+4) (B.iffF B') (by simp only [sz_iff,sz] at *; omega) (.mono (p.thin (go _ _)) (by omega)) ?_
    exact .mono (.iff1 (d:=0) (.head _) (.hyp (.tail _ (.head _)))) (by omega)
  · refine .have' (d:=d+4) (B.iffF B') (by simp only [sz_iff,sz] at *; omega) (.mono (p.thin (go _ _)) (by omega)) ?_
    exact .mono (.iff2 (d:=0) (.head _) (.hyp (.tail _ (.head _)))) (by omega)
/-- Equivalent classes have the same objects. -/
theorem cRep {X : V g κ.lv} {C D : Cls κ g} {s : Nat} (eC : C.Le s) (eD : D.Le s) (l : max (32*κ.w+10) s + 7 + 7*κ.w ≤ M)
    (p : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (r : Args κ h) (z : VN h), (∀ b, b ∈ Γ → b.ren σ ∈ Θ) →
      Prv M P d Θ ((C.fn σ r z).iffF (D.fn σ r z))) :
    Prv M P (d+4*κ.w+20) Γ ((Rep κ X C).iffF (Rep κ X D)) := by
  have w := κ.w_pos
  refine .mono (.iffI (d:=d+4*κ.w+17) ?_ ?_) (by omega)
  · refine .mono (.repI (d:=d+2*κ.w+10) ?_ ?_) (by omega)
    · intro h σ Θ r z i m
      have t := i _ (.head _); rw [Rep_ren] at t
      have := eC σ r z; have := eD σ r z
      refine .have' (d:=d+2*κ.w+9) _ (by rw [sz_iff]; omega) (.mono (p σ Θ r z fun b h => i b (.tail _ h)) (by omega)) ?_
      exact .mono (.iff1 (.head _) (.repOut (d:=0) (.tail _ t) (Cls.Le.at eC σ) l (.hyp (.tail _ m)))) (by omega)
    · intro h σ Θ r z i m
      have t := i _ (.head _); rw [Rep_ren] at t
      have := eC σ r z; have := eD σ r z
      refine .have' (d:=d+2*κ.w+9) _ (by rw [sz_iff]; omega) (.mono (p σ Θ r z fun b h => i b (.tail _ h)) (by omega)) ?_
      exact .mono (.repIn (.tail _ t) (Cls.Le.at eC σ) l (.iff2 (d:=0) (.head _) (.hyp (.tail _ m)))) (by omega)
  · refine .mono (.repI (d:=d+2*κ.w+10) ?_ ?_) (by omega)
    · intro h σ Θ r z i m
      have t := i _ (.head _); rw [Rep_ren] at t
      have := eC σ r z; have := eD σ r z
      refine .have' (d:=d+2*κ.w+9) _ (by rw [sz_iff]; omega) (.mono (p σ Θ r z fun b h => i b (.tail _ h)) (by omega)) ?_
      exact .mono (.iff2 (.head _) (.repOut (d:=0) (.tail _ t) (Cls.Le.at eD σ) l (.hyp (.tail _ m)))) (by omega)
    · intro h σ Θ r z i m
      have t := i _ (.head _); rw [Rep_ren] at t
      have := eC σ r z; have := eD σ r z
      refine .have' (d:=d+2*κ.w+9) _ (by rw [sz_iff]; omega) (.mono (p σ Θ r z fun b h => i b (.tail _ h)) (by omega)) ?_
      exact .mono (.repIn (.tail _ t) (Cls.Le.at eD σ) l (.iff1 (d:=0) (.head _) (.hyp (.tail _ m)))) (by omega)
end Prv

/-! ### Substitution -/
variable (S : Sys) {G G' : List Kind}
/-- The objects ρ2 represent the constructors θ, whose variables name the objects ρ. -/
def Sub (Γ : Hyps g) (θ : CSub G G') (ρ : Env G' g) (ρ2 : Env G g) : Prop :=
  ∀ κ (X : CV G κ), (∃ Y, θ κ X = .var Y ∧ ρ2.get X = ρ.get Y) ∨ Rep κ (ρ2.get X) (cls S (θ κ X) ρ) ∈ Γ
variable {S}
theorem Sub.ren {θ : CSub G G'} {ρ : Env G' g} {ρ2 : Env G g} (s : Sub S Γ θ ρ ρ2) (σ : Ren g h) {Θ : Hyps h}
    (i : ∀ b, b ∈ Γ → b.ren σ ∈ Θ) : Sub S Θ θ (ρ.ren σ) (ρ2.ren σ) := by
  intro κ X
  rcases s κ X with ⟨Y,e,f⟩|m
  · exact .inl ⟨Y,e,by rw [Env.get_ren,Env.get_ren,f]⟩
  · refine .inr ?_
    have t := i _ m
    rwa [Rep_ren,cls_at,← Env.get_ren ρ2 σ X] at t
theorem Sub.lift {θ : CSub G G'} {ρ : Env G' g} {ρ2 : Env G g} (s : Sub S Γ θ ρ ρ2) (x : V g a.lv) :
    Sub S Γ (θ.lift a) (.cons x ρ) (.cons x ρ2) := by
  intro κ X
  cases X with
  | z => exact .inl ⟨.z,rfl,rfl⟩
  | s X =>
    rcases s κ X with ⟨Y,e,f⟩|m
    · exact .inl ⟨.s Y,by simp only [CSub.lift,e]; rfl,f⟩
    · exact .inr (by simp only [CSub.lift]; rw [cls_wk]; exact m)
theorem Sub.sub {θ : CSub G G'} {ρ : Env G' g} {ρ2 : Env G g} (s : Sub S Γ θ ρ ρ2) (i : ∀ b, b ∈ Γ → b ∈ Δ) : Sub S Δ θ ρ ρ2 :=
  fun κ X => (s κ X).imp id (i _)

/-- Substitution lemma: interpreting C[θ] is interpreting C at objects for θ. -/
theorem sub_iff (C : Con G κ) (θ : CSub G G') {g : Ctx} {Γ : Hyps g} (ρ : Env G' g) (ρ2 : Env G g) (s : Sub S Γ θ ρ ρ2)
    (l : 2*(C.sub θ).m + 2*C.m + 200 ≤ M) (r : Args κ g) (z : VN g) :
    Prv M P (d+C.m) Γ ((I S (C.sub θ) ρ r z).iffF (I S C ρ2 r z)) := by
  induction C generalizing G' g d with
  | @var G κ X =>
    have w := (θ _ X).w_le; have wp := κ.w_pos
    simp only [Con.sub,Con.m] at l
    simp only [Con.sub,I,Con.m]
    rcases s _ X with ⟨Y,e,f⟩|m
    · rw [e,f]; exact .mono (.iffRefl (d:=0)) (by omega)
    · refine .mono (.iffSymm ?_) (?_ : d+2*κ.w+3+6 ≤ _)
      · have t := Prv.repE (M:=M) (P:=P) (d:=d) m (cls_Le S _ _) (by omega) r z
        rwa [cls_id] at t
      · omega
  | lam C ih =>
    cases r with | cons x r =>
    simp only [Con.sub,Con.m] at l
    exact .mono (ih (d:=d) _ (.cons x ρ) (.cons x ρ2) (s.lift x) (by omega) r z) (by simp only [Con.m]; omega)
  | @app G a b C D p q =>
    simp only [Con.sub,Con.m] at l
    have w := D.w_le; have wp := a.w_pos; have w1 := (D.sub θ).w_le; have w2 := C.w_le
    simp only [Kind.w] at w2
    simp only [Con.sub]; rw [I_app,I_app]
    have s1 : Sub S (more a.lv Γ) θ (ρ.ren (wk a.lv)) (ρ2.ren (wk a.lv)) := s.ren _ fun _ h => more_mem _ h
    refine .mono (.cEx (.cConj (d:=d+max C.m (D.m+4*a.w+20)) ?_ (.mono (p (d:=d) θ _ _ s1 (by omega) _ _) (by omega)))) (by simp only [Con.m]; omega)
    refine .mono (.cRep (d:=d+D.m) (s:=max (D.sub θ).m D.m) (fun _ _ _ => Nat.le_trans (cls_Le S _ _ _ _ _) (Nat.le_max_left _ _))
      (fun _ _ _ => Nat.le_trans (cls_Le S _ _ _ _ _) (Nat.le_max_right _ _)) (by omega) ?_) (by omega)
    intro h σ Θ r z i
    exact q θ _ _ (s1.ren σ i) (by omega) r z
  | fn q A B p t =>
    simp only [Con.sub,Con.m] at l
    simp only [Con.sub,I]
    have s1 : Sub S (more n (more n Γ)) θ (ρ.ren fun v => .s (.s v)) (ρ2.ren fun v => .s (.s v)) :=
      s.ren _ fun b h => by have u := more_mem n (more_mem n h); rwa [Form.up,Form.up,ren_ren] at u
    refine .mono (.cConj (d:=d+A.m+B.m+46) (.mono (.iffRefl (d:=0)) (by omega)) (.cAll (d:=d+A.m+B.m+36) (.cAll (d:=d+A.m+B.m+26)
      (.cImp (d:=d+A.m+B.m+13) (.mono (p (d:=d) θ _ _ s1 (by omega) _ _) (by omega)) (.cImp (d:=d+A.m+B.m) (.mono (.iffRefl (d:=0)) ?_)
        (.mono (t (d:=d) θ _ _ s1 (by omega) _ _) (by omega))))))) (by simp only [Con.m]; omega)
    have := A.w_le; simp only [Kind.w] at this; omega
  | all κ C ih =>
    simp only [Con.sub,Con.m] at l
    simp only [Con.sub,I]
    have s1 : Sub S (more κ.lv Γ) θ (ρ.ren (wk κ.lv)) (ρ2.ren (wk κ.lv)) := s.ren _ fun _ h => more_mem _ h
    have := C.w_le; simp only [Kind.w] at this
    exact .mono (.cConj (d:=d+C.m+23) (.mono (.iffRefl (d:=0)) (by omega)) (.cAll (d:=d+C.m+13) (.cImp (d:=d+C.m) (.mono (.iffRefl (d:=0)) (by omega))
      (ih (d:=d) _ _ _ (s1.lift _) (by omega) _ _)))) (by simp only [Con.m]; omega)

/-- One object: C[D] at ρ is C at an object for D. -/
theorem inst_iff (C : Con (a::G) κ) (D : Con G a) {g : Ctx} {Γ : Hyps g} (ρ : Env G g) (x : V g a.lv) (m : Rep a x (cls S D ρ) ∈ Γ)
    (l : 2*(C.inst D).m + 2*C.m + 200 ≤ M) (r : Args κ g) (z : VN g) :
    Prv M P (d+C.m) Γ ((I S (C.inst D) ρ r z).iffF (I S C (.cons x ρ) r z)) :=
  sub_iff C _ ρ (.cons x ρ) (fun κ X => by cases X with | z => exact .inr m | s X => exact .inl ⟨X,rfl,rfl⟩) l r z

/-- β: this is where comprehension is used. -/
theorem beta_iff (C : Con (a::G) b) (D : Con G a) {g : Ctx} {Γ : Hyps g} (ρ : Env G g)
    (l : 2*(C.inst D).m + 2*C.m + 2*D.m + 200 ≤ M) (r : Args b g) (z : VN g) :
    Prv M P (d+C.m+objc a+20) Γ ((I S (.app (.lam C) D) ρ r z).iffF (I S (C.inst D) ρ r z)) := by
  have w := D.w_le; have wp := a.w_pos; have la := slot_lv a
  rw [I_app]
  have e : (I S (C.inst D) ρ r z).up a.lv = I S (C.inst D) (ρ.ren (wk a.lv)) (r.ren (wk a.lv)) (.s z) := I_ren S _ _ _ _ _
  have s1 := sz_I S (C.inst D) (ρ.ren (wk a.lv)) (r.ren (wk a.lv)) (.s z)
  have s2 := sz_I S C (.cons .z (ρ.ren (wk a.lv))) (r.ren (wk a.lv)) (.s z)
  have s3 := sz_Rep (.z : V (a.lv::g) a.lv) (cls S D (ρ.ren (wk a.lv))) D.m (cls_Le S _ _)
  refine .mono (.iffI (d:=d+C.m+objc a+10) ?_ ?_) (by omega)
  · refine .mono (.exE (d:=d+C.m+9) (.head _) (.andE (d:=d+C.m+8) (.head _) ?_)) (by omega)
    rw [e]
    refine .have' (d:=d+C.m+7) _ ?_ (.mono (inst_iff (S:=S) (d:=d) C D (ρ.ren (wk a.lv)) .z (.head _) (by omega) (r.ren (wk a.lv)) (.s z)) (by omega))
      (.mono (.iff2 (d:=0) (.head _) (.hyp (.tail _ (.tail _ (.head _))))) (by omega))
    rw [sz_iff]; omega
  · have o := Prv.obj (M:=M) (P:=P) (d:=d) (Γ:=I S (C.inst D) ρ r z::Γ) a (cls S D ρ) (cls_Le S _ _) (by omega)
    rw [cls_at] at o
    refine .mono (.have' (d:=d+C.m+objc a+8) _ (by simp only [sz]; omega) (.mono o (by omega)) (.exE (d:=d+C.m+objc a+7) (.head _) ?_)) (by omega)
    refine .exHere (d:=d+C.m+objc a+6) (.andI (d:=d+C.m+objc a+5) (.hyp (.head _)) ?_)
    refine .have' (d:=d+C.m+objc a+4) _ ?_ (.mono (inst_iff (S:=S) (d:=d) C D (ρ.ren (wk a.lv)) .z (.head _) (by omega) (r.ren (wk a.lv)) (.s z)) (by omega))
      (.mono (.iff1 (d:=0) (.head _) (.hyp ?_)) (by omega))
    · rw [sz_iff]; omega
    · rw [← e]; exact .tail _ (.tail _ (more_mem _ (.tail _ (.head _))))
end FiniteTypes
