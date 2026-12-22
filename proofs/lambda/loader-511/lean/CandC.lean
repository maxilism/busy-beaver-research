-- maxilism | CC BY 4.0
import Cand

/-! Every constructor denotes a candidate when its variables do: `cand_con`.
    Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
variable {g h l : Ctx} {i j k : Lev} {M P d d' : Nat} {Γ Δ : Hyps g} {κ κ' a b : Kind} {G G' : List Kind}

/-- Membership of a number in a constructor of kind ∗. -/
abbrev In (C : Con G .st) (ρ : Env G g) (z : VN g) : Form g := I sys C ρ .nil z
theorem In_ren (C : Con G .st) (ρ : Env G g) (z : VN g) (σ : Ren g h) : (In C ρ z).ren σ = In C (ρ.ren σ) (σ z) := I_ren sys _ _ _ _ _
theorem In.mem {C : Con G .st} {ρ : Env G g} {z : VN g} (m : In C ρ z ∈ Γ) : In C (ρ.ren (wk k)) (.s z) ∈ more k Γ := by
  have t := more_mem k m; rwa [Form.up,In_ren] at t
theorem Ext.in {σ : Ren g h} {Θ : Hyps h} (e : Ext Γ σ Θ) {C : Con G .st} {ρ : Env G g} {z : VN g} (m : In C ρ z ∈ Γ) :
    In C (ρ.ren σ) (σ z) ∈ Θ := e.of m (In_ren _ _ _ _)
theorem arMem {f : Numeric g} (m : .ar f ∈ Γ) : .ar (fun v : VN (k::g) → Nat => f fun x => v (.s x)) ∈ more k Γ := more_mem k m
theorem sz_In (C : Con G .st) (ρ : Env G g) (z : VN g) : sz (In C ρ z) ≤ C.m := sz_I _ _ _ _ _
theorem sz_SN (z : VN g) : sz (SN z) = 4 := rfl

namespace Prv
variable {c : Form g}
/-- Names the bound given by SN. -/
theorem snE {z : VN g} (l : 4 ≤ M) (p : Prv M P d Γ (SN z))
    (q : Prv M P d (.ar (fun v => sys.len (v (.s z)) (v .z))::more n Γ) (c.up n)) : Prv M P (d+2) Γ c := by
  refine .have' (d:=d+1) (SN z) (by rw [sz_SN]; exact l) (.mono p (by omega)) (.exE (d:=d) (.head _) (q.thin ?_))
  intro b h
  rcases List.mem_cons.mp h with rfl|h
  · exact .head _
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact .tail _ (more_mem n (.tail _ hu))
theorem snI {z m : VN g} (u : ∀ v : VN g → Nat, (∀ a, Form.ar a ∈ Γ → a v) → sys.len (v z) (v m)) : Prv M P (d+1) Γ (SN z) :=
  .exI m (.arith u)
/-- Names a bound for a sum. -/
theorem numUp (m m' : VN g) (l : 4 ≤ P)
    (q : Prv M P d (.ar (fun v => v .z = up2 (v (.s m)) (v (.s m')))::more n Γ) (c.up n)) : Prv M P (d+1) Γ c :=
  .number (.exp (.more (.more (.more (.join (.var m) (.var m')))))) _ (by simp only [depth]; omega)
    (fun e => ⟨_,Nat.le_refl _,rfl⟩) q

/-! ### Rules for the two arrows and for the intersection -/
theorem fnI {q : Bool} {A B : Con G .st} {ρ : Env G g} {z : VN g} (p0 : Prv M P d Γ (SN z))
    (p : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (a w : VN h), Ext Γ σ Θ → In A (ρ.ren σ) a ∈ Θ →
      .ar (fun v => sys.act q (v (σ z)) (v a) (v w)) ∈ Θ → Prv M P d Θ (In B (ρ.ren σ) w)) :
    Prv M P (d+9) Γ (In (.fn q A B) ρ z) :=
  .andI (d:=d+8) (.mono p0 (by omega)) (.allI (.allI (.impI (.impI (p _ _ _ _ (Ext.id.more.more.tail.tail) (.tail _ (.head _)) (.head _))))))
theorem fnE {q : Bool} {A B : Con G .st} {ρ : Env G g} {z a w : VN g} (m : In (.fn q A B) ρ z ∈ Γ) (pa : Prv M P d Γ (In A ρ a))
    (h : Prv M P d Γ (.ar fun v => sys.act q (v z) (v a) (v w))) : Prv M P (d+8) Γ (In B ρ w) := by
  refine .andE (d:=d+7) m (.allCut (d:=d+5) (B:=.all n (.imp (In A (ρ.ren (wk n)) (.s a))
    (.imp (.ar fun v => sys.act q (v (.s z)) (v (.s a)) (v .z)) (In B (ρ.ren (wk n)) .z)))) (.tail _ (.head _)) a ?_
    (.allCut (d:=d+3) (B:=.imp (In A ρ a) (.imp (.ar fun v => sys.act q (v z) (v a) (v w)) (In B ρ w))) (.head _) w ?_
    (.impE (d:=d+1) (.head _) (.mono (pa.thin fun _ h => .tail _ (.tail _ (.tail _ (.tail _ h)))) (by omega)) (.mp (.head _) (h.thin fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))))
  · simp only [Form.all,Form.imp,Form.atV,Form.ren,I_ren,Env.ren_ren]; rfl
  · simp only [Form.imp,Form.atV,Form.ren,I_ren,Env.ren_ren]
    rw [show (ρ.ren fun v => plug w (wk n v)) = ρ from Env.ren_id ρ]; rfl
theorem fnSN {q : Bool} {A B : Con G .st} {ρ : Env G g} {z : VN g} (m : In (.fn q A B) ρ z ∈ Γ) : Prv M P (d+1) Γ (SN z) := .andL m
theorem allI' {C : Con (κ::G) .st} {ρ : Env G g} {z : VN g} (p0 : Prv M P d Γ (SN z))
    (p : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (X : V h κ.lv), Ext Γ σ Θ → Cand sys κ X ∈ Θ → Prv M P d Θ (In C (.cons X (ρ.ren σ)) (σ z))) :
    Prv M P (d+5) Γ (In (.all κ C) ρ z) :=
  .andI (d:=d+4) (.mono p0 (by omega)) (.allI (.impI (p _ _ _ Ext.id.more.tail (.head _))))
theorem allE' {C : Con (κ::G) .st} {ρ : Env G g} {z : VN g} (m : In (.all κ C) ρ z ∈ Γ) {X : V g κ.lv} (p : Prv M P d Γ (Cand sys κ X)) :
    Prv M P (d+4) Γ (In C (.cons X ρ) z) := by
  refine .andE (d:=d+3) m (.allCut (d:=d+1) (B:=.imp (Cand sys κ X) (In C (.cons X ρ) z)) (.tail _ (.head _)) X ?_
    (.mp (.head _) (p.thin fun _ h => .tail _ (.tail _ (.tail _ h)))))
  simp only [Form.imp,Form.atV,Form.ren,I_ren,Cand_ren,Env.ren,Env.ren_ren]
  rw [show (ρ.ren fun v => plug X (wk κ.lv v)) = ρ from Env.ren_id ρ]; rfl
theorem allSN {C : Con (κ::G) .st} {ρ : Env G g} {z : VN g} (m : In (.all κ C) ρ z ∈ Γ) : Prv M P (d+1) Γ (SN z) := .andL m

/-! ### Candidates -/
theorem clsAt {C : Con G .st} {ρ : Env G g} (m : CC (cls sys C ρ) ∈ Γ) {σ : Ren g h} {Θ : Hyps h} (e : Ext Γ σ Θ) : CC (cls sys C (ρ.ren σ)) ∈ Θ :=
  e.of m (by rw [CC_ren,cls_at])
theorem i1 {C : Con G .st} {ρ : Env G g} (m : CC (cls sys C ρ) ∈ Γ) {z : VN g} (p : Prv M P d Γ (In C ρ z)) : Prv M P (d+5) Γ (SN z) :=
  .c1 m (by rw [cls_id]; exact p)
theorem i2 {C : Con G .st} {ρ : Env G g} (m : CC (cls sys C ρ) ∈ Γ) {z k : VN g} (p : Prv M P d Γ (.ar fun v => sys.nt (v z) (v k))) :
    Prv M P (d+10) Γ (In C ρ z) := by have t := c2 m p; rwa [cls_id] at t
theorem i3 {C : Con G .st} {ρ : Env G g} (m : CC (cls sys C ρ) ∈ Γ) {z z' k : VN g} (p : Prv M P d Γ (.ar fun v => sys.hd (v z) (v z') (v k)))
    (q : Prv M P d Γ (In C ρ z')) : Prv M P (d+15) Γ (In C ρ z) := by
  have t := c3 (C:=cls sys C ρ) m p (by rw [cls_id]; exact q); rwa [cls_id] at t
theorem hdSN {z z' k : VN g} (l : 4 ≤ M) (l' : 4 ≤ P) (m : .ar (fun v => sys.hd (v z) (v z') (v k)) ∈ Γ) (p : Prv M P d Γ (SN z')) :
    Prv M P (d+5) Γ (SN z) := by
  refine .snE (d:=d+3) l (.mono p (by omega)) (.mono (.numUp (d:=1) (.s k) .z l' (.snI (m:=.z) ?_)) (by omega))
  intro v h
  have a := h _ (.tail _ (arMem (.tail _ (arMem m))))
  have b := h _ (.tail _ (arMem (.head _)))
  have c := h _ (.head _)
  exact (show v .z = _ from c) ▸ hd_len a b
theorem fnCC {q : Bool} {A B : Con G .st} {ρ : Env G g} (l : 4 ≤ M) (l' : 5 ≤ P) (hA : CC (cls sys A ρ) ∈ Γ) (hB : CC (cls sys B ρ) ∈ Γ) :
    Prv M P (d+100) Γ (CC (cls sys (.fn q A B) ρ)) := by
  refine .mono (.mkCC (d:=d+80) ?_ ?_ ?_) (by omega)
  · intro h σ Θ z e m
    exact .mono (.fnSN (d:=0) (A:=A) (B:=B) (q:=q) (ρ:=ρ.ren σ) m) (by omega)
  · intro h σ Θ z k e m
    refine .mono (.fnI (d:=d+60) (.mono (.snI (d:=0) (m:=k) fun v h => nt_len (h _ m)) (by omega)) ?_) (by omega)
    intro h2 τ Ξ a w e2 ha hw
    have hA2 := clsAt (clsAt hA e) e2; have hB2 := clsAt (clsAt hB e) e2
    refine .mono (.snE (d:=d+30) l (.mono (.i1 (d:=0) hA2 (.hyp ha)) (by omega)) (.numUp (d:=d+29) (.s (τ k)) .z (by omega) ?_)) (by omega)
    have e3 : Ext Ξ (fun v => .s (.s v)) (.ar (fun v => v .z = up2 (v (.s (.s (τ k)))) (v (.s .z)))::more n (.ar (fun v => sys.len (v (.s a)) (v .z))::more n Ξ)) :=
      Ext.comp Ext.id.more.tail Ext.id.more.tail
    have r := Prv.i2 (M:=M) (P:=P) (d:=0) (clsAt hB2 e3) (z:=.s (.s w)) (k:=.z) (.arith fun v h => by
      have a1 := h _ (e3 _ (e2 _ m)); have a2 := h _ (e3 _ hw)
      have a3 := h _ (.tail _ (arMem (.head _))); have a4 := h _ (.head _)
      exact (show v .z = _ from a4) ▸ nt_act a1 a3 a2)
    refine .mono ?_ (by omega : 0+10 ≤ d+29)
    rw [show (Form.up n (Form.up n (In B ((ρ.ren σ).ren τ) w))) = _ from by rw [Form.up,Form.up,In_ren,In_ren,Env.ren_ren]]
    exact r
  · intro h σ Θ z z' k e m mz
    have mz' : In (.fn q A B) (ρ.ren σ) z' ∈ Θ := mz
    refine .mono (.fnI (d:=d+60) (.mono (.hdSN (d:=1) l (by omega) m (.fnSN mz')) (by omega)) ?_) (by omega)
    intro h2 τ Ξ a w e2 ha hw
    have hB2 := clsAt (clsAt hB e) e2
    refine .mono (.number (d:=d+50) (.exp (.exp (.more (.more (.more (.join (.var (τ z')) (.var a)))))))
      (fun v => sys.hd (v (.s (τ z))) (v (.s (τ z'))) (v (.s (τ k))) → sys.act q (v (.s (τ z))) (v (.s a)) (v (.s w)) →
        sys.act q (v (.s (τ z'))) (v (.s a)) (v .z) ∧ sys.hd (v (.s w)) (v .z) (v (.s (τ k)))) (by simp only [depth]; omega) ?_ ?_) (by omega)
    · intro v
      by_cases c1 : sys.hd (v (τ z)) (v (τ z')) (v (τ k))
      · by_cases c2 : sys.act q (v (τ z)) (v a) (v w)
        · obtain ⟨x,l,r1,r2⟩ := hd_act c1 c2; exact ⟨x,l,fun _ _ => ⟨r1,r2⟩⟩
        · exact ⟨0,Nat.zero_le _,fun _ h => absurd h c2⟩
      · exact ⟨0,Nat.zero_le _,fun h _ => absurd h c1⟩
    · refine .mono ?_ (by omega : 0+8+15 ≤ d+50)
      rw [show (Form.up n (In B ((ρ.ren σ).ren τ) w)) = _ from In_ren _ _ _ _]
      refine .i3 (z':=.z) (k:=.s (τ k)) (.tail _ (by have t := more_mem n hB2; rwa [Form.up,CC_ren,cls_at] at t)) (.arith fun v h => ?_)
        (.fnE (d:=0) (q:=q) (A:=A) (a:=.s a) (z:=.s (τ z')) (.tail _ ?_) (.hyp (.tail _ (In.mem ha))) (.arith fun v h => ?_))
      · exact (h _ (.head _) (h _ (.tail _ (arMem (e2 _ m)))) (h _ (.tail _ (arMem hw)))).2
      · exact In.mem (e2.in mz')
      · exact (h _ (.head _) (h _ (.tail _ (arMem (e2 _ m)))) (h _ (.tail _ (arMem hw)))).1
/-- The intersection over all candidates X, from the family λX. C. -/
theorem capCC {C : Con (κ::G) .st} {ρ : Env G g} (l : C.m + 100*κ.w + 100 ≤ M) (l' : 5 ≤ P) (hC : CC (cls sys (.lam C) ρ) ∈ Γ) :
    Prv M P (d+100) Γ (CC (cls sys (.all κ C) ρ)) := by
  have cc : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (X : V h κ.lv) (d : Nat) (c : Form h), Ext Γ σ Θ → Cand sys κ X ∈ Θ →
      Prv M P (d+3) (CC (cls sys C (.cons X (ρ.ren σ)))::Θ) c → Prv M P (d+4) Θ c := by
    intro h σ Θ X d c e m q
    have z1 := sz_CC (cls sys C (.cons X (ρ.ren σ))) (s:=C.m) (cls_Le sys _ _)
    refine .have' _ (by simp only [Kind.w] at z1; omega) (.mono ?_ (by omega : 0+3 ≤ d+3)) q
    have t := ccAr (M:=M) (P:=P) (d:=0) (e.of hC (CC_ren _ σ)) (.hyp m)
    rw [cls_at] at t
    exact t
  refine .mono (.mkCC (d:=d+80) ?_ ?_ ?_) (by omega)
  · intro h σ Θ z e m
    exact .mono (.allSN (d:=0) (C:=C) (ρ:=ρ.ren σ) m) (by omega)
  · intro h σ Θ z k e m
    refine .mono (.allI' (d:=d+60) (.mono (.snI (d:=0) (m:=k) fun v h => nt_len (h _ m)) (by omega)) ?_) (by omega)
    intro h2 τ Ξ X e2 mX
    have t := cc (fun v => τ (σ v)) Ξ X (d+50) (In C (.cons X ((ρ.ren σ).ren τ)) (τ z)) (e.comp e2) mX (by
      rw [Env.ren_ren]
      exact .mono (.i2 (d:=0) (k:=τ k) (.head _) (.hyp (.tail _ (e2 _ m)))) (by omega))
    exact .mono t (by omega)
  · intro h σ Θ z z' k e m mz
    have mz' : In (.all κ C) (ρ.ren σ) z' ∈ Θ := mz
    refine .mono (.allI' (d:=d+60) (.mono (.hdSN (d:=1) (by omega) (by omega) m (.allSN mz')) (by omega)) ?_) (by omega)
    intro h2 τ Ξ X e2 mX
    have t := cc (fun v => τ (σ v)) Ξ X (d+50) (In C (.cons X ((ρ.ren σ).ren τ)) (τ z)) (e.comp e2) mX (by
      rw [Env.ren_ren]
      refine .mono (.i3 (d:=4) (z':=τ z') (k:=τ k) (.head _) (.mono (.hyp (.tail _ (e2 _ m))) (Nat.zero_le _)) ?_) (by omega)
      rw [← Env.ren_ren]
      exact .allE' (d:=0) (.tail _ (e2.in mz')) (.hyp (.tail _ mX)))
    exact .mono t (by omega)
end Prv

/-- Height of the proof that C denotes a candidate. -/
def Con.q : {G : List Kind} → {κ : Kind} → Con G κ → Nat
  | _, _, .var _ => 0
  | _, _, .lam C => C.q + 10
  | _, _, .app (a:=a) (b:=b) C D => C.q + D.q + objc a + 50*(a.w+b.w) + 200
  | _, _, .fn _ A B => A.q + B.q + 200
  | _, _, .all _ C => C.q + 200
/-- All type variables name candidates. -/
def Cands (Γ : Hyps g) (ρ : Env G g) : Prop := ∀ κ (X : CV G κ), Cand sys κ (ρ.get X) ∈ Γ
theorem Cands.ext {ρ : Env G g} (c : Cands Γ ρ) {σ : Ren g h} {Θ : Hyps h} (e : Ext Γ σ Θ) : Cands Θ (ρ.ren σ) := fun κ X =>
  e.of (c κ X) (by rw [Cand_ren,Env.get_ren])
theorem Cands.cons {ρ : Env G g} (c : Cands Γ ρ) {X : V g κ.lv} (m : Cand sys κ X ∈ Γ) : Cands Γ (.cons X ρ) := fun _ Y => by
  cases Y with | z => exact m | s Y => exact c _ Y
theorem Cands.sub {ρ : Env G g} (c : Cands Γ ρ) (i : ∀ b, b ∈ Γ → b ∈ Δ) : Cands Δ ρ := fun κ X => i _ (c κ X)

theorem cand_con (C : Con G κ) {g : Ctx} {Γ : Hyps g} (ρ : Env G g) (c : Cands Γ ρ) (l : 3*C.m + 200 ≤ M) (l' : 5 ≤ P) :
    Prv M P (d+C.q) Γ (CC (cls sys C ρ)) := by
  induction C generalizing g d with
  | @var G κ X =>
    have e : cls sys (.var X) ρ = obc (ρ.get X) := Cls.ext fun σ r z => by
      show Mem κ ((ρ.ren σ).get X) r z = Mem κ (σ (ρ.get X)) r z
      rw [Env.get_ren]
    rw [e]; exact .hyp (c _ X)
  | @lam G a b C ih =>
    simp only [Con.m] at l
    refine .mono (.allI (d:=d+C.q+2) (.impI (d:=d+C.q) ?_)) (by simp only [Con.q]; omega)
    have e : ((cls sys (.lam C) ρ).at (wk a.lv)).app .z = cls sys C (.cons .z (ρ.ren (wk a.lv))) := Cls.ext fun σ r z => by
      show I sys C (.cons (σ .z) (ρ.ren fun v => σ (wk a.lv v))) r z = I sys C (.cons (σ .z) ((ρ.ren (wk a.lv)).ren σ)) r z
      rw [Env.ren_ren]
    have t := ih (d:=d) (Γ:=Cand sys a .z::more a.lv Γ) (.cons .z (ρ.ren (wk a.lv))) ((c.ext Ext.id.more.tail).cons (.head _)) (by omega)
    rw [← e] at t; exact t
  | @app G a b C D p q =>
    simp only [Con.m] at l
    have w1 := C.w_le; have w2 := D.w_le; have wa := a.w_pos; have wb := b.w_pos; simp only [Kind.w] at w1
    have e : cls sys (.app C D) ρ = exC (cls sys D ρ) (cls sys C ρ) := Cls.ext fun σ r z => by
      show I sys (.app C D) (ρ.ren σ) r z = .ex a.lv (.conj (Rep a .z (((cls sys D ρ).at σ).at (wk a.lv))) (I sys C (ρ.ren fun v => .s (σ v)) (.cons .z (r.ren (wk a.lv))) (.s z)))
      rw [I_app,cls_at,cls_at,Env.ren_ren]; rfl
    rw [e]
    have s1 := sz_CC (cls sys C ρ) (cls_Le sys _ _); have s2 := sz_CC (cls sys D ρ) (cls_Le sys _ _)
    have s3 := sz_allCC (cls sys D ρ) (cls sys C ρ) (max C.m D.m) (fun _ _ _ => Nat.le_trans (cls_Le sys _ _ _ _ _) (Nat.le_max_right _ _)) (fun _ _ _ => Nat.le_trans (cls_Le sys _ _ _ _ _) (Nat.le_max_left _ _))
    have s4 := sz_hasOb (cls sys D ρ) D.m (cls_Le sys _ _)
    simp only [Kind.w] at s1
    refine .mono (.have' (d:=d+C.q+D.q+objc a+50*(a.w+b.w)+190) _ (by omega) (.mono (p (d:=d) ρ c (by omega)) (by omega)) ?_) (by simp only [Con.q]; omega)
    refine .mono (.have' (d:=d+D.q+objc a+50*(a.w+b.w)+180) _ (by omega) (.mono (q (d:=d) ρ (c.sub fun _ h => .tail _ h) (by omega)) (by omega)) ?_) (by omega)
    refine .mono (.have' (d:=d+objc a+50*(a.w+b.w)+170) _ (by omega) (.mono (.obj (d:=d) a (cls sys D ρ) (cls_Le sys _ _) (by omega)) (by omega) : Prv M P _ _ (hasOb (cls sys D ρ))) ?_) (by omega)
    refine .mono (.have' (d:=d+50*(a.w+b.w)+160) (allCC (cls sys D ρ) (cls sys C ρ)) (by omega) ?_ ?_) (by omega)
    · refine .mono (.allI (d:=d+50*(a.w+b.w)+150) (.impI (d:=d+50*(a.w+b.w)+148) ?_)) (by omega)
      let Θ : Hyps (a.lv::g) := Rep a .z ((cls sys D ρ).at (wk a.lv))::more a.lv (hasOb (cls sys D ρ)::CC (cls sys D ρ)::CC (cls sys C ρ)::Γ)
      have x : Ext (hasOb (cls sys D ρ)::CC (cls sys D ρ)::CC (cls sys C ρ)::Γ) (wk a.lv) Θ := Ext.id.more.tail
      have hD := x.of (.tail _ (.head _)) (CC_ren (cls sys D ρ) _)
      have hC := x.of (.tail _ (.tail _ (.head _))) (CC_ren (cls sys C ρ) _)
      refine .mono (.ccAr (d:=d+25*a.w+90) hC ?_) (by omega)
      have s5 := sz_CC ((cls sys D ρ).at (wk a.lv)) (Cls.Le.at (cls_Le sys _ _) _)
      have s6 := sz_Cand sys (.z : V (a.lv::g) a.lv)
      refine .mono (.have' (d:=d+25*a.w+88) ((CC (obc (.z : V (a.lv::g) a.lv))).iffF (CC ((cls sys D ρ).at (wk a.lv)))) (by rw [sz_iff,CC_obc]; omega)
        (.mono (.cCC (d:=d+2*a.w+3) a ?_) (by omega)) (.mono (.iff2 (d:=0) (.head _) (.hyp (.tail _ hD))) (by omega))) (by omega)
      intro h σ Ξ r z e
      have m := e.of (.head _) (Rep_ren _ _ _)
      have t := Prv.repE (M:=M) (P:=P) (d:=d) m (Cls.Le.at (Cls.Le.at (cls_Le sys _ _) _) _) (by omega) r z
      exact t
    · exact .mono (.exCC (d:=d) b (s:=max C.m D.m) (fun _ _ _ => Nat.le_trans (cls_Le sys _ _ _ _ _) (Nat.le_max_right _ _))
        (fun _ _ _ => Nat.le_trans (cls_Le sys _ _ _ _ _) (Nat.le_max_left _ _)) (by omega) (.head _) (.tail _ (.head _))) (by omega)
  | fn q A B p t =>
    simp only [Con.m] at l
    have w1 := A.w_le; have w2 := B.w_le; simp only [Kind.w] at w1 w2
    have s1 := sz_CC (cls sys A ρ) (cls_Le sys _ _); have s2 := sz_CC (cls sys B ρ) (cls_Le sys _ _)
    simp only [Kind.w] at s1 s2
    refine .mono (.have' (d:=d+A.q+B.q+190) _ (by omega) (.mono (p (d:=d) ρ c (by omega)) (by omega)) ?_) (by simp only [Con.q]; omega)
    refine .mono (.have' (d:=d+B.q+180) _ (by omega) (.mono (t (d:=d) ρ (c.sub fun _ h => .tail _ h) (by omega)) (by omega)) ?_) (by omega)
    exact .mono (.fnCC (d:=d) (by omega) l' (.tail _ (.head _)) (.head _)) (by omega)
  | @all G κ C ih =>
    simp only [Con.m] at l
    have w1 := C.w_le; have wk := κ.w_pos
    have s1 := sz_CC (cls sys (.lam C) ρ) (cls_Le sys _ _)
    simp only [Kind.w,Con.m] at s1 w1
    have e : ((cls sys (.lam C) ρ).at (FiniteTypes.wk κ.lv)).app .z = cls sys C (.cons .z (ρ.ren (FiniteTypes.wk κ.lv))) := Cls.ext fun σ r z => by
      show I sys C (.cons (σ .z) (ρ.ren fun v => σ (FiniteTypes.wk κ.lv v))) r z = I sys C (.cons (σ .z) ((ρ.ren (FiniteTypes.wk κ.lv)).ren σ)) r z
      rw [Env.ren_ren]
    refine .mono (.have' (d:=d+C.q+190) (CC (cls sys (.lam C) ρ)) (by omega) (.mono (.allI (d:=d+C.q+2) (.impI (d:=d+C.q) ?_)) (by omega))
      (.mono (.capCC (d:=d) (by omega) l' (.head _)) (by omega))) (by simp only [Con.q]; omega)
    have t := ih (d:=d) (Γ:=Cand sys κ .z::more κ.lv Γ) (.cons .z (ρ.ren (FiniteTypes.wk κ.lv))) ((c.ext Ext.id.more.tail).cons (.head _)) (by omega)
    rw [← e] at t; exact t
end FiniteTypes
