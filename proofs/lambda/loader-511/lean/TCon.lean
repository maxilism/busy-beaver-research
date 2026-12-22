-- maxilism | CC BY 4.0
import Compr

/-! Type constructors and their interpretation as formulas. Calculus and proof method: hzyhhzy (Free Return).

    Constructors are intrinsically kinded, with de Bruijn variables. `I S C ρ r z` says that the element
    z belongs to the constructor C, applied to the argument objects r, when its variables name the
    objects ρ. Elements are numbers; what they code enters only through the relations of a `Sys`. -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
variable {g h l : Ctx} {i j k : Lev} {M P d d' : Nat} {Γ Δ : Hyps g} {κ κ' a b : Kind}

/-! ### Syntax -/
inductive CV : List Kind → Kind → Type where
  | z {G : List Kind} {κ : Kind} : CV (κ::G) κ
  | s {G : List Kind} {κ κ' : Kind} : CV G κ → CV (κ'::G) κ
/-- `fn false A B`: the elements that map A into B. `fn true A B`: the elements that are, as type
    codes, in B. `all κ C`: the intersection over all candidates X of kind κ. -/
inductive Con : List Kind → Kind → Type where
  | var {G : List Kind} {κ : Kind} : CV G κ → Con G κ
  | lam {G : List Kind} {a b : Kind} : Con (a::G) b → Con G (.ar a b)
  | app {G : List Kind} {a b : Kind} : Con G (.ar a b) → Con G a → Con G b
  | fn {G : List Kind} : Bool → Con G .st → Con G .st → Con G .st
  | all {G : List Kind} (κ : Kind) : Con (κ::G) .st → Con G .st
/-- The terms whose type code is in C. -/
abbrev Con.el {G : List Kind} (C : Con G .st) : Con G .st := .fn true C C

variable {G G' G'' : List Kind}
abbrev CRen (G G' : List Kind) := ∀ κ, CV G κ → CV G' κ
def CRen.lift (a : Kind) (θ : CRen G G') : CRen (a::G) (a::G')
  | _, .z => .z
  | _, .s X => .s (θ _ X)
def Con.ren : {G G' : List Kind} → {κ : Kind} → CRen G G' → Con G κ → Con G' κ
  | _, _, _, θ, .var X => .var (θ _ X)
  | _, _, _, θ, .lam C => .lam (C.ren (θ.lift _))
  | _, _, _, θ, .app C D => .app (C.ren θ) (D.ren θ)
  | _, _, _, θ, .fn q A B => .fn q (A.ren θ) (B.ren θ)
  | _, _, _, θ, .all κ C => .all κ (C.ren (θ.lift _))
abbrev Con.wk (a : Kind) (C : Con G κ) : Con (a::G) κ := C.ren fun _ X => .s X
abbrev CSub (G G' : List Kind) := ∀ κ, CV G κ → Con G' κ
def CSub.lift (a : Kind) (θ : CSub G G') : CSub (a::G) (a::G')
  | _, .z => .var .z
  | _, .s X => (θ _ X).wk a
def Con.sub : {G G' : List Kind} → {κ : Kind} → CSub G G' → Con G κ → Con G' κ
  | _, _, _, θ, .var X => θ _ X
  | _, _, _, θ, .lam C => .lam (C.sub (θ.lift _))
  | _, _, _, θ, .app C D => .app (C.sub θ) (D.sub θ)
  | _, _, _, θ, .fn q A B => .fn q (A.sub θ) (B.sub θ)
  | _, _, _, θ, .all κ C => .all κ (C.sub (θ.lift _))
def CSub.one (D : Con G a) : CSub (a::G) G
  | _, .z => D
  | _, .s X => .var X
abbrev Con.inst (C : Con (a::G) κ) (D : Con G a) : Con G κ := C.sub (CSub.one D)

/-- One measure for the size of the interpretation and the height of all proofs by recursion on C. -/
def Con.m : {G : List Kind} → {κ : Kind} → Con G κ → Nat
  | _, κ, .var _ => 100*κ.w
  | _, _, .lam (a:=a) C => C.m + 100*a.w
  | _, _, .app C D => C.m + D.m + 100
  | _, _, .fn _ A B => A.m + B.m + 100
  | _, _, .all κ C => C.m + 100*κ.w + 100
theorem Con.w_le (C : Con G κ) : 100*κ.w ≤ C.m := by
  induction C with
  | var => exact Nat.le_refl _
  | lam C ih => simp only [Con.m,Kind.w]; omega
  | app C D p q => simp only [Con.m,Kind.w] at *; omega
  | fn q A B p q => simp only [Con.m,Kind.w]; omega
  | all κ C ih => simp only [Con.m,Kind.w]; omega
theorem Con.m_ren (C : Con G κ) (θ : CRen G G') : (C.ren θ).m = C.m := by
  induction C generalizing G' with
  | var => rfl
  | lam C ih => simp only [Con.ren,Con.m,ih]
  | app C D p q => simp only [Con.ren,Con.m,p,q]
  | fn q A B p q => simp only [Con.ren,Con.m,p,q]
  | all κ C ih => simp only [Con.ren,Con.m,ih]

/-! ### Environments -/
inductive Env : List Kind → Ctx → Type where
  | nil {g : Ctx} : Env [] g
  | cons {g : Ctx} {κ : Kind} {G : List Kind} (x : V g κ.lv) (ρ : Env G g) : Env (κ::G) g
def Env.ren : {G : List Kind} → {g h : Ctx} → Ren g h → Env G g → Env G h
  | _, _, _, _, .nil => .nil
  | _, _, _, σ, .cons x ρ => .cons (σ x) (ρ.ren σ)
theorem Env.ren_ren (ρ : Env G g) (σ : Ren g h) (τ : Ren h l) : (ρ.ren σ).ren τ = ρ.ren fun v => τ (σ v) := by
  induction ρ generalizing h l with
  | nil => rfl
  | cons x ρ ih => simp only [Env.ren,ih]
theorem Env.ren_id (ρ : Env G g) : ρ.ren (fun v => v) = ρ := by
  induction ρ with
  | nil => rfl
  | cons x ρ ih => simp only [Env.ren,ih]
def Env.get : {G : List Kind} → {κ : Kind} → {g : Ctx} → Env G g → CV G κ → V g κ.lv
  | _, _, _, .cons x _, .z => x
  | _, _, _, .cons _ ρ, .s X => ρ.get X
theorem Env.get_ren (ρ : Env G g) (σ : Ren g h) (X : CV G κ) : (ρ.ren σ).get X = σ (ρ.get X) := by
  induction X generalizing g h with
  | z => cases ρ; rfl
  | s X ih => cases ρ with | cons x ρ => exact ih ρ σ

/-! ### Elements, candidates, interpretation -/
/-- What the interpretation has to know about elements. `len z m`: every reduction from z has at most
    m steps. `act false z a w`: w is z applied to a. `act true z a w`: w is z seen as a type code.
    `nt z m`: z is neutral and len z m. `hd z z' m`: z reduces at its head to z', and what the step
    can discard has length at most m. -/
structure Sys where
  len : Nat → Nat → Prop
  act : Bool → Nat → Nat → Nat → Prop
  nt : Nat → Nat → Prop
  hd : Nat → Nat → Nat → Prop
variable (S : Sys)

def SNf (z : VN g) : Form g := .ex n (.ar fun v => S.len (v (.s z)) (v .z))
/-- Formulas for tuples, natural or not. -/
abbrev Fam (κ : Kind) (g : Ctx) := ∀ {h : Ctx}, Ren g h → Args κ h → VN h → Form h
/-- A candidate of kind ∗: all members terminate; neutral elements are members; members are
    closed under head expansion. -/
def Cand0 (φ : Fam .st g) : Form g :=
  .conj (.all n (.imp (φ (wk n) .nil .z) (SNf S .z)))
    (.conj (.all n (.all n (.imp (.ar fun v => S.nt (v (.s .z)) (v .z)) (φ (fun v => .s (.s v)) .nil (.s .z)))))
      (.all n (.all n (.all n (.imp (.ar fun v => S.hd (v (.s (.s .z))) (v (.s .z)) (v .z))
        (.imp (φ (fun v => .s (.s (.s v))) .nil (.s .z)) (φ (fun v => .s (.s (.s v))) .nil (.s (.s .z)))))))))
def Cnd : (κ : Kind) → {g : Ctx} → Fam κ g → Form g
  | .st, _, φ => Cand0 S φ
  | .ar a b, _, φ => .all a.lv (.imp (Cnd a fun σ r z => Mem a (σ .z) r z)
      (Cnd b fun σ r z => φ (fun v => σ (.s v)) (.cons (σ .z) r) z))
/-- The object X is a candidate. -/
abbrev Cand (κ : Kind) (X : V g κ.lv) : Form g := Cnd S κ fun σ r z => Mem κ (σ X) r z

def RepF (κ : Kind) {g : Ctx} (X : V g κ.lv) (φ : Fam κ g) : Form g :=
  AllA κ fun σ r => .all n (.iffF (Mem κ (.s (σ X)) (r.ren (wk n)) .z) (φ (fun v => .s (σ v)) (r.ren (wk n)) .z))
theorem RepF_eq (X : V g κ.lv) (C : Cls κ g) : RepF κ X C.fn = Rep κ X C := rfl

def I : {G : List Kind} → {κ : Kind} → Con G κ → {g : Ctx} → Env G g → Args κ g → VN g → Form g
  | _, κ, .var X, _, ρ, r, z => Mem κ (ρ.get X) r z
  | _, _, .lam C, _, ρ, .cons x r, z => I C (.cons x ρ) r z
  | _, _, .app (a:=a) C D, _, ρ, r, z =>
    .ex a.lv (.conj (RepF a .z fun σ r z => I D (ρ.ren fun v => σ (.s v)) r z)
      (I C (ρ.ren (wk a.lv)) (.cons .z (r.ren (wk a.lv))) (.s z)))
  | _, _, .fn q A B, _, ρ, _, z =>
    .conj (SNf S z) (.all n (.all n (.imp (I A (ρ.ren fun v => .s (.s v)) .nil (.s .z))
      (.imp (.ar fun v => S.act q (v (.s (.s z))) (v (.s .z)) (v .z)) (I B (ρ.ren fun v => .s (.s v)) .nil .z)))))
  | _, _, .all κ C, _, ρ, _, z =>
    .conj (SNf S z) (.all κ.lv (.imp (Cand S κ .z) (I C (.cons .z (ρ.ren (wk κ.lv))) .nil (.s z))))

/-! ### Naturality -/
theorem Cls.ext {C D : Cls κ g} (e : ∀ {h : Ctx} (σ : Ren g h) (r : Args κ h) (z : VN h), C.fn σ r z = D.fn σ r z) : C = D := by
  obtain ⟨f,p⟩ := C; obtain ⟨f',p'⟩ := D
  have : @f = @f' := by funext h σ r z; exact e σ r z
  subst this; rfl
theorem Cnd_ren : (κ : Kind) → {g l : Ctx} → (φ : Fam κ g) → (ψ : Fam κ l) → (ρ : Ren g l) →
    (∀ {h h' : Ctx} (σ : Ren g h) (τ : Ren h h') (σ' : Ren l h') (r : Args κ h) (z : VN h),
      (∀ {i} (v : V g i), σ' (ρ v) = τ (σ v)) → (φ σ r z).ren τ = ψ σ' (r.ren τ) (τ z)) →
    (Cnd S κ φ).ren ρ = Cnd S κ ψ
  | .st, _, _, φ, ψ, ρ, e => by
    have e1 := e (wk n) (lift n ρ) (wk n) .nil .z (fun _ => rfl)
    have e2 := e (fun v => .s (.s v)) (lift n (lift n ρ)) (fun v => .s (.s v)) .nil (.s .z) (fun _ => rfl)
    have e3 := e (fun v => .s (.s (.s v))) (lift n (lift n (lift n ρ))) (fun v => .s (.s (.s v))) .nil (.s .z) (fun _ => rfl)
    have e4 := e (fun v => .s (.s (.s v))) (lift n (lift n (lift n ρ))) (fun v => .s (.s (.s v))) .nil (.s (.s .z)) (fun _ => rfl)
    simp only [Cnd,Cand0,Form.ren,Form.all,Form.imp,e1,e2,e3,e4]; rfl
  | .ar a b, _, _, φ, ψ, ρ, e => by
    simp only [Cnd,Form.all,Form.imp,Form.ren]
    have q1 := Cnd_ren a (fun σ r z => Mem a (σ (V.z (g:=_) (k:=a.lv))) r z) (fun σ r z => Mem a (σ .z) r z) (lift a.lv ρ)
      (fun σ τ σ' r z c => by rw [Mem_ren]; exact congrArg (fun x => Mem a x (r.ren τ) (τ z)) (c .z).symm)
    have q2 := Cnd_ren b (fun σ r z => φ (fun v => σ (.s v)) (.cons (σ .z) r) z) (fun σ r z => ψ (fun v => σ (.s v)) (.cons (σ .z) r) z) (lift a.lv ρ)
      (fun σ τ σ' r z c => by
        rw [e (fun v => σ (.s v)) τ (fun v => σ' (.s v)) (.cons (σ .z) r) z (fun v => c (.s v))]
        simp only [Args.ren]; rw [← c .z]; rfl)
    rw [q1,q2]
theorem Cand_ren (X : V g κ.lv) (ρ : Ren g h) : (Cand S κ X).ren ρ = Cand S κ (ρ X) :=
  Cnd_ren S κ _ _ ρ fun σ τ σ' r z c => by
    rw [Mem_ren]; exact congrArg (fun x => Mem κ x (r.ren τ) (τ z)) (c X).symm
theorem I_ren (C : Con G κ) {g h : Ctx} (ρ : Env G g) (r : Args κ g) (z : VN g) (σ : Ren g h) :
    (I S C ρ r z).ren σ = I S C (ρ.ren σ) (r.ren σ) (σ z) := by
  induction C generalizing g h with
  | var X => simp only [I,Mem_ren,Env.get_ren]
  | lam C ih => cases r with | cons x r => exact ih (.cons x ρ) r z σ
  | @app G a b C D p q =>
    let K : Cls a g := ⟨fun σ r z => I S D (ρ.ren σ) r z,fun σ τ r z => by rw [q,Env.ren_ren]⟩
    let K' : Cls a h := ⟨fun τ r z => I S D ((ρ.ren σ).ren τ) r z,fun σ τ r z => by rw [q,Env.ren_ren]⟩
    have e : (K.at (wk a.lv)).at (lift a.lv σ) = K'.at (wk a.lv) := Cls.ext fun τ r z => by
      show I S D (ρ.ren _) r z = I S D ((ρ.ren σ).ren _) r z
      rw [Env.ren_ren]; rfl
    have t := Rep_ren (.z : V (a.lv::g) a.lv) (K.at (wk a.lv)) (lift a.lv σ)
    rw [e] at t
    have u := p (ρ.ren (wk a.lv)) (.cons .z (r.ren (wk a.lv))) (.s z) (lift a.lv σ)
    simp only [Args.ren,Env.ren_ren,Args.ren_ren] at u
    show Form.ex a.lv (.conj ((Rep a .z (K.at (wk a.lv))).ren _) ((I S C _ _ _).ren _)) =
      .ex a.lv (.conj (Rep a .z (K'.at (wk a.lv))) (I S C ((ρ.ren σ).ren (wk a.lv)) (.cons .z ((r.ren σ).ren (wk a.lv))) (.s (σ z))))
    rw [t,u]; simp only [Env.ren_ren,Args.ren_ren]; rfl
  | fn q A B p s =>
    simp only [I,Form.all,Form.imp,Form.ren,p,s,Env.ren_ren]; rfl
  | all κ C ih =>
    simp only [I,Form.all,Form.imp,Form.ren,Cand_ren,ih,Env.ren,Env.ren_ren]; rfl
/-- The class of a constructor in an environment. -/
def cls (C : Con G κ) (ρ : Env G g) : Cls κ g :=
  ⟨fun σ r z => I S C (ρ.ren σ) r z,fun σ τ r z => by rw [I_ren,Env.ren_ren]⟩
theorem cls_at (C : Con G κ) (ρ : Env G g) (σ : Ren g h) : (cls S C ρ).at σ = cls S C (ρ.ren σ) := Cls.ext fun τ r z => by
  show I S C (ρ.ren _) r z = I S C ((ρ.ren σ).ren τ) r z
  rw [Env.ren_ren]
theorem I_app (C : Con G (.ar a b)) (D : Con G a) (ρ : Env G g) (r : Args b g) (z : VN g) : I S (.app C D) ρ r z =
    .ex a.lv (.conj (Rep a .z (cls S D (ρ.ren (wk a.lv)))) (I S C (ρ.ren (wk a.lv)) (.cons .z (r.ren (wk a.lv))) (.s z))) := by
  rw [← cls_at]; rfl
theorem cls_id (C : Con G κ) (ρ : Env G g) (r : Args κ g) (z : VN g) : (cls S C ρ).fn (fun v => v) r z = I S C ρ r z := by
  show I S C (ρ.ren _) r z = _
  rw [Env.ren_id]

/-! ### Sizes -/
theorem sz_Cnd : (κ : Kind) → {g : Ctx} → (φ : Fam κ g) → (s : Nat) → (∀ {h : Ctx} (σ : Ren g h) (r : Args κ h) (z : VN h), sz (φ σ r z) ≤ s) →
    sz (Cnd S κ φ) ≤ max s (32*κ.w+10) + 7*κ.w + 20
  | .st, _, φ, s, e => by
    have a1 := e (wk n) .nil .z
    have a2 := e (h:=n::n::_) (fun v => .s (.s v)) .nil (.s .z)
    have a3 := e (h:=n::n::n::_) (fun v => .s (.s (.s v))) .nil (.s .z)
    have a4 := e (h:=n::n::n::_) (fun v => .s (.s (.s v))) .nil (.s (.s .z))
    have : typeSlot n = 3 := rfl
    simp only [Cnd,Cand0,SNf,sz,sz_all,sz_imp]; omega
  | .ar a b, g, φ, s, e => by
    have p := sz_Cnd a (g:=a.lv::g) (fun σ r z => Mem a (σ .z) r z) (32*a.w+10) (fun _ _ _ => sz_Mem _ _ _ _)
    have q := sz_Cnd b (g:=a.lv::g) (fun σ r z => φ (fun v => σ (.s v)) (.cons (σ .z) r) z) s (fun _ _ _ => e _ _ _)
    have := slot_lv a; have := a.w_pos; have := b.w_pos
    simp only [Cnd,sz_all,sz_imp,Kind.w]; omega
theorem sz_Cand (X : V g κ.lv) : sz (Cand S κ X) ≤ 39*κ.w + 30 :=
  Nat.le_trans (sz_Cnd S κ _ (32*κ.w+10) fun _ _ _ => sz_Mem _ _ _ _) (by omega)
theorem sz_I (C : Con G κ) {g : Ctx} (ρ : Env G g) (r : Args κ g) (z : VN g) : sz (I S C ρ r z) ≤ C.m := by
  induction C generalizing g with
  | @var _ κ X => have := sz_Mem κ (ρ.get X) r z; have := κ.w_pos; simp only [I,Con.m]; omega
  | lam C ih => cases r with | cons x r => exact Nat.le_trans (ih _ _ _) (Nat.le_add_right _ _)
  | @app G a b C D p q =>
    rw [I_app]
    have u := p (ρ.ren (wk a.lv)) (.cons .z (r.ren (wk a.lv))) (.s z)
    have v := sz_Rep (.z : V (a.lv::g) a.lv) (cls S D (ρ.ren (wk a.lv))) D.m (fun _ _ _ => q _ _ _)
    have := slot_lv a; have c := C.w_le; have := D.w_le; have := a.w_pos; have := b.w_pos
    simp only [Kind.w] at c
    simp only [sz,Con.m]; omega
  | fn q A B p s =>
    have u := p (g:=n::n::g) (ρ.ren fun v => .s (.s v)) .nil (.s .z)
    have v := s (g:=n::n::g) (ρ.ren fun v => .s (.s v)) .nil .z
    have : typeSlot n = 3 := rfl
    simp only [I,SNf,sz,sz_all,sz_imp,Con.m]; omega
  | all κ C ih =>
    have u := ih (g:=κ.lv::g) (.cons .z (ρ.ren (wk κ.lv))) .nil (.s z)
    have v := sz_Cand S (.z : V (κ.lv::g) κ.lv)
    have := slot_lv κ; have := κ.w_pos
    have : typeSlot n = 3 := rfl
    simp only [I,SNf,sz,sz_all,sz_imp,Con.m]; omega
theorem cls_Le (C : Con G κ) (ρ : Env G g) : (cls S C ρ).Le C.m := fun _ _ _ => sz_I S C _ _ _

/-- Renaming a constructor only moves its variables. -/
theorem I_CRen (C : Con G κ) (θ : CRen G G') {g : Ctx} (ρ : Env G g) (ρ' : Env G' g) (e : ∀ κ (X : CV G κ), ρ'.get (θ _ X) = ρ.get X)
    (r : Args κ g) (z : VN g) : I S (C.ren θ) ρ' r z = I S C ρ r z := by
  induction C generalizing G' g with
  | var X => simp only [Con.ren,I,e]
  | lam C ih => cases r with | cons x r => exact ih _ (.cons x ρ) (.cons x ρ') (fun κ X => by cases X with | z => rfl | s X => exact e _ X) r z
  | @app G a b C D p q =>
    have e' : ∀ {h : Ctx} (σ : Ren g h) κ (X : CV G κ), (ρ'.ren σ).get (θ _ X) = (ρ.ren σ).get X := fun σ κ X => by
      rw [Env.get_ren,Env.get_ren,e]
    simp only [Con.ren]; rw [I_app,I_app,p θ _ _ (e' _)]
    rw [show cls S (D.ren θ) (ρ'.ren (wk a.lv)) = cls S D (ρ.ren (wk a.lv)) from Cls.ext fun σ r z => by
      show I S (D.ren θ) ((ρ'.ren _).ren σ) r z = I S D ((ρ.ren _).ren σ) r z
      rw [Env.ren_ren,Env.ren_ren]; exact q θ _ _ (e' _) r z]
  | fn q A B p s =>
    have e' : ∀ {h : Ctx} (σ : Ren g h) κ (X : CV _ κ), (ρ'.ren σ).get (θ _ X) = (ρ.ren σ).get X := fun σ κ X => by
      rw [Env.get_ren,Env.get_ren,e]
    simp only [Con.ren,I]; rw [p θ _ _ (e' _),s θ _ _ (e' _)]
  | all κ C ih =>
    have e' : ∀ {h : Ctx} (σ : Ren g h) κ (X : CV _ κ), (ρ'.ren σ).get (θ _ X) = (ρ.ren σ).get X := fun σ κ X => by
      rw [Env.get_ren,Env.get_ren,e]
    simp only [Con.ren,I]
    rw [ih _ (.cons .z (ρ.ren (wk κ.lv))) (.cons .z (ρ'.ren (wk κ.lv))) (fun κ X => by cases X with | z => rfl | s X => exact e' _ _ X)]
theorem I_wk (C : Con G κ) (x : V g a.lv) (ρ : Env G g) (r : Args κ g) (z : VN g) : I S (C.wk a) (.cons x ρ) r z = I S C ρ r z :=
  I_CRen S C _ ρ (.cons x ρ) (fun _ _ => rfl) r z
theorem cls_wk (C : Con G κ) (x : V g a.lv) (ρ : Env G g) : cls S (C.wk a) (.cons x ρ) = cls S C ρ :=
  Cls.ext fun σ r z => I_wk S C (σ x) (ρ.ren σ) r z
end FiniteTypes
