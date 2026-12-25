-- maxilism | CC BY 4.0
import Kinds

/-! Comprehension at every kind: each class of tuples has an object (`Prv.obj`), at a height that is
    quadratic in the size of the kind. This is the step on which the interpretation of type
    constructors rests. Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
variable {g h l : Ctx} {i j k : Lev} {M P d d' : Nat} {Γ Δ : Hyps g} {κ a b : Kind}

/-- C at a fixed first argument. -/
def Cls.app (C : Cls (.ar a b) g) (x : V g a.lv) : Cls b g :=
  ⟨fun ρ r z => C.fn ρ (.cons (ρ x) r) z,fun ρ σ _ z => C.nat ρ σ _ z⟩
theorem Cls.Le.app {C : Cls (.ar a b) g} {s : Nat} (e : C.Le s) (x : V g a.lv) : (C.app x).Le s := fun _ _ _ => e _ _ _

/-- Every tuple of G is in D. -/
def Inc (G : V g κ.lv) (D : Cls κ g) : Form g :=
  AllA κ fun σ r => .all n (.imp (Mem κ (.s (σ G)) (r.ren (wk n)) .z) (D.fn (fun v => .s (σ v)) (r.ren (wk n)) .z))
theorem Inc_nat (X : V g κ.lv) (C : Cls κ g) {l h h' : Ctx} (ρ : Ren g l) (σ : Ren g h) (τ : Ren h h') (σ' : Ren l h') (r : Args κ h)
    (c : ∀ {i} (v : V g i), σ' (ρ v) = τ (σ v)) :
    (Form.all n (.imp (Mem κ (.s (σ X)) (r.ren (wk n)) .z) (C.fn (fun v => .s (σ v)) (r.ren (wk n)) .z))).ren τ
    = .all n (.imp (Mem κ (.s (σ' (ρ X))) ((r.ren τ).ren (wk n)) .z)
        ((C.at ρ).fn (fun v => .s (σ' v)) ((r.ren τ).ren (wk n)) .z)) := by
  have e : (r.ren (wk n)).ren (lift n τ) = (r.ren τ).ren (wk n) := by rw [Args.ren_ren,Args.ren_ren]; rfl
  have f : @(fun {i} (v : V g i) => V.s (j:=n) (τ (σ v))) = @(fun {i} (v : V g i) => V.s (j:=n) (σ' (ρ v))) :=
    ren_fun_ext fun v => congrArg V.s (c v).symm
  have q : C.fn (fun v => .s (τ (σ v))) ((r.ren τ).ren (wk n)) .z = C.fn (fun v => .s (σ' (ρ v))) ((r.ren τ).ren (wk n)) .z :=
    congrArg (fun f : Ren g (n::h') => C.fn f ((r.ren τ).ren (wk n)) .z) f
  simp only [Form.all,Form.imp,Form.ren,Mem_ren,C.nat,Cls.at,e,lift]
  rw [q,c X]
theorem Inc_ren (X : V g κ.lv) (C : Cls κ g) (ρ : Ren g h) : (Inc X C).ren ρ = Inc (ρ X) (C.at ρ) :=
  AllA_ren κ _ _ ρ fun σ τ σ' r c => Inc_nat X C ρ σ τ σ' r c
theorem sz_incBody {C : Cls κ g} {s : Nat} (e : C.Le s) (X : V (n::h) κ.lv) (ρ : Ren g (n::h)) (r : Args κ (n::h)) :
    sz (Form.all n (.imp (Mem κ X r .z) (C.fn ρ r .z))) ≤ 32*κ.w + s + 16 := by
  have := sz_Mem κ X r .z
  have := e ρ r .z
  have : typeSlot n = 3 := rfl
  rw [sz_all,sz_imp]; omega
theorem sz_Inc (X : V g κ.lv) (C : Cls κ g) (s : Nat) (e : C.Le s) : sz (Inc X C) ≤ 39*κ.w + s + 16 :=
  Nat.le_trans (sz_AllA κ _ _ fun _ r => sz_incBody e _ _ _) (by omega)

/-- The members of the object of C at an arrow kind. -/
def objF (C : Cls (.ar a b) g) : Form (pl a.lv b.lv::g) :=
  .ex a.lv (.ex b.lv (.conj (HP (.s (.s .z)) (.s .z) .z) (Inc .z ((C.at fun v => .s (.s (.s v))).app (.s .z)))))
theorem objF_ren (C : Cls (.ar a b) g) (ρ : Ren g h) : (objF C).ren (lift _ ρ) = objF (C.at ρ) := by
  simp only [objF,Form.ren,HP_ren,Inc_ren]; rfl
theorem objF_at (C : Cls (.ar a b) g) (p : V g (pl a.lv b.lv)) : (objF C).atV p =
    .ex a.lv (.ex b.lv (.conj (HP (.s (.s p)) (.s .z) .z) (Inc .z ((C.at fun v => .s (.s v)).app (.s .z))))) := by
  simp only [objF,Form.atV,Form.ren,HP_ren,Inc_ren]; rfl
theorem sz_objF (C : Cls (.ar a b) g) (s : Nat) (e : C.Le s) : sz (objF C) ≤ 39*(a.w+b.w) + s + 20 := by
  have A := sz_HP (.s (.s .z) : V (b.lv::a.lv::pl a.lv b.lv::g) (pl a.lv b.lv)) (.s .z) .z
  have B := sz_Inc (.z : V (b.lv::a.lv::pl a.lv b.lv::g) b.lv) ((C.at fun v => .s (.s (.s v))).app (.s .z)) s (Cls.Le.app (e.at _) _)
  have := slot_lv a; have := slot_lv b; have := a.w_pos; have := b.w_pos
  simp only [objF,sz]; omega

namespace Prv
variable {c : Form g}
theorem incOut {X : V g κ.lv} {C : Cls κ g} {s : Nat} (m : Inc X C ∈ Γ) (e : C.Le s) (l : 39*κ.w + s + 16 ≤ M)
    {r : Args κ g} {z : V g n} (p : Prv M P d Γ (Mem κ X r z)) : Prv M P (d+2*κ.w+4) Γ (C.fn (fun v => v) r z) := by
  have w := useA (M:=M) (P:=P) (d:=d) m (fun σ τ r => Inc_nat X C (fun v => v) σ τ (fun v => τ (σ v)) r (fun _ => rfl)) r
    (fun σ r => Nat.le_trans (Nat.add_le_add_right (sz_incBody e _ _ _) _) (by omega))
  have q : (r.ren (wk n)).ren (plug z) = r := by rw [Args.ren_ren]; exact Args.ren_id r
  have t : (Form.imp (Mem κ (.s X) (r.ren (wk n)) .z) (C.fn (fun v => .s v) (r.ren (wk n)) .z)).atV z
      = .imp (Mem κ X r z) (C.fn (fun v => v) r z) := by
    simp only [Form.imp,Form.atV,Form.ren,Mem_ren,C.nat,q]; rfl
  refine .mono (.have' (d:=d+2*κ.w+3) _ ?_ (w.mono (by omega)) ?_) (by omega)
  · exact Nat.le_trans (sz_incBody e _ _ _) (by omega)
  refine .mono (.allE (d:=d+1) (.head _) z ?_) (by omega)
  rw [t]
  exact .mp (.head _) (p.thin fun _ h => .tail _ (.tail _ h))
theorem incI {X : V g κ.lv} {C : Cls κ g}
    (p : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (r : Args κ h) (z : V h n), (∀ b, b ∈ Γ → b.ren σ ∈ Θ) →
      Mem κ (σ X) r z ∈ Θ → Prv M P d Θ (C.fn σ r z)) : Prv M P (d+4+2*κ.w) Γ (Inc X C) := by
  refine allA (d:=d+4) ?_
  intro h σ Θ r m
  refine .allI (d:=d+2) (.impI (d:=d) (p (fun v => .s (σ v)) _ _ _ ?_ (.head _)))
  intro b i
  have t := more_mem n (m b i)
  rw [Form.up,ren_ren] at t
  exact .tail _ t
/-- An object of C contains only tuples of C. -/
theorem repInc {X : V g κ.lv} {C : Cls κ g} {s : Nat} (m : Rep κ X C ∈ Γ) (e : C.Le s) (l : 39*κ.w + s + 17 ≤ M) :
    Prv M P (d+8+4*κ.w) Γ (Inc X C) := by
  refine .mono (.incI (d:=d+2*κ.w+4) ?_) (by omega)
  intro h σ Θ r z i j
  have t := i _ m
  rw [Rep_ren] at t
  exact .mono (repOut (d:=0) t (e.at σ) (by omega) (.hyp j)) (by omega)
end Prv

theorem HP.mem {p : V g (pl i j)} {x : V g i} {q : V g j} (m : HP p x q ∈ Γ) : HP (.s p) (.s x) (.s q) ∈ more k Γ := by
  have t := more_mem k m; rwa [Form.up,HP_ren] at t
theorem Mem.mem {X : V g κ.lv} {r : Args κ g} {z : V g n} (m : Mem κ X r z ∈ Γ) :
    Mem κ (.s X) (r.ren (wk k)) (.s z) ∈ more k Γ := by
  have t := more_mem k m; rwa [Form.up,Mem_ren] at t
theorem Rep.mem {X : V g κ.lv} {C : Cls κ g} (m : Rep κ X C ∈ Γ) : Rep κ (.s X) (C.at (wk k)) ∈ more k Γ := by
  have t := more_mem k m; rwa [Form.up,Rep_ren] at t
theorem Inc.mem {X : V g κ.lv} {C : Cls κ g} (m : Inc X C ∈ Γ) : Inc (.s X) (C.at (wk k)) ∈ more k Γ := by
  have t := more_mem k m; rwa [Form.up,Inc_ren] at t

/-- Height of the comprehension proof at a kind. -/
def objc : Kind → Nat
  | .st => 3
  | .ar a b => objc b + 60*(a.w+b.w) + 400
theorem objc_le (κ : Kind) : objc κ ≤ 460 * (κ.w * κ.w) := by
  induction κ with
  | st => simp only [objc,Kind.w]; omega
  | ar a b _ q =>
    have ha := a.w_pos; have hb := b.w_pos
    have e : (a.w+b.w)*(a.w+b.w) = a.w*a.w + 2*(a.w*b.w) + b.w*b.w := by
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm b.w a.w]; omega
    have h1 : a.w ≤ a.w*a.w := Nat.le_mul_of_pos_left _ ha
    have h2 : b.w ≤ a.w*b.w := Nat.le_mul_of_pos_left _ ha
    simp only [objc,Kind.w,e]; omega

theorem IsSet.mem {S : V g (pwr j)} {A : Form (j::g)} (m : IsSet S A ∈ Γ) :
    IsSet (.s S) (A.ren (lift j (wk k))) ∈ more k Γ := more_mem k m

namespace Prv
variable {c : Form g}
/-- Opens a membership at an arrow kind. New variables: p = 0, G = 1. -/
theorem memE {F : V g (Kind.ar a b).lv} {x : V g a.lv} {r : Args b g} {z : V g n} (m : Mem (.ar a b) F (.cons x r) z ∈ Γ)
    (q : Prv M P d (.mem (.s (.s F)) (.z : V (pl a.lv b.lv::b.lv::g) _)::HP .z (.s (.s x)) (.s .z)::
      Mem b (.s .z) (r.ren fun v => .s (.s v)) (.s (.s z))::more (pl a.lv b.lv) (more b.lv Γ)) ((c.up b.lv).up (pl a.lv b.lv))) :
    Prv M P (d+4) Γ c := by
  rw [Mem] at m
  refine .exE (d:=d+3) m (.exE (d:=d+2) (.head _) (.andE (d:=d+1) (.head _) (.andE (d:=d) (.tail _ (.head _)) ?_)))
  refine q.thin ?_
  intro b h
  simp only [List.mem_cons] at h
  rcases h with rfl|rfl|rfl|h
  · exact .tail _ (.tail _ (.head _))
  · exact .head _
  · exact .tail _ (.head _)
  · refine .tail _ (.tail _ (.tail _ (.tail _ (.tail _ ?_))))
    obtain ⟨u,hu,e⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨u,.tail _ hu,e⟩
/-- Opens the members of the comprehension object. New variables: G' = 0, x' = 1. -/
theorem objE {C : Cls (.ar a b) g} {p : V g (pl a.lv b.lv)} (m : (objF C).atV p ∈ Γ)
    (q : Prv M P d (HP (.s (.s p)) (.s .z) .z::Inc .z ((C.at fun v => .s (.s v)).app (.s .z))::
      more b.lv (more a.lv Γ)) ((c.up a.lv).up b.lv)) : Prv M P (d+3) Γ c := by
  rw [objF_at] at m
  refine .exE (d:=d+2) m (.exE (d:=d+1) (.head _) (.andE (d:=d) (.head _) ?_))
  refine q.thin ?_
  intro b h
  simp only [List.mem_cons] at h
  rcases h with rfl|rfl|h
  · exact .head _
  · exact .tail _ (.head _)
  · refine .tail _ (.tail _ (.tail _ ?_))
    obtain ⟨u,hu,e⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨u,.tail _ hu,e⟩

/-- First half of comprehension at an arrow: the object has only tuples of C. -/
theorem obj1 {F : V g (Kind.ar a b).lv} {C : Cls (.ar a b) g} {s : Nat} (e : C.Le s) (l : 46*(a.w+b.w)+s+60 ≤ M)
    (m : IsSet F (objF C) ∈ Γ) (x : V g a.lv) (r : Args b g) (z : V g n) (i : Mem (.ar a b) F (.cons x r) z ∈ Γ) :
    Prv M P (d+48*(a.w+b.w)+250) Γ (C.fn (fun v => v) (.cons x r) z) := by
  have ta := slot_lv a; have tb := slot_lv b; have wa := a.w_pos; have wb := b.w_pos
  refine .mono (.memE (d:=d+48*(a.w+b.w)+240) i ?_) (by omega)
  have m2 := IsSet.mem (k:=pl a.lv b.lv) (IsSet.mem (k:=b.lv) m)
  rw [objF_ren,objF_ren] at m2
  let C2 : Cls (.ar a b) (pl a.lv b.lv::b.lv::g) := (C.at (wk _)).at (wk _)
  have e2 : C2.Le s := Cls.Le.at (Cls.Le.at e _) _
  have so := sz_objF C2 s e2
  refine .have' (d:=d+48*(a.w+b.w)+239) ((objF C2).atV .z) (by rw [sz_atV]; omega) ?_ ?_
  · exact .mono (.setE (d:=0) (.tail _ (.tail _ (.tail _ m2))) .z (.hyp (.head _))) (by omega)
  refine .mono (.objE (d:=d+48*(a.w+b.w)+230) (.head _) ?_) (by omega)
  -- variables: G' = 0, x' = 1, p = 2, G = 3
  let g4 : Ctx := b.lv::a.lv::pl a.lv b.lv::b.lv::g
  let G' : V g4 b.lv := .z
  let x' : V g4 a.lv := .s .z
  let G : V g4 b.lv := .s (.s (.s .z))
  let X : V g4 a.lv := .s (.s (.s (.s x)))
  let C4 : Cls (.ar a b) g4 := C2.at fun v => .s (.s v)
  have e4 : C4.Le s := Cls.Le.at e2 _
  have hp : HP (.s (.s .z) : V g4 (pl a.lv b.lv)) X G ∈ more b.lv (more a.lv ((objF C2).atV .z::.mem (.s (.s F)) (.z : V (pl a.lv b.lv::b.lv::g) _)::HP .z (.s (.s x)) (.s .z)::
      Mem b (.s .z) (r.ren fun v => .s (.s v)) (.s (.s z))::more (pl a.lv b.lv) (more b.lv Γ))) :=
    HP.mem (HP.mem (.tail _ (.tail _ (.head _))))
  have hm := Mem.mem (k:=b.lv) (Mem.mem (k:=a.lv) (Γ:=(objF C2).atV .z::.mem (.s (.s F)) (.z : V (pl a.lv b.lv::b.lv::g) _)::HP .z (.s (.s x)) (.s .z)::
      Mem b (.s .z) (r.ren fun v => .s (.s v)) (.s (.s z))::more (pl a.lv b.lv) (more b.lv Γ)) (.tail _ (.tail _ (.tail _ (.head _)))))
  have pz : ps a.lv b.lv ≤ M := by unfold ps; omega
  have s1 := sz_Eqv x' X; have s2 := sz_Eqv G' G
  refine .have' (d:=d+48*(a.w+b.w)+229) (Eqv x' X) (by omega)
    (.mono (.hp_fst (d:=d) pz (.head _) (.tail _ (.tail _ hp))) (by omega)) ?_
  refine .have' (d:=d+48*(a.w+b.w)+228) (Eqv G' G) (by omega)
    (.mono (.hp_snd (d:=d) pz (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ hp)))) (by omega)) ?_
  -- replace x' by x, then G' by G
  let φ : Form (a.lv::g4) := Inc (.s G') ((C4.at (wk _)).app .z)
  have hφ : ∀ y, φ.atV y = Inc G' (C4.app y) := fun y => Inc_ren _ _ _
  have sφ : sz φ ≤ 39*b.w+s+16 := sz_Inc _ _ s (Cls.Le.app (Cls.Le.at e4 _) _)
  let χ : Form (b.lv::g4) := Inc .z ((C4.at (wk _)).app (.s X))
  have hχ : ∀ y, χ.atV y = Inc y (C4.app X) := fun y => Inc_ren _ _ _
  have sχ : sz χ ≤ 39*b.w+s+16 := sz_Inc _ _ s (Cls.Le.app (Cls.Le.at e4 _) _)
  refine .have' (d:=d+48*(a.w+b.w)+227) (φ.atV X) (by rw [sz_atV]; omega)
    (.mono (.leib (d:=0) φ (x:=x') (by omega) (.tail _ (.head _)) (by rw [hφ]; exact .hyp (.tail _ (.tail _ (.tail _ (.head _)))))) (by omega)) ?_
  refine .have' (d:=d+48*(a.w+b.w)+226) (χ.atV G) (by rw [sz_atV]; omega)
    (.mono (.leib (d:=0) χ (x:=G') (by omega) (.tail _ (.head _)) (by rw [hχ]; exact .hyp (by rw [hφ]; exact .head _))) (by omega)) ?_
  rw [hχ]
  have w := incOut (M:=M) (P:=P) (d:=0) (Γ:=Inc G (C4.app X)::φ.atV X::Eqv G' G::Eqv x' X::HP (.s (.s .z)) (.s .z) .z::Inc .z (C4.app (.s .z))::
    more b.lv (more a.lv ((objF C2).atV .z::.mem (.s (.s F)) (.z : V (pl a.lv b.lv::b.lv::g) _)::HP .z (.s (.s x)) (.s .z)::
      Mem b (.s .z) (r.ren fun v => .s (.s v)) (.s (.s z))::more (pl a.lv b.lv) (more b.lv Γ))))
    (.head _) (Cls.Le.app e4 X) (by omega) (.hyp (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hm)))))))
  refine .mono (cast (congrArg (Prv M P _ _) ?_) w) (by omega : 0+2*b.w+4 ≤ _)
  simp only [Form.up,C.nat,Args.ren,Args.ren_ren]; rfl
theorem memI {F : V g (Kind.ar a b).lv} {x : V g a.lv} {r : Args b g} {z : V g n} (G : V g b.lv) (p : V g (pl a.lv b.lv))
    (h1 : Prv M P d Γ (.mem F p)) (h2 : Prv M P d Γ (HP p x G)) (h3 : Prv M P d Γ (Mem b G r z)) :
    Prv M P (d+4) Γ (Mem (.ar a b) F (.cons x r) z) := by
  rw [Mem]
  refine .exI (d:=d+3) G (.exI (d:=d+2) p ?_)
  simp only [Form.atV,Form.ren,HP_ren,Mem_ren,Args.ren_ren]
  have q : r.ren (fun v => plug p (lift (pl a.lv b.lv) (plug G) (.s (.s v)))) = r := Args.ren_id r
  rw [q]
  exact .andI (d:=d+1) (.mono h1 (by omega)) (.andI (d:=d) h2 h3)
/-- Second half: the object has every tuple of C, given an object for C at the first argument. -/
theorem obj2 {F : V g (Kind.ar a b).lv} {C : Cls (.ar a b) g} {s : Nat} (e : C.Le s) (l : 46*(a.w+b.w)+s+60 ≤ M)
    (m : IsSet F (objF C) ∈ Γ) (x : V g a.lv) (r : Args b g) (z : V g n)
    (o : Prv M P d Γ (.ex b.lv (Rep b .z ((C.app x).at (wk b.lv))))) (i : C.fn (fun v => v) (.cons x r) z ∈ Γ) :
    Prv M P (d+4*b.w+50) Γ (Mem (.ar a b) F (.cons x r) z) := by
  have ta := slot_lv a; have tb := slot_lv b; have wa := a.w_pos; have wb := b.w_pos
  have pz : ps a.lv b.lv ≤ M := by unfold ps; omega
  have s1 := sz_Rep (.z : V (b.lv::g) b.lv) ((C.app x).at (wk b.lv)) s (Cls.Le.at (Cls.Le.app e x) _)
  refine .have' (d:=d+4*b.w+49) _ (by simp only [sz]; omega) (o.mono (by omega)) (.exE (d:=d+4*b.w+48) (.head _) ?_)
  have s2 := sz_HP (.z : V (pl a.lv b.lv::b.lv::g) _) (.s (.s x)) (.s .z)
  have := slot_pl a.lv b.lv
  refine .have' (d:=d+4*b.w+47) _ ?_ (.mono (.hp_total (d:=0) (.s x) .z pz) (by omega)) (.exE (d:=d+4*b.w+46) (.head _) ?_)
  · simp only [sz]; omega
  simp only [Form.up,Mem_ren,Args.ren]
  have m2 := IsSet.mem (k:=pl a.lv b.lv) (Γ:=Form.ex _ (HP .z (.s (.s x)) (.s .z))::Rep b .z ((C.app x).at (wk b.lv))::
    more b.lv (.ex b.lv (Rep b .z ((C.app x).at (wk b.lv)))::Γ)) (.tail _ (.tail _ (IsSet.mem (k:=b.lv) (.tail _ m))))
  rw [objF_ren,objF_ren] at m2
  have r2 := Rep.mem (k:=pl a.lv b.lv) (Γ:=Form.ex _ (HP .z (.s (.s x)) (.s .z))::Rep b .z ((C.app x).at (wk b.lv))::
    more b.lv (.ex b.lv (Rep b .z ((C.app x).at (wk b.lv)))::Γ)) (.tail _ (.head _))
  have i2 := more_mem (pl a.lv b.lv) (Γ:=Form.ex _ (HP .z (.s (.s x)) (.s .z))::Rep b .z ((C.app x).at (wk b.lv))::
    more b.lv (.ex b.lv (Rep b .z ((C.app x).at (wk b.lv)))::Γ)) (.tail _ (.tail _ (more_mem b.lv (.tail _ i))))
  rw [Form.up,Form.up,C.nat,C.nat] at i2
  have e2 : (((C.app x).at (wk b.lv)).at (wk (pl a.lv b.lv))).Le s := Cls.Le.at (Cls.Le.at (Cls.Le.app e x) _) _
  refine .mono (.memI (d:=d+4*b.w+40) (.s .z) .z ?_ (.hyp (.head _)) ?_) (by omega)
  · refine .mono (.setI (d:=d+4*b.w+20) (.tail _ m2) .z ?_) (by omega)
    rw [objF_at]
    refine .exI (d:=d+4*b.w+19) (.s (.s x)) (.exI (d:=d+4*b.w+18) (.s .z) ?_)
    simp only [Form.atV,Form.ren,HP_ren,Inc_ren]
    refine .andI (d:=d+4*b.w+17) (.hyp (.head _)) (.mono (.repInc (d:=0) (.tail _ r2) e2 (by omega)) (by omega))
  · refine .mono (.repIn (d:=0) (.tail _ r2) e2 (by omega) (.hyp (.tail _ ?_))) (by omega)
    exact i2
/-- Comprehension at every kind: every class has an object. -/
theorem obj {g : Ctx} {Γ : Hyps g} (κ : Kind) (C : Cls κ g) {s : Nat} (e : C.Le s) (l : 46*κ.w+s+60 ≤ M) :
    Prv M P (d+objc κ) Γ (.ex κ.lv (Rep κ .z (C.at (wk κ.lv)))) := by
  induction κ generalizing g s with
  | st =>
    have := e (wk n) .nil .z
    refine .mono (.exSet (d:=d) (C.fn (wk n) .nil .z) (by simp only [typeSlot]; omega) (.hyp ?_)) (by simp only [objc]; omega)
    rw [C.nat]; exact .head _
  | ar a b _ q =>
    have t := sz_objF C s e
    have ta := slot_lv a; have tb := slot_lv b; have wa := a.w_pos; have wb := b.w_pos; have := slot_pl a.lv b.lv
    simp only [Kind.w] at l
    refine .mono (.exSet (d:=d+objc b+48*(a.w+b.w)+255+2*(a.w+b.w)) (objF C) (by omega) ?_) (by simp only [objc]; omega)
    rw [objF_ren]
    refine .repI (κ:=.ar a b) (d:=d+objc b+48*(a.w+b.w)+250) ?_ ?_
    · intro h σ Θ r z i j
      cases r with | cons x r =>
      have m := i _ (.head _)
      rw [IsSet_ren,objF_ren] at m
      exact .mono (.obj1 (d:=d) (Cls.Le.at (Cls.Le.at e _) _) l m x r z j) (by omega)
    · intro h σ Θ r z i j
      cases r with | cons x r =>
      have m := i _ (.head _)
      rw [IsSet_ren,objF_ren] at m
      refine .mono (.obj2 (d:=d+objc b) (Cls.Le.at (Cls.Le.at e _) _) l m x r z (q (s:=s) _ (Cls.Le.app (Cls.Le.at (Cls.Le.at e _) _) x) (by omega)) j) (by omega)
end Prv
end FiniteTypes
