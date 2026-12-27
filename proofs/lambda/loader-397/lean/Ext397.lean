-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Probe397
/- Only labels use the reversed level. Continuations keep the original height. -/
set_option autoImplicit false
namespace BBZ.DOne.T397
open BBZ.Head Driver Rev
open BBZ.Code (Lab ladder two')
noncomputable section
variable {o n k i y : Nat} {t : Row} {T U : Tab} {A B : Cand} {e : Head.Env}
  {c f : Cl} {u : Nat → Nat}

/-- Pushing a composition through the fold changes only the first field. -/
theorem wrap_ok (h : spec o (T.map (Row.shift u)) c A B) (hl : Real f (FnL u)) :
    spec o T (.close wrap (c::f::e)) A B := by
  induction T generalizing A with
  | nil => simpa using h
  | cons t ts ih =>
    rw [List.map_cons] at h
    obtain ⟨P,b,d⟩ := spec_cons.mp h
    refine spec_cons.mpr ⟨_,?_,ih d⟩
    apply lam; intro g hg
    have C : Has (g::c::f::e) 1 (FnL (u ∘ t.f) ⇾ rest o t (A ⇾ P)) := lookup (j:=1) rfl b
    refine ap C ?_
    apply universal; intro x
    apply lam; intro z hz
    exact ap (lookup (j:=3) rfl (hl.special _)) (ap (lookup (j:=1) rfl (hg.special _)) (hz.here _))

theorem copy_ok (ho : 2 ≤ o) (hw : Has e 6 (Table o T)) (hf : Has e 4 (FnL t.f))
    (hv : Has e 0 (Table o t.src)) (hi : Has e 2 (Lab i))
    (hp : Has e 1 (ladder (anyC ⇾ Num n) (i-1))) (pi : 0 < i) :
    Has e copy (Table o (T.map (Row.shift (rename o n (sh o t) i)))) := by
  apply lets
  rintro stk d ⟨c,a,P,Q,rfl,h,b⟩
  exact .lam (fold ((hw.there _).there _) (wrap_ok h (look_ok ho hf hv hi hp pi)) b)

theorem grow_ok (hk : Has e 0 (Cont o k (Table o T))) (he : Has e 4 (Lab (birth o (lev o k)))) :
    Has e grow (Table o T ⇾ Table o [Row.mk k T id]) := by
  apply lam; intro w _
  rintro stk d ⟨c,a,P,Q,rfl,h,b⟩
  obtain ⟨J,z,l⟩ := spec_cons.mp h
  rw [spec_nil.mp l] at z
  have C : Has (c::w::e) 0 (FnL id ⇾ Cont o k (Table o T) ⇾ Lab (birth o (lev o k)) ⇾ P ⇾ Q) := z.here _
  have ident : Has (c::w::e) Head.ident (FnL id) := universal fun _ => identity _
  exact .lam (ap (ap (ap C ident) ((hk.there _).there _)) ((he.there _).there _) b)

theorem concat_ok (hw : Has e 2 (Table o T)) (ha : Has e 0 (Table o T ⇾ Table o U)) :
    Has e (two' (2 ⬝ 4 ⬝ 1 ⬝ (4 ⬝ 1 ⬝ 0))) (Table o (T++U)) := by
  rintro stk d ⟨c,a,P,Q,rfl,h,y,l,rfl,hy,b⟩
  obtain ⟨X,r,z⟩ := spec_append.mp h
  have W := (hw.there c).there y
  have A := ap ((ha.there c).there y) W
  exact .lam (.lam (ap (fold A (spec_var (j:=1) z rfl))
    (ap (fold W (spec_var (j:=1) r rfl)) (hy.here _)) b))

/-- Labels are already captured by the callback. -/
def Val (o k : Nat) (T : Tab) (n y : Nat) : Prop :=
  ∀ c, Real c (GC o k) → Real c (Table o T ⇾ Num n ⇾ Num y)

theorem activate (v : Val o k (T++U) n y) (h : Real c (Cont o k (Table o T))) :
    Real c ((Table o T ⇾ Table o U) ⇾ Num n ⇾ Num y) := by
  intro s d b
  refine h ⟨_,?_,b⟩
  intro e hw hg
  apply lam; intro a ha
  have G := v _ (hg.there a)
  exact ap G (concat_ok (hw.there _) (ha.here _))

theorem extender_ok (hw : Has e 1 (Table o T)) (hg : Has e 2 (GC o k)) : Has e extender (Cont o k (Table o T)) := by
  rintro s d ⟨A,h,b⟩
  exact h e hw hg b

#print axioms activate
#print axioms copy_ok
end
end BBZ.DOne.T397
