-- maxilism | CC BY 4.0 for original contributions
import Least

/- Use an ordinary least element. L(q,p,...) reads p ≤ q.
   Antisymmetry is required only where the relation holds in both directions. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered
open Lev BBZ.Free
variable {g : Ctx} {k i t : Lev} {M P d : Nat}

def exchange : Ren (t::t::g) (t::t::g) := put (put (thenR (wk t) (wk t)) .z) (.s .z)

def antisymmetric (L : Form (pwr i::pwr i::g)) : Form g :=
  .all (pwr i) (.all (pwr i) ((L.conj (L.ren exchange)).imp (same .z (.s .z))))

def first (B : Form (t::g)) (L : Form (t::t::g)) :=
  B.conj (.all t ((B.ren (keepArg t t)).imp L))

def minimum (B : Form (t::g)) (L : Form (t::t::g)) : Form g :=
  (Form.ex t B).imp (.ex t (first B L))

theorem bothAt {Γ : Hyps (t::t::g)} {c : Form (t::t::g)} {b : Form (t::t::g)}
    (e : ((Form.all t (.all t b)).up t).up t ∈ Γ)
    (r : RPrv M P d (b::Γ) c) : RPrv M P (d+4) Γ c := by
  refine RPrv.allE (a:=((Form.all t b).ren (keepArg t t)).ren (lift t (wk t))) e (.s .z) ?_
  rw [lift_at,again]
  refine RPrv.allE (a:=b.ren (keepArg t t)) (.head _) .z ?_
  rw [again]
  apply r.thin
  intro a m
  rcases List.mem_cons.mp m with rfl|m
  · exact .head _
  · exact .tail _ (.tail _ m)

theorem compare {Γ : Hyps (pwr i::pwr i::g)}
    (B : Form (pwr i::g)) (L : Form (pwr i::pwr i::g))
    (ab : ((antisymmetric L).up (pwr i)).up (pwr i) ∈ Γ)
    (p : (first B L).up (pwr i) ∈ Γ)
    (q : (first B L).ren (keepArg (pwr i) (pwr i)) ∈ Γ) :
    RPrv M P 12 Γ (same .z (.s .z)) := by
  let t := pwr i
  let b := (B.ren (keepArg t t)).imp L
  have qrev : (b.ren (lift t (keepArg t t))).atV (.s .z) =
      (B.up t).imp (L.ren exchange) := by
    have eq : (b.ren (lift t (keepArg t t))).atV (.s .z) = b.ren exchange := by
      unfold Form.atV
      rw [ren_ren]
      apply ren_ext
      intro j v
      cases v with
      | z => rfl
      | s v => cases v <;> rfl
    rw [eq]
    change ((B.ren (keepArg t t)).ren exchange).imp _ = _
    unfold Form.up
    rw [ren_ren,ren_ext B _ (wk t) (by intro j v; cases v <;> rfl)]
  refine bothAt (b:=(L.conj (L.ren exchange)).imp (same .z (.s .z))) ab ?_
  refine RPrv.mp (.head _) (RPrv.andI ?_ ?_)
  · refine RPrv.andE (a:=B.up t) (b:=(Form.all t b).up t) (.tail _ p) ?_
    refine RPrv.allE (a:=b.ren (keepArg t t)) (.tail _ (.head _)) .z ?_
    rw [again]
    refine RPrv.mp (a:=B.ren (keepArg t t)) (.head _) ?_
    exact RPrv.andE (a:=B.ren (keepArg t t)) (b:=(Form.all t b).ren (keepArg t t))
      (.tail _ (.tail _ (.tail _ (.tail _ q)))) (.hyp (.head _))
  · refine RPrv.andE (a:=B.ren (keepArg t t)) (b:=(Form.all t b).ren (keepArg t t))
      (.tail _ q) ?_
    refine RPrv.allE (a:=b.ren (lift t (keepArg t t))) (.tail _ (.head _)) (.s .z) ?_
    rw [qrev]
    refine RPrv.mp (.head _) ?_
    exact RPrv.andE (a:=B.up t) (b:=(Form.all t b).up t)
      (.tail _ (.tail _ (.tail _ (.tail _ p)))) (.hyp (.head _))


variable {Γ : Hyps g}

def bad (A : Form (pwr i::g)) (a : Form (k::pwr i::g)) := A.conj (hasSet a).neg

theorem select (A : Form (pwr i::g)) (a : Form (k::pwr i::g)) (L : Form (pwr i::pwr i::g))
    (ab : antisymmetric L ∈ Γ)
    (mn : minimum (bad A a) L ∈ Γ) :
    RPrv M P 25 Γ (selection A (first (bad A a) L) a) := by
  let t := pwr i
  let B := bad A a
  let f := first B L
  apply RPrv.impI
  refine RPrv.impE (a:=Form.ex t B) (b:=.ex t f) (.tail _ mn) (.hyp (.head _)) ?_
  refine RPrv.exE (.head _) ?_
  refine RPrv.exHere (b:=f.conj ((only f).conj (hasSet a).neg)) ?_
  refine RPrv.andI (.hyp (.head _)) (RPrv.andI ?_ ?_)
  · apply RPrv.allI
    apply RPrv.impI
    have e := more_mem t (more_mem t ab)
    refine (compare B L ?_ ?_ ?_).mono (by omega)
    · exact .tail _ (.tail _ (.tail _ (.tail _ e)))
    · exact .tail _ (.head _)
    · exact .head _
  · refine RPrv.andE (a:=B) (b:=.all t ((B.ren (keepArg t t)).imp L)) (.head _) ?_
    exact RPrv.andE (a:=A) (b:=(hasSet a).neg) (.head _) (.hyp (.tail _ (.head _)))

def size (A : Form (pwr i::g)) (a : Form (k::pwr i::g)) (L : Form (pwr i::pwr i::g)) :=
  max (max (typeSlot i) (typeSlot k)) (max (max (sz A) (sz a)) (sz L))

theorem minCost (A : Form (pwr i::g)) (a : Form (k::pwr i::g)) (L : Form (pwr i::pwr i::g)) :
    span A (first (bad A a) L) a ≤ size A a L + 16 ∧
    sz (minimum (bad A a) L) ≤ size A a L + 21 ∧
    sz (antisymmetric L) ≤ size A a L + 21 := by
  let m := size A a L
  have h : typeSlot i ≤ m ∧ typeSlot k ≤ m ∧ sz A ≤ m ∧ sz a ≤ m ∧ sz L ≤ m := by
    unfold m size; omega
  have hb : sz (bad A a) ≤ m + 10 := by
    simp only [bad, hasSet, sz, sz_setDef, typeSlot]; omega
  have hf : sz (first (bad A a) L) ≤ m + 16 := by
    simp only [first, sz, sz_all, sz_imp, sz_ren, typeSlot]; omega
  refine ⟨?_,?_,?_⟩
  · unfold span; omega
  · simp only [minimum, sz, sz_imp, typeSlot]; omega
  · simp only [antisymmetric, sz, sz_imp, sz_all, sz_same, sz_ren, typeSlot]; omega

/-- The exact premises needed for comprehension with a single high parameter.
    No assumption of simultaneous comprehension for arbitrary parameters. -/
theorem ordered {e : Nat} (A : Form (pwr i::g)) (a : Form (k::pwr i::g))
    (L : Form (pwr i::pwr i::g)) (lo : high g ≤ typeSlot k)
    (w : size A a L + 40 ≤ M)
    (ab : RPrv M P d Γ (antisymmetric L))
    (mn : RPrv M P e Γ (minimum (bad A a) L)) :
    RPrv M P (max d (max e (2*dep a+39)+1)+1) Γ (total A a) := by
  obtain ⟨c₁,c₂,c₃⟩ := minCost A a L
  refine RPrv.have' (antisymmetric L) (by omega) (ab.mono (Nat.le_max_left _ _)) ?_
  refine RPrv.mono ?_ (Nat.le_max_right _ _)
  refine RPrv.have' (minimum (bad A a) L) (by omega)
    ((mn.thin fun _ j => .tail _ j).mono (Nat.le_max_left _ _)) ?_
  refine RPrv.mono ?_ (Nat.le_max_right _ _)
  refine RPrv.mono (solve A _ a lo ?_ (select A a L (.tail _ (.head _)) (.head _))) (by omega)
  omega

#print axioms ordered
end FiniteTypes.Ordered
