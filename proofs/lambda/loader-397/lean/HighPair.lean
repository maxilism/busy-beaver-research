-- maxilism | CC BY 4.0 for original contributions
import HighEq

/- Kuratowski pairs at arbitrary levels. Adapted from Pair.
   Each collection uses only the two endpoints as free parameters. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {t : Lev} {M P d : Nat} {Γ : Hyps g}

theorem pairExists (x y : V g t) (w : typeSlot t + 26 ≤ M) :
    RPrv M P 2 Γ (.ex (cell t) (Pair .z (.s x) (.s y))) := by
  let a : Form (pwr t::g) := (Db .z (.s x) (.s x)).or (Db .z (.s x) (.s y))
  have e : max (typeSlot (pwr t)) (sz a) + 7 ≤ M := by
    have b := sz_Db (.z : V (pwr t::g) (pwr t)) (.s x) (.s x)
    have c := sz_Db (.z : V (pwr t::g) (pwr t)) (.s x) (.s y)
    simp only [a,sz_or,typeSlot]; omega
  have lo : Low (typeSlot (pwr t)) a := by
    refine ⟨[t,t], (Db .z (.s (.s .z)) (.s (.s .z))).or (Db .z (.s (.s .z)) (.s .z)),
      put (put (fun {_} (u : V [] _) => nomatch u) x) y, ?_, ?_⟩
    · simp only [high,typeSlot]; omega
    · simp only [Form.or,Form.ren,Db_ren]; rfl
  refine RPrv.collectI a lo e (RPrv.exHere ?_)
  simp only [setDef,a,Form.or,Form.ren,Db_ren]
  exact .hyp (.head _)

theorem pairUnique {z u : V g (cell t)} {x y : V g t}
    (a : Pair z x y ∈ Γ) (b : Pair u x y ∈ Γ) :
    RPrv M P 13 Γ (Eqv z u) := by
  apply RPrv.allI
  apply RPrv.iffI
  · exact RPrv.setI (.tail _ (Pair.mem b)) .z
      (RPrv.setE (.tail _ (Pair.mem a)) .z (.hyp (.head _)))
  · exact RPrv.setI (.tail _ (Pair.mem a)) .z
      (RPrv.setE (.tail _ (Pair.mem b)) .z (.hyp (.head _)))

private def endpoints (x y : V g t) : Form (t::g) :=
  (Eqv .z (.s x)).or (Eqv .z (.s y))

private theorem chooseDb (x y : V g t) (w : typeSlot t + 26 ≤ M) {c : Form g}
    (p : RPrv M P d (Db .z (.s x) (.s y)::more (pwr t) Γ) (c.up (pwr t))) :
    RPrv M P (d+1) Γ c := by
  have low : Low (typeSlot t) (endpoints x y) := by
    refine ⟨[t,t], endpoints (.s .z) .z, put (put (fun {_} (u : V [] _) => nomatch u) x) y, ?_, ?_⟩
    · simp only [high]; omega
    · simp only [endpoints,Form.or,Form.ren,Eqv_ren]; rfl
  refine RPrv.collectI (endpoints x y) low ?_ ?_
  · have h := sz_Eqv (.z : V (t::g) t) (.s x)
    have j := sz_Eqv (.z : V (t::g) t) (.s y)
    rw [endpoints,sz_or]; omega
  · simp only [setDef,endpoints,Form.or,Form.ren,Eqv_ren]
    exact p

private theorem fromDb {u : V g (pwr t)} {x y r s : V g t}
    (a : Db u x y ∈ Γ) (b : Db u r s ∈ Γ) (v : V g t)
    (e : RPrv M P 7 Γ ((Eqv v x).or (Eqv v y))) :
    RPrv M P 15 Γ ((Eqv v r).or (Eqv v s)) := by
  have h : RPrv M P 11 Γ (.mem u v) := RPrv.setI (a:=endpoints x y) a v
    (by rw [endpoints,db_at]; exact e)
  have k := RPrv.setE (a:=endpoints r s) b v h
  rwa [endpoints,db_at] at k

private theorem intoPair {z : V g (cell t)} {x y : V g t} {u : V g (pwr t)}
    (a : Pair z x y ∈ Γ) (b : RPrv M P 2 Γ ((Db u x x).or (Db u x y))) :
    RPrv M P 6 Γ (.mem z u) :=
  RPrv.setI (a:=(Db .z (.s x) (.s x)).or (Db .z (.s x) (.s y))) a u
    (by rw [pair_at]; exact b)

private theorem probe {z : V g (cell t)} {x y : V g t} {c : Form g}
    (w : typeSlot t + 26 ≤ M) (a : Pair z x y ∈ Γ) (u : V g (pwr t))
    (b : RPrv M P 6 Γ (.mem z u))
    (l : RPrv M P 16 (Db u x x::Γ) c) (r : RPrv M P 16 (Db u x y::Γ) c) :
    RPrv M P 19 Γ c := by
  refine RPrv.have' ((Db u x x).or (Db u x y)) ?_ ?_ (RPrv.orE (.head _) ?_ ?_)
  · have s := sz_Db u x x
    have h := sz_Db u x y
    rw [sz_or]; omega
  · have e := RPrv.setE (a:=(Db .z (.s x) (.s x)).or (Db .z (.s x) (.s y))) a u b
    rw [pair_at] at e
    exact e.mono (by decide)
  · exact l.thin (by intro f h; simp only [List.mem_cons] at *; grind only)
  · exact r.thin (by intro f h; simp only [List.mem_cons] at *; grind only)

variable {z : V g (cell t)} {x y i v : V g t}

theorem pairLeft (w : typeSlot t + 26 ≤ M) (a : Pair z x y ∈ Γ) (b : Pair z i v ∈ Γ) :
    RPrv M P 24 Γ (Eqv x i) := by
  refine (chooseDb (d:=19) i i w ?_).mono (by decide)
  rw [Eqv_up]
  refine probe w (.tail _ (Pair.mem a)) .z (intoPair (.tail _ (Pair.mem b)) (.orL (.hyp (.head _)))) ?_ ?_
  all_goals
    refine RPrv.have' ((Eqv (.s x) (.s i)).or (Eqv (.s x) (.s i))) ?_ ?_
      (RPrv.orE (.head _) (.hyp (.head _)) (.hyp (.head _)))
    · have e := sz_Eqv (.s x : V (pwr t::g) t) (.s i)
      rw [sz_or]; omega
    · exact fromDb (.head _) (.tail _ (.head _)) (.s x) (.orL (eqRefl _))

private theorem secondOptions (w : typeSlot t + 26 ≤ M) (a : Pair z x y ∈ Γ) (b : Pair z i v ∈ Γ) :
    RPrv M P 20 Γ ((Eqv y i).or (Eqv y v)) := by
  refine chooseDb x y w ?_
  have r : ((Eqv y i).or (Eqv y v)).up (pwr t) = (Eqv (.s y) (.s i)).or (Eqv (.s y) (.s v)) := by
    simp only [Form.or,Form.up,Form.ren,Eqv_ren]; rfl
  rw [r]
  refine probe w (.tail _ (Pair.mem b)) .z (intoPair (.tail _ (Pair.mem a)) (.orR (.hyp (.head _)))) ?_ ?_
  · refine RPrv.have' ((Eqv (.s y) (.s i)).or (Eqv (.s y) (.s i))) ?_ ?_
      (RPrv.orE (.head _) (RPrv.orL (.hyp (.head _))) (RPrv.orL (.hyp (.head _))))
    · have h := sz_Eqv (.s y : V (pwr t::g) t) (.s i)
      rw [sz_or]; omega
    · exact fromDb (.tail _ (.head _)) (.head _) (.s y) (.orR (eqRefl _))
  · exact (fromDb (.tail _ (.head _)) (.head _) (.s y) (.orR (eqRefl _))).mono (by decide)

theorem pairRight (w : typeSlot t + 26 ≤ M) (a : Pair z x y ∈ Γ) (b : Pair z i v ∈ Γ) :
    RPrv M P 30 Γ (Eqv y v) := by
  have xi := sz_Eqv i x
  have yi := sz_Eqv y i
  have yv := sz_Eqv y v
  have vx := sz_Eqv v x
  have vy := sz_Eqv v y
  refine RPrv.have' (Eqv i x) (by omega) ((pairLeft w b a).mono (by decide)) ?_
  refine RPrv.have' ((Eqv y i).or (Eqv y v)) (by rw [sz_or]; omega)
    ((secondOptions w (.tail _ a) (.tail _ b)).mono (by decide)) ?_
  refine RPrv.orE (.head _) ?_ (.hyp (.head _))
  refine RPrv.have' ((Eqv v x).or (Eqv v y)) (by rw [sz_or]; omega)
    ((secondOptions w (.tail _ (.tail _ (.tail _ b))) (.tail _ (.tail _ (.tail _ a)))).mono (by decide)) ?_
  refine RPrv.orE (.head _) ?_ ((eqSymm (.head _)).mono (by decide))
  refine RPrv.have' (Eqv x v) (by have := sz_Eqv x v; omega) ((eqSymm (.head _)).mono (by decide)) ?_
  refine RPrv.have' (Eqv y x) (by have := sz_Eqv y x; omega)
    ((eqTrans (y:=i) (.tail _ (.tail _ (.tail _ (.head _))))
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).mono (by decide)) ?_
  exact (eqTrans (.head _) (.tail _ (.head _))).mono (by decide)

#print axioms pairExists
#print axioms pairUnique
#print axioms pairLeft
#print axioms pairRight
end FiniteTypes.Ordered.High
