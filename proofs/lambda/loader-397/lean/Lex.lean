-- maxilism | CC BY 4.0 for original contributions
import Compose
import Prefix

/- Guard both objects by A. D(i,q,p) compares p with q at position i. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered
open Lev BBZ.Free
variable {g h : Ctx} {t i : Lev} {M P d : Nat} {Γ : Hyps g}

def rev (D : Form (n::t::t::g)) := D.ren (lift n exchange)
def lex (A : Form (t::g)) (D : Form (n::t::t::g)) (j : VN g) :=
  (A.up t).conj ((A.ren (keepArg t t)).conj (race D (rev D) (.s (.s j))))

def separates (A : Form (pwr i::g)) (D : Form (n::pwr i::pwr i::g)) (j : VN g) :=
  Form.all (pwr i) (.all (pwr i) ((A.up (pwr i)).imp ((A.ren (keepArg (pwr i) (pwr i))).imp
    ((upto D (.s (.s j))).imp ((upto (rev D) (.s (.s j))).imp (same .z (.s .z)))))))

theorem lexSize (A : Form (t::g)) (D : Form (n::t::t::g)) (j : VN g) :
    sz (lex A D j) ≤ max (sz A) (sz D) + 12 := by
  have r := raceSize D (rev D) (.s (.s j))
  simp only [lex,rev,sz,sz_up,sz_ren] at *
  omega

theorem lexFlip (A : Form (t::g)) (D : Form (n::t::t::g)) (j : VN g) :
    (lex A D j).ren exchange =
      (A.ren (keepArg t t)).conj ((A.up t).conj (race (rev D) D (.s (.s j)))) := by
  have a : (A.up t).ren exchange = A.ren (keepArg t t) := by
    unfold Form.up
    rw [ren_ren]; exact ren_ext _ _ _ (by intro i v; cases v <;> rfl)
  have b : (A.ren (keepArg t t)).ren exchange = A.up t := by
    unfold Form.up
    rw [ren_ren]; exact ren_ext _ _ _ (by intro i v; cases v <;> rfl)
  have c : (rev D).ren (lift n exchange) = D := by
    unfold rev
    rw [ren_ren]
    apply Form.ident
    intro i v
    cases v with
    | z => rfl
    | s v => cases v with
      | z => rfl
      | s v => cases v <;> rfl
  simp only [lex,Form.ren,a,b,raceRen,c]
  rfl

theorem lexZero (A F : Form (t::g)) (D : Form (n::t::t::g)) (j : VN g)
    (z : zeroF j ∈ Γ) : RPrv M P 18 Γ (initial (A.conj F) (lex A D j)) := by
  apply RPrv.allI
  apply RPrv.impI
  apply RPrv.allI
  apply RPrv.impI
  refine RPrv.andI ?_ (RPrv.andI ?_ ?_)
  · exact RPrv.andE (a:=A.up t) (b:=F.up t) (.tail _ (.head _)) (.hyp (.head _))
  · exact RPrv.andE (a:=A.ren (keepArg t t)) (b:=F.ren (keepArg t t))
      (.head _) (.hyp (.head _))
  · exact noPositions D (rev D) (.s (.s j))
      (.tail _ (more_mem t (.tail _ (more_mem t z))))

theorem lexStep (A : Form (t::g)) (D : Form (n::t::t::g)) (j m : VN g)
    (s : succF j m ∈ Γ) (w : max (sz A) (sz D) + 13 ≤ M) :
    RPrv M P 34 Γ (advances (lex A D j) (D.atV (.s (.s j))) (lex A D m)) := by
  let x : VN (t::t::g) := .s (.s j)
  let y : VN (t::t::g) := .s (.s m)
  let p := A.up t
  let q := A.ren (keepArg t t)
  let b := (lex A D j).ren exchange
  apply RPrv.allI
  apply RPrv.allI
  apply RPrv.impI
  apply RPrv.impI
  refine RPrv.andE (a:=p) (b:=q.conj (race D (rev D) x)) (.tail _ (.head _)) ?_
  refine RPrv.andE (a:=q) (b:=race D (rev D) x) (.tail _ (.head _)) ?_
  refine RPrv.andI (.hyp (.tail _ (.tail _ (.head _)))) (RPrv.andI (.hyp (.head _)) ?_)
  refine RPrv.have' ((race (rev D) D x).imp (D.atV x)) ?_ ?_ ?_
  · have r := raceSize (rev D) D x
    simp only [sz_imp,sz_atV,rev,sz_ren] at r ⊢
    omega
  · apply RPrv.impI
    refine RPrv.mp (a:=b) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) ?_
    unfold b
    rw [lexFlip]
    refine RPrv.andI (.hyp (.tail _ (.head _))) (RPrv.andI ?_ (.hyp (.head _)))
    exact .hyp (.tail _ (.tail _ (.tail _ (.head _))))
  · refine raceStep D (rev D) x y ?_ ?_ (.tail _ (.tail _ (.head _))) (.head _)
    · simp only [rev,sz_ren]; omega
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (more_mem t (more_mem t s))))))))

theorem lexAnti (A : Form (pwr i::g)) (D : Form (n::pwr i::pwr i::g)) (j : VN g)
    (l : 1 ≤ M) (e : separates A D j ∈ Γ) :
    RPrv M P 38 Γ (antisymmetric (lex A D j)) := by
  let t := pwr i
  let x : VN (t::t::g) := .s (.s j)
  let p := A.up t
  let q := A.ren (keepArg t t)
  let a := race D (rev D) x
  let b := race (rev D) D x
  apply RPrv.allI
  apply RPrv.allI
  apply RPrv.impI
  rw [lexFlip]
  refine bothAt (b:=p.imp (q.imp ((upto D x).imp ((upto (rev D) x).imp (same .z (.s .z))))))
    (.tail _ (more_mem t (more_mem t e))) ?_
  refine RPrv.andE (.tail _ (.head _)) ?_
  refine RPrv.andE (a:=p) (b:=q.conj a) (.head _) ?_
  refine RPrv.andE (a:=q) (b:=a) (.tail _ (.head _)) ?_
  refine RPrv.andE (a:=q) (b:=p.conj b)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) ?_
  refine RPrv.andE (a:=p) (b:=b) (.tail _ (.head _)) ?_
  have useBoth {Δ : Hyps (t::t::g)}
      (r : p.imp (q.imp ((upto D x).imp ((upto (rev D) x).imp (same .z (.s .z))))) ∈ Δ)
      (hp : p ∈ Δ) (hq : q ∈ Δ) (ha : a ∈ Δ) (hb : b ∈ Δ) :
      RPrv M P 23 Δ (same .z (.s .z)) := by
    refine RPrv.impE r (.hyp hp) ?_
    refine RPrv.impE (.head _) (.hyp (.tail _ hq)) ?_
    refine RPrv.impE (.head _) ?_ (RPrv.mp (.head _) ?_)
    · exact (shared D (rev D) x l (.tail _ (.tail _ ha)) (.tail _ (.tail _ hb))).mono (by decide)
    · exact shared (rev D) D x l (.tail _ (.tail _ (.tail _ hb))) (.tail _ (.tail _ (.tail _ ha)))
  refine useBoth ?_ (.head _) (.tail _ (.tail _ (.head _))) ?_ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.head _))))))))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def turn (D : Form (n::t::t::g)) : Form (t::t::n::g) :=
  D.ren (put (put (put (thenR (wk n) (thenR (wk t) (wk t))) (.s .z)) .z) (.s (.s .z)))

def row (D : Form (n::t::t::g)) (ρ : Ren g h) (p q : V h t) :=
  D.ren (lift n (put (put ρ p) q))

theorem rowEq (D : Form (n::t::t::g)) (ρ : Ren g h) (p q : V h t) :
    (turn D).ren (put (put (put (above n ρ) .z) (.s p)) (.s q)) = row D ρ p q := by
  unfold turn row
  rw [ren_ren]
  apply ren_ext
  intro i v
  cases v with
  | z => rfl
  | s v => cases v with
    | z => rfl
    | s v => cases v <;> rfl

theorem lexAt (A : Form (t::g)) (D : Form (n::t::t::g)) (j : VN g)
    (ρ : Ren g h) (p q : V h t) :
    (lex A D j).ren (put (put ρ p) q) =
      (A.ren (put ρ p)).conj ((A.ren (put ρ q)).conj (race (row D ρ p q) (row D ρ q p) (ρ j))) := by
  have e : (rev D).ren (lift n (put (put ρ p) q)) = row D ρ q p := by
    unfold rev row
    rw [ren_ren]
    apply ren_ext
    intro i v
    cases v with
    | z => rfl
    | s v => cases v with
      | z => rfl
      | s v => cases v <;> rfl
  simp only [lex,Form.ren,raceRen,e,dropSlot]
  unfold Form.up
  rw [ren_ren]
  rfl

theorem linkAt (D : Form (n::t::t::g)) (ρ : Ren g h) (p q r : V h t) {Δ : Hyps h}
    (e : (Form.all n (transitive (turn D))).ren ρ ∈ Δ) :
    RPrv M P 17 Δ (links (row D ρ p q) (row D ρ q r) (row D ρ p r)) := by
  apply RPrv.allI
  refine openAll (transitive (turn D)) (above n ρ) .z (up₀ n e) ?_
  apply RPrv.impI
  apply RPrv.impI
  rw [← rowEq,← rowEq,← rowEq]
  exact chain (turn D) _ _ (.s q) _ (.tail _ (.tail _ (.head _))) (.tail _ (.head _))
    (.hyp (.head _))

theorem transAt (A : Form (t::g)) (D : Form (n::t::t::g)) (j : VN g)
    (ρ : Ren g h) (p q r : V h t) {Δ : Hyps h} (w : sz D + 10 ≤ M)
    (tr : (Form.all n (transitive (turn D))).ren ρ ∈ Δ)
    (a : (lex A D j).ren (put (put ρ p) q) ∈ Δ)
    (b : (lex A D j).ren (put (put ρ q) r) ∈ Δ) :
    RPrv M P 35 Δ ((lex A D j).ren (put (put ρ p) r)) := by
  rw [lexAt] at a b ⊢
  have szL (u v z : V h t) : sz (links (row D ρ u v) (row D ρ v z) (row D ρ u z)) ≤ M := by
    simp only [links,row,sz_all,sz_imp,sz_ren,typeSlot]; omega
  refine RPrv.have' _ (szL p q r) ((linkAt D ρ p q r tr).mono (by decide)) ?_
  refine RPrv.have' _ (szL q r p) ((linkAt D ρ q r p (.tail _ tr)).mono (by decide)) ?_
  refine RPrv.have' _ (szL r p q) ((linkAt D ρ r p q (.tail _ (.tail _ tr))).mono (by decide)) ?_
  refine RPrv.andE (.tail _ (.tail _ (.tail _ a))) ?_
  refine RPrv.andE (.tail _ (.head _)) ?_
  refine RPrv.andE (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ b))))))) ?_
  refine RPrv.andE (.tail _ (.head _)) ?_
  refine RPrv.andI (.hyp (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (RPrv.andI (.hyp (.head _)) ?_)
  refine joinRaces (row D ρ p q) _ _ (row D ρ q p) _ _ _ (by omega) ?_ ?_ ?_ ?_ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.head _))))))))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.head _)))))))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

theorem lexTrans (A : Form (t::g)) (D : Form (n::t::t::g)) (j : VN g) (w : sz D + 10 ≤ M)
    (tr : Form.all n (transitive (turn D)) ∈ Γ) :
    RPrv M P 45 Γ (transitive (lex A D j)) := by
  let L := lex A D j
  let ρ : Ren g (t::t::t::g) := thenR (wk t) (thenR (wk t) (wk t))
  let p : V (t::t::t::g) t := .s (.s .z)
  let q : V (t::t::t::g) t := .s .z
  let r : V (t::t::t::g) t := .z
  apply RPrv.allI
  apply RPrv.allI
  apply RPrv.allI
  rw [acrossEq L]
  apply RPrv.impI
  apply RPrv.impI
  refine transAt A D j ρ p q r w ?_ (.tail _ (.head _)) (.head _)
  have t' := more_mem t (more_mem t (more_mem t tr))
  unfold Form.up at t'
  rw [ren_ren,ren_ren] at t'
  exact .tail _ (.tail _ t')

#print axioms lexTrans
#print axioms lexStep
#print axioms lexAnti
end FiniteTypes.Ordered
