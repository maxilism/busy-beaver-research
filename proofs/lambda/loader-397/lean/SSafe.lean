-- maxilism | CC BY 4.0 for original contributions
import SLeaf

/- A value certified at birth has no higher-sort member outside its
   strict past. Uniqueness and disjointness of tags are both needed. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g h : Ctx} {i j t : Lev} {M P K : Nat} {Γ : Hyps h}
variable {B : V h (book (cell t))} {z : V h (cell t)}

private theorem supportedPast (v : Le (pwr j) t) {a : Form (pwr j::g)} {ρ : Ren g h}
    {x : V h (pwr (pwr j))} {y : V h (pwr j)}
    (s : defines (before B z) a ρ x ∈ Γ) (m : Form.mem x y ∈ Γ) :
    RPrv M P 10 Γ (earlier v B z y) := by
  let X := (Chart.here (before B z)).exactAt (a.ren (lift (pwr j) ρ))
  have p := RPrv.setE (d:=0) (M:=M) (P:=P) (a:=X) s y (.hyp m)
  have e : X.atV y = ((before B z).permit y).conj
      ((((Chart.here (before B z)).ren (wk (pwr j))).read (a.ren (lift (pwr j) ρ))).atV y) := by
    simp only [X,Chart.exactAt,Chart.wrap,Chart.test,Chart.ren,Form.atV,Form.ren,View.permitRen]
    rfl
  rw [e] at p
  have a' : (before B z).permit y = earlier v B z y := by
    rw [View.permit,dite_eq_left (High.raiseSlot v),levelEq (toLevel _ _ (High.raiseSlot v)) v]; rfl
  rw [a'] at p
  intro l w
  have f := l.all _ s
  change sz (IsSet x X) ≤ M at f
  have u : sz (X.atV y) ≤ M := by rw [sz_atV]; rw [sz_IsSet] at f; omega
  rw [e,a'] at u
  exact RPrv.have' _ u (p.mono (by decide)) (.andE (.head _) (.hyp (.head _))) l w

private theorem tagPast (u : Le (pwr i) t) (v : Le (pwr (pwr j)) t) (e : Le (pwr j) t)
    {a : Form (i::g)} {ρ : Ren g h} {X : V h (pwr i)} {x : V h (pwr (pwr j))} {y : V h (pwr j)}
    (w : 7*typeSlot t+1000 ≤ M) (q : tag u z X ∈ Γ) (s : defines (before B z) a ρ X ∈ Γ)
    (b : tag v z x ∈ Γ) (m : Form.mem x y ∈ Γ) :
    RPrv M P (100*typeSlot t+520) Γ (earlier e B z y) := by
  by_cases p : i = pwr j
  · subst i
    rw [levelEq u v] at q
    have := High.raiseSlot v
    refine RPrv.have' (Eqv x X) (by have := sz_Eqv x X; omega) ((tagInj v (by omega) b q).mono (by omega)) ?_
    refine RPrv.have' (.mem X y) (by rw [sz]; have := High.raiseSlot e; omega) ?_ ?_
    · exact .setE (S:=x) (a:=.mem (.s X) .z) (.head _) y (.hyp (.tail _ m))
    · exact (supportedPast e (.tail _ (.tail _ s)) (.head _)).mono (by omega)
  · exact (tagSort u v (fun k => p (Lev.pwr.inj k)) (by omega) q b).mono (by omega)

theorem leafSound (u : Le (pwr i) t) (a : Form (i::g)) (w : 7*typeSlot t+1000 ≤ M) :
    Sound (leaf u a) K M P (100*typeSlot t+20*sz a+600) := by
  constructor
  · intro h Γ S ρ z z' _ p q
    exact (leafUnique w p q).mono (by omega)
  · intro h Γ S T ρ z _ _ e
    exact (leafStable u a w ρ z e).mono (by omega)
  · intro h Γ S ρ z _ p
    rw [leafRun] at p
    exact .andE p (.hyp (.head _))
  · intro h Γ B i v e ρ x y z _ _ p b m
    rw [leafRun] at p
    refine RPrv.andE p (RPrv.exE (.tail _ (.head _)) (RPrv.andE (.head _) ?_))
    rw [Form.up,earlierRen]
    exact (tagPast u v e w (.head _) (.tail _ (.head _))
      (.tail _ (.tail _ (.tail _ (tagUp _ (.tail _ (.tail _ b))))))
      (.tail _ (.tail _ (.tail _ (more_mem _ (.tail _ (.tail _ m))))))).mono (by omega)

#print axioms leafSound
end FiniteTypes.Birth
