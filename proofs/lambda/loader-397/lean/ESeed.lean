-- maxilism | CC BY 4.0 for original contributions
import EData

/- Seed a positive sort by its empty set. The only test on the view
   asks whether that label has already been emitted. Emptiness also
   discharges every safety obligation for an output of this action. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
open Ordered.High (raiseSlot)
variable {g h : Ctx} {i j t : Lev} {K M P : Nat} {Γ : Hyps g}

def empty (x : V g (pwr i)) := Form.all i (Form.mem (.s x) .z).neg

theorem emptyRen (x : V g (pwr i)) (ρ : Ren g h) : (empty x).ren ρ = empty (ρ x) := rfl

theorem emptySize (x : V g (pwr i)) : sz (empty x) ≤ typeSlot i + 5 := by
  simp only [empty,sz_all,sz]; omega

private theorem emptyUp {x : V g (pwr i)} (s : Lev) (a : empty x ∈ Γ) :
    empty (.s x) ∈ more s Γ := more_mem s a

private theorem emptyEq {x y : V g (pwr i)} (a : empty x ∈ Γ) (b : empty y ∈ Γ) :
    RPrv M P 7 Γ (Eqv x y) := by
  refine RPrv.allI (RPrv.iffI ?_ ?_)
  · exact RPrv.allE (.tail _ (emptyUp i a)) .z (RPrv.negE (.head _) (.hyp (.tail _ (.head _))))
  · exact RPrv.allE (.tail _ (emptyUp i b)) .z (RPrv.negE (.head _) (.hyp (.tail _ (.head _))))

private theorem emptyExists (i : Lev) (w : typeSlot i + 7 ≤ M) :
    RPrv M P 12 Γ (.ex (pwr i) (empty .z)) := by
  let a : Form (i::g) := .ar fun _ => False
  have l : Low (typeSlot i) a := ⟨[], .ar fun _ => False, High.nilR, Nat.zero_le _, rfl⟩
  refine RPrv.collectI a l (by simp only [a,sz]; omega) (RPrv.exHere ?_)
  refine RPrv.allI (RPrv.negI ?_)
  let b : Form (i::i::pwr i::g) := .ar fun _ => False
  refine RPrv.have' (b.atV .z) (by rw [sz_atV]; exact Nat.zero_le _)
    (RPrv.setE (S:=.s .z) (a:=b) (.tail _ (.head _)) .z (.hyp (.head _))) ?_
  exact RPrv.arithF fun _ r => r _ (.head _)

def seed (u : Le (pwr i) t) : Act t where
  run S z := (S.has z).neg.conj (.ex (pwr i) ((tag u (.s z) .z).conj (empty .z)))
  ren S z ρ := by simp only [Form.ren,View.hasRen,tagRen,emptyRen]; rfl
  size := 10*typeSlot t+200
  bound S z := by
    have := S.hasSize z
    have := tagSize u (.s z) .z
    have := raiseSlot u
    simp only [empty,sz_all,sz,typeSlot] at *; omega

theorem seedRun (u : Le (pwr i) t) (S : View t g) (z : V g (cell t)) :
    (seed u).run S z = (S.has z).neg.conj (.ex (pwr i) ((tag u (.s z) .z).conj (empty .z))) := rfl

theorem seedSize (u : Le (pwr i) t) : (seed u).size = 10*typeSlot t+200 := rfl

variable {u : Le (pwr i) t} {S T : View t g} {z r : V g (cell t)}

private theorem seedUnique (w : 10*typeSlot t+1000 ≤ M)
    (a : (seed u).run S z ∈ Γ) (b : (seed u).run S r ∈ Γ) :
    RPrv M P (200*typeSlot t+2000) Γ (Eqv z r) := by
  rw [seedRun] at a b
  refine RPrv.andE a (RPrv.andE (.tail _ (.tail _ b)) ?_)
  refine RPrv.exE (.tail _ (.tail _ (.tail _ (.head _)))) (RPrv.andE (.head _) ?_)
  refine RPrv.exE (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (RPrv.andE (.head _) ?_)
  rw [Eqv_up,Eqv_up]
  let x : V (pwr i::pwr i::g) (pwr i) := .s .z
  have t' := raiseSlot u
  refine RPrv.have' (Eqv x .z) (by have := sz_Eqv x .z; omega) ?_ ?_
  · exact (emptyEq (.tail _ (.tail _ (.tail _ (emptyUp _ (.tail _ (.head _))))))
      (.tail _ (.head _))).mono (by omega)
  · simp only [more,List.map_cons,Form.up,Form.ren,tagRen,emptyRen]
    refine RPrv.mono (d:=100*typeSlot t+500) ?_ (by omega)
    exact tagUniqueEq u (x:=x) (x':=.z) (by omega) (by inn) (by inn) (.head _)

private theorem seedStable (u : Le (pwr i) t) (w : 10*typeSlot t+1000 ≤ M)
    (z : V g (cell t)) (h : works S T ∈ Γ) :
    RPrv M P 10 Γ (((seed u).run S z).iffF ((seed u).run T z)) := by
  rw [seedRun,seedRun]
  have := S.hasSize z; have := T.hasSize z
  refine RPrv.have' _ (by rw [sz_iff]; omega) ((worksAt S T z h).mono (by decide)) (RPrv.iffI ?_ ?_)
  · refine RPrv.andE (.head _) (RPrv.andI (RPrv.negI ?_) (.hyp (.tail _ (.head _))))
    exact RPrv.negE (.tail _ (.head _))
      (RPrv.iff2 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.hyp (.head _)))
  · refine RPrv.andE (.head _) (RPrv.andI (RPrv.negI ?_) (.hyp (.tail _ (.head _))))
    exact RPrv.negE (.tail _ (.head _))
      (RPrv.iff1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.hyp (.head _)))

private theorem impossibleMember {c : Form g} {x : V g (pwr i)}
    {X : V g (pwr (pwr j))} {y : V g (pwr j)} {v : Le (pwr (pwr j)) t}
    (w : 10*typeSlot t+1000 ≤ M) (a : tag u z x ∈ Γ) (e : empty x ∈ Γ)
    (b : tag v z X ∈ Γ) (m : Form.mem X y ∈ Γ) : RPrv M P (100*typeSlot t+501) Γ c := by
  by_cases h : i = pwr j
  · subst i
    rw [levelEq u v] at a
    have := raiseSlot v
    refine RPrv.have' (Eqv X x) (by have := sz_Eqv X x; omega) (tagInj v (by omega) b a) ?_
    refine RPrv.allE (.tail _ e) y (RPrv.negE (.head _) ?_)
    exact RPrv.setE (S:=X) (a:=.mem (.s x) .z) (.tail _ (.head _)) y (.hyp (.tail _ (.tail _ m)))
  · exact (tagSort u v (fun e => h (Lev.pwr.inj e)) (by omega) a b).mono (by omega)

private theorem seedSafe (u : Le (pwr i) t) (w : 10*typeSlot t+1000 ≤ M) :
    Safe (seed u).prior K M P (200*typeSlot t+2000) := by
  intro g Γ B j v _ X y z _ _ p b m
  rw [Act.priorAt,seedRun] at p
  refine RPrv.andE p (RPrv.exE (.tail _ (.head _)) (RPrv.andE (.head _) ?_))
  exact (impossibleMember w (.head _) (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (tagUp _ (.tail _ (.tail _ b))))))
    (.tail _ (.tail _ (.tail _ (more_mem _ (.tail _ (.tail _ m))))))).mono (by omega)

theorem seedLocal (u : Le (pwr i) t) (w : 10*typeSlot t+1000 ≤ M) :
    Local (seed u) K M P (200*typeSlot t+2000) := by
  constructor
  · intro g Γ S x y _ a b
    exact seedUnique w a b
  · intro g Γ S T x _ _ h
    exact (seedStable u w x h).mono (by omega)
  · intro g Γ S x _ p
    rw [seedRun] at p
    exact RPrv.andE p (.hyp (.head _))
  · exact seedSafe u w

/- A whole book on which the seed action cannot fire must already
   contain the tagged empty set. Joining identifies that label with
   a member of the closed union, hence a point of the pulled domain. -/
variable {R : Rule (cell t)} {B : V g (book (cell t))} {x : V g (pwr i)}

private theorem seedMember (w : scale R+1000 ≤ M) (j : joined R B ∈ Γ)
    (n : (fires (seed u) (whole B)).neg ∈ Γ) (a : tag u z x ∈ Γ) (e : empty x ∈ Γ) :
    RPrv M P 14 Γ (member R z) := by
  have := memberSize R z
  have := ptSize B z
  unfold scale at w
  have b : typeSlot (cell t) ≤ cost R := Nat.le_max_left _ _
  refine RPrv.have' _ (by rw [sz_iff]; omega) ((joinPt j z).mono (by decide))
    (RPrv.iff1 (.head _) ?_)
  refine RPrv.contra (RPrv.negE (.tail _ (.tail _ n)) (RPrv.exI z ?_)) (by omega)
  rw [firesAt,seedRun]
  refine RPrv.andI (.hyp (.head _)) (RPrv.exI x ?_)
  simp only [Form.atV,Form.ren,tagRen,emptyRen]
  exact .andI (.hyp (.tail _ (.tail _ a))) (.hyp (.tail _ (.tail _ e)))

private theorem seedField (w : scale R+1000 ≤ M) (j : joined R B ∈ Γ)
    (n : (fires (seed u) (whole B)).neg ∈ Γ) (e : empty x ∈ Γ) :
    RPrv M P (100*typeSlot t+510) Γ (field R u x) := by
  have s := tagSize u (.z : V (cell t::g) (cell t)) (.s x)
  have r := more_mem (cell t) j
  have q := more_mem (cell t) n
  rw [Form.up,joinedRen] at r
  rw [Form.up,Form.ren,firesRen] at q
  refine RPrv.have' (.ex (cell t) (tag u .z (.s x)))
    (by simp only [sz,cell,typeSlot,scale] at s w ⊢; omega)
    ((tagExists u x (by unfold scale at w; omega)).mono (by omega))
    (RPrv.exE (.head _) (RPrv.exHere (RPrv.andI (.hyp (.head _)) ?_)))
  exact (seedMember w (.tail _ (.tail _ r)) (.tail _ (.tail _ q)) (.head _)
    (.tail _ (.tail _ (emptyUp _ e)))).mono (by omega)

theorem seedFill (u : Le (pwr i) t) (w : scale R+1000 ≤ M) (j : joined R B ∈ Γ)
    (n : (fires (seed u) (whole B)).neg ∈ Γ) :
    RPrv M P (200*typeSlot t+2000) Γ (High.inhabited (domain R u)) := by
  have s := emptySize (.z : V (pwr i::g) (pwr i))
  have b := raiseSlot u
  simp only [typeSlot] at b
  have r := more_mem (pwr i) j
  have q := more_mem (pwr i) n
  rw [Form.up,joinedRen] at r
  rw [Form.up,Form.ren,firesRen] at q
  refine RPrv.have' (.ex (pwr i) (empty .z))
    (by simp only [sz,typeSlot,scale] at w ⊢; omega)
    ((emptyExists i (by unfold scale at w; omega)).mono (by omega))
    (RPrv.exE (.head _) (RPrv.exHere ?_))
  rw [domainAt]
  exact (seedField w (.tail _ (.tail _ r)) (.tail _ (.tail _ q)) (.head _)).mono (by omega)

#print axioms seedLocal
#print axioms seedFill
end FiniteTypes.Birth
