-- maxilism | CC BY 4.0 for original contributions
import Instances

/- A lexicographic comparison with a single numerical witness.
   Up to some k every forward comparison holds. If all reverse comparisons
   also hold up to k, k must cover the requested length. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered
open Lev BBZ.Free
variable {g h : Ctx} {M P d : Nat} {Γ : Hyps g}

def leN (x y : VN g) : Form g := .ar fun v => v x ≤ v y
def ltN (x y : VN g) : Form g := .ar fun v => v x < v y
def push (A : Form (n::g)) := A.ren (keepArg n n)
def upto (A : Form (n::g)) (k : VN g) := Form.all n ((ltN .z (.s k)).imp A)
def mark (A B : Form (n::g)) (j k : VN g) :=
  (upto A k).conj ((upto B k).imp (leN j k))
def race (A B : Form (n::g)) (j : VN g) :=
  Form.ex n (mark (push A) (push B) (.s j) .z)

theorem casesF (a : Form g) {c : Form g} (l : sz a + 1 ≤ M)
    (p : RPrv M P d (a::Γ) c) (q : RPrv M P d (a.neg::Γ) c) :
    RPrv M P (d+1) Γ c := by
  intro s z
  refine RTree.cut a (s.fit (by omega)) ((p (s.cons (by omega)) z).thin (Nat.le_refl _) ?_)
    ((q (s.cons (by simp only [sz]; omega)) z).thin (Nat.le_refl _) ?_) <;>
    intro b i <;> simp only [List.mem_cons] at * <;> grind only

theorem numCases (a b : Numeric g) {c : Form g} (tot : ∀ v, a v ∨ b v) (l : 1 ≤ M)
    (p : RPrv M P d (Form.ar a::Γ) c) (q : RPrv M P d (Form.ar b::Γ) c) :
    RPrv M P (d+2) Γ c := by
  refine casesF (.ar a) (by simp only [sz]; omega) (p.mono (by omega)) ?_
  refine casesF (.ar b) (by simp only [sz]; omega) (q.thin ?_) ?_
  · intro f e
    rcases List.mem_cons.mp e with rfl|e
    · exact .head _
    · exact .tail _ (.tail _ e)
  · intro s _
    exact (RTree.arithmetic fun v _ k =>
      (tot v).elim (k _ (.tail _ (.tail _ (.head _)))) (k _ (.tail _ (.head _)))).taller (Nat.zero_le _)

theorem raceRen (A B : Form (n::g)) (j : VN g) (ρ : Ren g h) :
    (race A B j).ren ρ = race (A.ren (lift n ρ)) (B.ren (lift n ρ)) (ρ j) := by
  have e (D : Form (n::g)) : (push D).ren (lift n (lift n ρ)) = push (D.ren (lift n ρ)) :=
    ren_two _ _ _ _ _ (by intro i v; cases v <;> rfl)
  simp only [race,mark,upto,Form.imp,Form.all,Form.ren,ltN,leN,e]
  rfl

theorem raceI (A B : Form (n::g)) (j k : VN g) (p : RPrv M P d Γ (upto A k))
    (q : RPrv M P d (upto B k::Γ) (leN j k)) : RPrv M P (d+4) Γ (race A B j) := by
  refine RPrv.exI k ?_
  have e (D : Form (n::g)) : (push D).ren (lift n (plug k)) = D := by
    unfold push
    rw [ren_ren]
    exact Form.ident _ _ (by intro i v; cases v <;> rfl)
  change RPrv M P (d+3) Γ ((mark (push A) (push B) (.s j) .z).ren (plug k))
  simp only [mark,upto,Form.imp,Form.all,Form.ren,ltN,leN,e]
  exact RPrv.andI (p.mono (by omega)) (RPrv.impI q)

theorem raceE (A B : Form (n::g)) (j : VN g) {c : Form g}
    (p : race A B j ∈ Γ)
    (q : RPrv M P d (upto (push A) .z :: (upto (push B) .z).imp (leN (.s j) .z) ::
      more n Γ) (c.up n)) : RPrv M P (d+2) Γ c := by
  refine RPrv.exE (a:=mark (push A) (push B) (.s j) .z) p ?_
  refine RPrv.andE (a:=upto (push A) .z) (b:=(upto (push B) .z).imp (leN (.s j) .z))
    (.head _) (q.thin ?_)
  intro f i
  rcases List.mem_cons.mp i with rfl|i
  · exact .head _
  rcases List.mem_cons.mp i with rfl|i
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.tail _ i))

theorem atIndex (A : Form (n::g)) (i k : VN g) (h : upto A k ∈ Γ)
    (l : RPrv M P d Γ (ltN i k)) : RPrv M P (d+3) Γ (A.atV i) := by
  refine RPrv.allE (a:=(ltN .z (.s k)).imp A) h i ?_
  exact RPrv.mp (a:=ltN i k) (.head _) (l.thin fun _ j => .tail _ j)

theorem uptoI (A : Form (n::g)) (k : VN g)
    (p : RPrv M P d (ltN .z (.s k)::more n Γ) A) : RPrv M P (d+4) Γ (upto A k) :=
  RPrv.allI (RPrv.impI p)

theorem shorten (A : Form (n::g)) (i k : VN g) (h : upto A k ∈ Γ) (l : leN i k ∈ Γ) :
    RPrv M P 7 Γ (upto A i) := by
  apply uptoI
  rw [← again A]
  apply atIndex (push A) .z (.s k) (.tail _ (more_mem n h))
  apply RPrv.arith
  intro v r
  exact Nat.lt_of_lt_of_le (r _ (.head _)) (r _ (.tail _ (more_mem n l)))

theorem cover (A B : Form (n::g)) (j k : VN g) (h : upto A k ∈ Γ) (l : leN j k ∈ Γ) :
    RPrv M P 4 Γ (race A B j) :=
  raceI A B j k (.hyp h) (.hyp (.tail _ l))

theorem noPositions (A B : Form (n::g)) (j : VN g) (z : zeroF j ∈ Γ) :
    RPrv M P 8 Γ (race A B j) := by
  refine raceI A B j j (uptoI A j ?_) (RPrv.arith fun _ _ => Nat.le_refl _)
  apply RPrv.arithF
  intro v r
  have a : v .z < v (.s j) := r _ (.head _)
  have b : v (.s j) = 0 := r _ (.tail _ (more_mem n z))
  omega

theorem extendUpto (A : Form (n::g)) (k j m : VN g) (l : 1 ≤ M)
    (a : upto A k ∈ Γ) (e : leN j k ∈ Γ) (s : succF j m ∈ Γ) (b : A.atV j ∈ Γ) :
    RPrv M P 10 Γ (upto A m) := by
  apply uptoI
  refine numCases (fun v => v .z < v (.s j)) (fun v => v (.s j) ≤ v .z)
    (by intro v; omega) l ?_ ?_
  · rw [← again A]
    refine atIndex (push A) .z (.s k) (.tail _ (.tail _ (more_mem n a))) ?_
    exact RPrv.arith fun _ h =>
      Nat.lt_of_lt_of_le (h _ (.head _)) (h _ (.tail _ (.tail _ (more_mem n e))))
  · refine RPrv.have' (eqF (.s j) .z) (Nat.zero_le _) ?_ ?_
    · apply RPrv.arith
      intro v h
      have u : v (.s j) ≤ v .z := h _ (.head _)
      have w : v .z < v (.s m) := h _ (.tail _ (.head _))
      have t : v (.s m) = v (.s j)+1 := h _ (.tail _ (.tail _ (more_mem n s)))
      omega
    · rw [← again A]
      refine RPrv.replace (push A) (.s j) .z (.head _) ?_
      unfold push keepArg
      rw [lift_at]
      exact .tail _ (.tail _ (.tail _ (more_mem n b)))

theorem uptoSize (A : Form (n::g)) (j : VN g) :
    sz (upto A j) ≤ sz A + 6 := by
  simp only [upto,ltN,sz_all,sz_imp,sz,typeSlot]; omega

theorem raceSize (A B : Form (n::g)) (j : VN g) :
    sz (race A B j) ≤ max (sz A) (sz B) + 10 := by
  simp only [race,mark,push,upto,ltN,leN,sz_all,sz_imp,sz,sz_ren,typeSlot]; omega

theorem longer (A B : Form (n::g)) (k j m : VN g) (l : max (sz A) (sz B)+10 ≤ M)
    (a : upto A k ∈ Γ) (u : (upto B k).imp (leN j k) ∈ Γ) (s : succF j m ∈ Γ)
    (step : (race B A j).imp (A.atV j) ∈ Γ) :
    RPrv M P 19 Γ (race A B m) := by
  refine casesF (upto B k) (by have := uptoSize B k; omega) ?_ ?_
  · refine RPrv.impE (.tail _ u) (.hyp (.head _)) ?_
    refine RPrv.impE (.tail _ (.tail _ step)) ?_ ?_
    · exact (cover B A j k (.tail _ (.head _)) (.head _)).mono (by decide)
    refine raceI A B m m ?_ (RPrv.arith fun _ _ => Nat.le_refl _)
    exact extendUpto A k j m (by omega) (.tail _ (.tail _ (.tail _ a)))
      (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ s))) (.head _)
  · refine raceI A B m k (.hyp (.tail _ a)) ?_
    exact RPrv.negE (.tail _ (.head _)) (.hyp (.head _))

theorem raceStep (A B : Form (n::g)) (j m : VN g) (l : max (sz A) (sz B)+10 ≤ M)
    (s : succF j m ∈ Γ) (h : race A B j ∈ Γ) (step : (race B A j).imp (A.atV j) ∈ Γ) :
    RPrv M P 21 Γ (race A B m) := by
  refine raceE A B j h ?_
  unfold Form.up
  rw [raceRen]
  refine longer (push A) (push B) .z (.s j) (.s m) ?_ (.head _) (.tail _ (.head _))
    (.tail _ (.tail _ (more_mem n s))) ?_
  · simpa only [push,sz_ren] using l
  · have e := more_mem n step
    change ((race B A j).up n).imp ((A.atV j).up n) ∈ more n Γ at e
    rw [← lift_at] at e
    unfold Form.up at e
    rw [raceRen] at e
    exact .tail _ (.tail _ e)

#print axioms raceStep
end FiniteTypes.Ordered
