-- maxilism | CC BY 4.0 for original contributions
import Subst

/- Eliminate the first failure of comprehension on an ordered domain.
   One high positive parameter is bound in the collecting formula. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered
open Lev BBZ.Free
variable {g h l : Ctx} {k i : Lev} {M P d : Nat} {Γ : Hyps h}

def line (a : Form (k::pwr i::g)) (ρ : Ren g h) (p : V h (pwr i)) (x : V h k) :=
  a.ren (put (put ρ p) x)

def cutAt (f : Form (pwr i::g)) (a : Form (k::pwr i::g)) : Form (k::g) :=
  .ex (pwr i) ((f.ren (lift (pwr i) (wk k))).conj
    (line a (thenR (wk k) (wk (pwr i))) .z (.s .z)))

def only (f : Form (pwr i::g)) : Form (pwr i::g) :=
  .all (pwr i) ((f.ren (lift (pwr i) (wk (pwr i)))).imp (same .z (.s .z)))

def hasSet (b : Form (k::g)) := Form.ex (pwr k) (setDef b)

theorem lineRen (a : Form (k::pwr i::g)) (ρ : Ren g h)
    (p : V h (pwr i)) (x : V h k) (σ : Ren h l) :
    (line a ρ p x).ren σ = line a (thenR ρ σ) (σ p) (σ x) := by
  unfold line
  rw [ren_ren]
  apply ren_ext
  intro j v
  cases v with
  | z => rfl
  | s v => cases v <;> rfl

theorem cutRen (f : Form (pwr i::g)) (a : Form (k::pwr i::g))
    (ρ : Ren g h) (x : V h k) :
    (cutAt f a).ren (put ρ x) =
      .ex (pwr i) ((f.ren (lift (pwr i) ρ)).conj
        (line a (thenR ρ (wk (pwr i))) .z (.s x))) := by
  unfold cutAt
  simp only [Form.ren, lineRen, ren_ren]
  congr 2
  exact ren_ext _ _ _ (by intro j v; cases v <;> rfl)

theorem onlyRen (f : Form (pwr i::g)) (ρ : Ren g h) (p : V h (pwr i)) :
    (only f).ren (put ρ p) =
      .all (pwr i) ((f.ren (lift (pwr i) ρ)).imp (same .z (.s p))) := by
  have e : (f.ren (lift (pwr i) (wk (pwr i)))).ren (lift (pwr i) (put ρ p)) =
      f.ren (lift (pwr i) ρ) := by
    rw [ren_ren]
    exact ren_ext _ _ _ (by intro j v; cases v <;> rfl)
  change Form.all (pwr i) (((f.ren (lift (pwr i) (wk (pwr i)))).ren
    (lift (pwr i) (put ρ p))).imp (same .z (.s p))) = _
  rw [e]

theorem takePoint (f : Form (pwr i::g)) (a : Form (k::pwr i::g))
    (ρ : Ren g h) (x : V h k) (p : V h (pwr i))
    (fp : f.ren (put ρ p) ∈ Γ) (ap : line a ρ p x ∈ Γ) :
    RPrv M P 2 Γ ((cutAt f a).ren (put ρ x)) := by
  rw [cutRen]
  apply RPrv.exI p
  apply RPrv.andI
  · apply RPrv.hyp
    change (f.ren (lift (pwr i) ρ)).atV p ∈ Γ
    unfold Form.atV
    rw [ren_ren,ren_ext f _ (put ρ p) (by intro j v; cases v <;> rfl)]
    exact fp
  · apply RPrv.hyp
    change (line a (thenR ρ (wk (pwr i))) .z (.s x)).ren (plug p) ∈ Γ
    rw [lineRen]
    exact ap

theorem givePoint (f : Form (pwr i::g)) (a : Form (k::pwr i::g))
    (ρ : Ren g h) (x : V h k) (p : V h (pwr i))
    (un : (only f).ren (put ρ p) ∈ Γ) (e : (cutAt f a).ren (put ρ x) ∈ Γ)
    (l : typeSlot i + 7 ≤ M) :
    RPrv M P (2*dep a+21) Γ (line a ρ p x) := by
  rw [cutRen] at e
  rw [onlyRen] at un
  refine RPrv.exE e ?_
  unfold Form.up
  rw [lineRen]
  refine RPrv.andE (.head _) ?_
  refine RPrv.allE (.tail _ (.tail _ (.tail _ (more_mem (pwr i) un)))) .z ?_
  let b := (f.ren (lift (pwr i) ρ)).imp (same .z (.s p))
  change RPrv _ _ _ ((b.ren (keepArg (pwr i) (pwr i))).atV .z :: _) _
  rw [again b]
  refine RPrv.impE (.head _) (.hyp (.tail _ (.head _))) ?_
  exact RPrv.swapParameter a (thenR ρ (wk (pwr i))) (.s x) .z (.s p)
      (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) l


theorem fetch (f : Form (pwr i::g)) (a : Form (k::pwr i::g))
    (ρ : Ren g h) (x : V h k) (p : V h (pwr i)) (y : V h (pwr k))
    (defn : IsSet y ((cutAt f a).ren (lift k ρ)) ∈ Γ)
    (t : Form.mem y x ∈ Γ) (un : (only f).ren (put ρ p) ∈ Γ)
    (l : typeSlot i + 7 ≤ M) :
    RPrv M P (2*dep a+22) Γ (line a ρ p x) := by
  have t1 : RPrv M P 4 Γ ((cutAt f a).ren (put ρ x)) := by
    have u := RPrv.setE (M:=M) (P:=P) (d:=0) defn x (.hyp t)
    unfold Form.atV at u
    rw [ren_ren, ren_ext (cutAt f a) _ (put ρ x) (by intro j v; cases v <;> rfl)] at u
    exact u
  intro s z
  have w := s.all _ defn
  rw [sz_IsSet, sz_ren] at w
  refine RPrv.have' (M:=M) (P:=P) ((cutAt f a).ren (put ρ x))
    (by rw [sz_ren]; omega) (t1.mono (by omega)) ?_ s z
  exact givePoint f a ρ x p (.tail _ un) (.head _) l

theorem storePoint (f : Form (pwr i::g)) (a : Form (k::pwr i::g))
    (ρ : Ren g h) (x : V h k) (p : V h (pwr i)) (y : V h (pwr k))
    (defn : IsSet y ((cutAt f a).ren (lift k ρ)) ∈ Γ)
    (t : line a ρ p x ∈ Γ) (fp : f.ren (put ρ p) ∈ Γ) :
    RPrv M P 6 Γ (.mem y x) := by
  refine RPrv.setI defn x ?_
  unfold Form.atV
  rw [ren_ren, ren_ext (cutAt f a) _ (put ρ x) (by intro j v; cases v <;> rfl)]
  exact takePoint f a ρ x p fp t

theorem upEval (f : Form (pwr i::g)) (ρ : Ren g h) (p : V h (pwr i)) (t : Lev) :
    (f.ren (put ρ p)).up t = f.ren (put (thenR ρ (wk t)) (.s p)) := by
  unfold Form.up
  rw [ren_ren]
  exact ren_ext _ _ _ (by intro j v; cases v <;> rfl)

theorem hasSetRen (a : Form (k::g)) (ρ : Ren g h) :
    (hasSet a).ren ρ = hasSet (a.ren (lift k ρ)) := by
  have eq : (a.ren (keepArg k (pwr k))).ren (lift k (lift (pwr k) ρ)) =
      (a.ren (lift k ρ)).ren (keepArg k (pwr k)) :=
    ren_two _ _ _ _ _ (by intro j v; cases v <;> rfl)
  change Form.ex (pwr k) (IsSet .z ((a.ren (keepArg k (pwr k))).ren (lift k (lift (pwr k) ρ)))) = _
  rw [eq]
  rfl

private theorem useSet (b : Form (k::g)) (ρ : Ren g h) {c : Form h}
    (src : high g ≤ typeSlot k ∨ (hasSet b).ren ρ ∈ Γ)
    (w : max (typeSlot k) (sz b) + 7 ≤ M)
    (r : RPrv M P d (setDef (b.ren (lift k ρ))::more (pwr k) Γ) (c.up (pwr k))) :
    RPrv M P (d+1) Γ c := by
  rcases src with lo|e
  · exact RPrv.collectI _ ⟨g,b,ρ,lo,rfl⟩ (by rw [sz_ren]; exact w) r
  · rw [hasSetRen] at e
    exact RPrv.exE e r

private theorem realizeWith (f : Form (pwr i::g)) (a : Form (k::pwr i::g))
    (ρ : Ren g h) (p : V h (pwr i))
    (fp : f.ren (put ρ p) ∈ Γ) (un : (only f).ren (put ρ p) ∈ Γ)
    (src : high g ≤ typeSlot k ∨ (hasSet (cutAt f a)).ren ρ ∈ Γ)
    (l : typeSlot i + 7 ≤ M) (w : max (typeSlot k) (sz (cutAt f a)) + 7 ≤ M) :
    RPrv M P (2*dep a+29) Γ (hasSet (a.ren (lift k (put ρ p)))) := by
  refine useSet _ ρ src w ?_
  refine RPrv.exHere (b:=setDef _) ?_
  apply RPrv.allI
  let τ : Ren g (k::pwr k::h) := thenR (thenR ρ (wk (pwr k))) (wk k)
  have h₁ : ((a.ren (lift k (put ρ p))).ren (keepArg k (pwr k))) =
      line a τ (.s (.s p)) .z := by
    rw [ren_ren]
    apply ren_ext
    intro j v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  have h₂ : (setDef ((cutAt f a).ren (lift k ρ))).up k =
      IsSet (.s .z) ((cutAt f a).ren (lift k τ)) := by
    change IsSet _ ((((cutAt f a).ren (lift k ρ)).ren
      (keepArg k (pwr k))).ren (lift k (wk k))) = _
    rw [ren_ren,ren_ren]
    congr 1
    apply ren_ext
    intro j v
    cases v <;> rfl
  have un' := more_mem k (more_mem (pwr k) un)
  have fp' := more_mem k (more_mem (pwr k) fp)
  rw [upEval, upEval] at un' fp'
  change RPrv M P _ _ ((Form.mem (.s .z) .z).iffF
     ((a.ren (lift k (put ρ p))).ren (keepArg k (pwr k))))
  rw [h₁]
  simp only [more, List.map_cons, h₂]
  refine RPrv.iffI ?_ ?_
  · exact fetch f a τ .z (.s (.s p)) (.s .z) (.tail _ (.head _)) (.head _)
      (.tail _ (.tail _ un')) l
  · exact (storePoint f a τ .z (.s (.s p)) (.s .z) (.tail _ (.head _)) (.head _)
      (.tail _ (.tail _ fp'))).mono (by omega)


theorem realize (f : Form (pwr i::g)) (a : Form (k::pwr i::g))
    (ρ : Ren g h) (p : V h (pwr i))
    (fp : f.ren (put ρ p) ∈ Γ) (un : (only f).ren (put ρ p) ∈ Γ)
    (lo : high g ≤ typeSlot k)
    (l : typeSlot i + 7 ≤ M) (w : max (typeSlot k) (sz (cutAt f a)) + 7 ≤ M) :
    RPrv M P (2*dep a+29) Γ (hasSet (a.ren (lift k (put ρ p)))) :=
  realizeWith f a ρ p fp un (.inl lo) l w

theorem realizeFrom (f : Form (pwr i::g)) (a : Form (k::pwr i::g))
    (ρ : Ren g h) (p : V h (pwr i))
    (fp : f.ren (put ρ p) ∈ Γ) (un : (only f).ren (put ρ p) ∈ Γ)
    (c : (hasSet (cutAt f a)).ren ρ ∈ Γ)
    (l : typeSlot i + 7 ≤ M) (w : max (typeSlot k) (sz (cutAt f a)) + 7 ≤ M) :
    RPrv M P (2*dep a+29) Γ (hasSet (a.ren (lift k (put ρ p)))) :=
  realizeWith f a ρ p fp un (.inr c) l w

/-- If a failure occurs, the selector picks a unique failure. -/
def selection (A f : Form (pwr i::g)) (a : Form (k::pwr i::g)) : Form g :=
  (.ex (pwr i) (A.conj (hasSet a).neg) : Form g).imp
    (.ex (pwr i) (f.conj ((only f).conj (hasSet a).neg)))

def total (A : Form (pwr i::g)) (a : Form (k::pwr i::g)) : Form g :=
  .all (pwr i) (A.imp (hasSet a))

def span (A f : Form (pwr i::g)) (a : Form (k::pwr i::g)) :=
  max (max (typeSlot i) (typeSlot k)) (max (max (sz A) (sz f)) (sz a))

theorem cost (A f : Form (pwr i::g)) (a : Form (k::pwr i::g)) :
    sz (selection A f a) ≤ span A f a + 24 ∧
    sz (total A a) ≤ span A f a + 24 ∧
    sz (cutAt f a) ≤ span A f a + 2 ∧
    sz (hasSet a) ≤ span A f a + 8 := by
  let m := span A f a
  have bounds : typeSlot i ≤ m ∧ typeSlot k ≤ m ∧ sz A ≤ m ∧ sz f ≤ m ∧ sz a ≤ m := by
    unfold m span; omega
  have h₁ : sz (hasSet a) ≤ m + 8 := by
    simp only [hasSet, sz, sz_setDef, typeSlot]; omega
  have h₂ : sz (only f) ≤ m + 13 := by
    simp only [only, sz_all, sz_imp, sz_same, sz_ren, typeSlot]; omega
  refine ⟨?_, ?_, ?_, h₁⟩
  · change _ ≤ m + 24
    simp only [selection, sz_imp, sz, typeSlot]

    omega
  · change _ ≤ m + 24
    simp only [total, sz_all, sz_imp, typeSlot]; omega
  · change _ ≤ m + 2
    simp only [cutAt, line, sz, sz_ren, typeSlot]; omega

theorem putWk {t : Lev} :
    @keepArg g t t = @put g (t::t::g) t (thenR (wk t) (wk t)) .z := by
  funext j v
  cases v <;> rfl

private theorem solveWith {Γ : Hyps g} (A f : Form (pwr i::g)) (a : Form (k::pwr i::g))
    (src : high g ≤ typeSlot k ∨ hasSet (cutAt f a) ∈ Γ)
    (w : span A f a + 24 ≤ M)
    (sel : RPrv M P d Γ (selection A f a)) :
    RPrv M P (max d (2*dep a+38)+1) Γ (total A a) := by
  obtain ⟨cs,_,cc,ch⟩ := cost A f a
  refine RPrv.have' (selection A f a) (by omega) (sel.mono (Nat.le_max_left _ _)) ?_
  refine RPrv.mono (d:=2*dep a+38) ?_ (Nat.le_max_right _ _)
  apply RPrv.allI
  apply RPrv.impI
  refine RPrv.contra ?_ (by omega)
  have s : typeSlot i + 7 ≤ M := by unfold span at w; omega
  have c : max (typeSlot k) (sz (cutAt f a))+7 ≤ M := by unfold span at w cc; omega
  let b := (Form.ex (pwr i) (A.conj (hasSet a).neg))
  let u := f.conj ((only f).conj (hasSet a).neg)
  refine RPrv.impE (a:=b.up (pwr i)) (b:=(Form.ex (pwr i) u).up (pwr i))
    (.tail _ (.tail _ (more_mem (pwr i) (a:=selection A f a) (.head _)))) ?_ ?_
  · exact (RPrv.exHere (RPrv.andI (RPrv.hyp (.tail _ (.head _)))
      (RPrv.hyp (.head _))) (d:=0+1)).mono (by omega)
  · refine RPrv.exE (a:=u.ren (keepArg (pwr i) (pwr i))) (.head _) ?_
    refine RPrv.andE (a:=f.ren (keepArg (pwr i) (pwr i)))
      (b:=((only f).conj (hasSet a).neg).ren (keepArg (pwr i) (pwr i))) (.head _) ?_
    refine RPrv.andE (a:=(only f).ren (keepArg (pwr i) (pwr i)))
      (b:=(hasSet a).neg.ren (keepArg (pwr i) (pwr i))) (.tail _ (.head _)) ?_
    refine RPrv.negE (a:=(hasSet a).ren (keepArg (pwr i) (pwr i))) (.tail _ (.head _)) ?_
    rw [hasSetRen, putWk]
    refine realizeWith f a (thenR (wk (pwr i)) (wk (pwr i))) .z
      (.tail _ (.tail _ (.head _))) (.head _) ?_ s c
    rcases src with lo|e
    · exact .inl lo
    · have v := more_mem (pwr i) (more_mem (pwr i) e)
      unfold Form.up at v
      rw [ren_ren] at v
      exact .inr (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ (.tail _ v)))))))))

theorem solve {Γ : Hyps g} (A f : Form (pwr i::g)) (a : Form (k::pwr i::g))
    (lo : high g ≤ typeSlot k)
    (w : span A f a + 24 ≤ M)
    (sel : RPrv M P d Γ (selection A f a)) :
    RPrv M P (max d (2*dep a+38)+1) Γ (total A a) :=
  solveWith A f a (.inl lo) w sel

/-- A previously constructed set can supply the selected fibre even
    when its parameters are too high for direct collection. -/
theorem solveFrom {Γ : Hyps g} (A f : Form (pwr i::g)) (a : Form (k::pwr i::g))
    (c : hasSet (cutAt f a) ∈ Γ)
    (w : span A f a + 24 ≤ M)
    (sel : RPrv M P d Γ (selection A f a)) :
    RPrv M P (max d (2*dep a+38)+1) Γ (total A a) :=
  solveWith A f a (.inr c) w sel

#print axioms solve
#print axioms solveFrom
end FiniteTypes.Ordered
