-- maxilism | CC BY 4.0 for original contributions
import HighLengthMin
import HighPoint

/- A word that wins among words of its own length satisfies the
   conditional comparison at every length. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g} {Δ : Hyps h}

theorem wordsAt (S : Form [t]) (m : VN g) (ρ : Ren g h) (p : V h (word t)) :
    (words S m).ren (put ρ p) = graph S p (ρ m) := by
  simp only [words,graphRen]; rfl

theorem graphReplace (S : Form [t]) (p : V g (word t)) (m k : VN g)
    (e : eqF m k ∈ Γ) (a : graph S p m ∈ Γ) : RPrv M P 1 Γ (graph S p k) := by
  rw [← lengthsAt] at a ⊢
  exact RPrv.replace _ m k e a

theorem pointReplace (S : Form [t]) (T : Form [t,t]) (p q : V g (word t)) (m k : VN g)
    (e : eqF m k ∈ Γ) (a : point S T m p q ∈ Γ) : RPrv M P 1 Γ (point S T k p q) := by
  let X := point S T (.z : VN (n::g)) (.s p) (.s q)
  have r (j : VN g) : X.atV j = point S T j p q := by
    simp only [X,Form.atV,pointRen]; rfl
  rw [← r m] at a
  rw [← r k]
  exact RPrv.replace X m k e a

theorem winAt (S : Form [t]) (T : Form [t,t]) (F : Form (word t::g)) (m : VN g)
    (ρ : Ren g h) (p q : V h (word t)) (k : VN h)
    (w : max (scale S T) (sz F)+90 ≤ M)
    (a : (first ((words S m).conj F) (compareWords S T m m)).ren (put ρ p) ∈ Δ)
    (b : F.ren (put ρ q) ∈ Δ) (c : graph S p (ρ m) ∈ Δ)
    (e : graph S p k ∈ Δ) (f : graph S q k ∈ Δ) :
    RPrv M P (100*typeSlot t+365) Δ (point S T k p q) := by
  let B := (words S m).conj F
  have i := pointSize S T (ρ m) p q
  have h₁ := wordsSize S T m
  have l : limit S ≤ scale S T := Nat.le_max_left _ _
  refine RPrv.have' (eqF (ρ m) k) (Nat.zero_le _) ((uniqueLength (by omega) c e).mono (by omega)) ?_
  refine RPrv.have' (eqF k (ρ m)) (Nat.zero_le _) (.arith fun _ u => Eq.symm (u _ (.head _))) ?_
  refine RPrv.have' (B.ren (put ρ q)) ?_ ?_ ?_
  · simp only [B,sz_ren,sz]; omega
  · unfold B
    simp only [Form.ren,wordsAt]
    exact RPrv.andI ((graphReplace S q k (ρ m) (.head _) (.tail _ (.tail _ f))).mono (by omega))
      (.hyp (.tail _ (.tail _ b)))
  refine RPrv.have' _ (Nat.le_trans i (by omega)) ?_ ?_
  · rw [← pointAt S T m ρ p q]
    exact (win B _ _ _ _ (.tail _ (.tail _ (.tail _ a))) (.head _)).mono (by omega)
  · exact (pointReplace S T p q (ρ m) k (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)).mono (by omega)

theorem sliceWin (S : Form [t]) (T : Form [t,t]) (F : Form (word t::g)) (m : VN g)
    (ρ : Ren g h) (p : V h (word t))
    (w : max (scale S T) (sz F)+90 ≤ M)
    (a : (first ((words S m).conj F) (compareWords S T m m)).ren (put ρ p) ∈ Δ) :
    RPrv M P (100*typeSlot t+378) Δ ((first F (onSlice S T)).ren (put ρ p)) := by
  let k := word t
  let B := (words S m).conj F
  let L := compareWords S T m m
  refine RPrv.andE (a:=B.ren (put ρ p)) (b:=(Form.all k (beats B L)).ren (put ρ p)) a ?_
  refine RPrv.andE (a:=(words S m).ren (put ρ p)) (b:=F.ren (put ρ p)) (.head _) ?_
  rw [wordsAt]
  refine enterFirst F _ _ _ (.hyp (.tail _ (.head _))) ?_
  rw [onSliceAt]
  apply RPrv.allI
  apply RPrv.impI
  apply RPrv.impI
  refine winAt S T F m (above n (above k ρ)) (.s (.s p)) (.s .z) .z w ?_ ?_ ?_
    (.tail _ (.head _)) (.head _)
  · exact .tail _ (.tail _ (up₁ n (.tail _ (up₁ k (.tail _ (.tail _ (.tail _ (.tail _ a))))))))
  · exact .tail _ (.tail _ (up₁ n (.head _)))
  · exact .tail _ (.tail _ (graphUp n (.tail _ (graphUp k (.head _)))))

def eligible (S : Form [t]) (F : Form (word t::g)) :=
  first ((anyWords S).conj F) (shorter S)

def atLength (S : Form [t]) (X : Form (word t::g)) : Form (n::g) :=
  .ex (word t) ((words S .z).conj (X.ren (keepArg (word t) n)))

theorem chooseLength (S : Form [t]) (F : Form (word t::g))
    (e : Form.ex (word t) (eligible S F) ∈ Γ) :
    RPrv M P 8 Γ (.ex n (atLength S (eligible S F))) := by
  let k := word t
  let B := (anyWords S).conj F
  let X := eligible S F
  refine RPrv.exE e ?_
  refine RPrv.andE (a:=B) (b:=.all k (beats B (shorter S))) (.head _) ?_
  refine RPrv.andE (a:=anyWords S) (b:=F) (.head _) ?_
  refine RPrv.exE (a:=lengths S .z) (.head _) ?_
  let Y := (words S (.z : VN (n::g))).conj (X.ren (keepArg k n))
  let ρ : Ren (n::g) (n::k::g) := put (thenR (wk k) (wk n)) .z
  unfold Form.up
  rw [ren_ren]
  refine giveEx (atLength S X) (thenR (wk k) (wk n)) .z ?_
  refine giveEx Y ρ (.s .z) ?_
  unfold Y
  simp only [Form.ren,wordsAt,ren_ren]
  refine RPrv.andI (.hyp (.head _)) ?_
  have h : (X.ren (keepArg k n)).ren (put ρ (.s .z)) = X.up n := by
    unfold Form.up
    rw [ren_ren]
    exact ren_ext _ _ _ (by intro j v; cases v <;> rfl)
  rw [ren_ren] at h
  rw [h]
  exact .hyp (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

theorem eligibleSize (S : Form [t]) (F : Form (word t::g)) :
    sz (eligible S F) ≤ max (limit S) (sz F) + 48 := by
  have a := anyWordsSize (g:=g) S
  have b := shorterSize (g:=g) S
  have c : 7*typeSlot t+100 ≤ limit S := Nat.le_max_right _ _
  refine Nat.le_trans (firstBound _ _) ?_
  simp only [sz,typeSlot]; omega

theorem OrderedOn.sliceMin {S : Form [t]} {T : Form [t,t]} (o : OrderedOn Γ S T)
    (F : Form (word t::g)) (lo : high g ≤ 3) (w : max (scale S T) (sz F)+140 ≤ M) :
    RPrv M P (100*typeSlot t+387) Γ (minimum (eligible S F) (onSlice S T)) := by
  let k := word t
  let X := eligible S F
  let Y := X.ren (keepArg k n)
  let m : VN (n::g) := .z
  let A := (words S m).conj Y
  let L := compareWords S T m m
  let G := opt S T m m Y
  have a := slotBound S T
  have b : limit S ≤ scale S T := Nat.le_max_left _ _
  have c : sz X ≤ max (limit S) (sz F) + 48 := eligibleSize S F
  have q : sz Y = sz X := sz_ren _ _
  have r : max (scale S T) (sz Y) + 90 ≤ M := by omega
  have e : sz (Form.ex n (atLength S X)) ≤ M := by
    have h : sz (words S m) ≤ scale S T + 27 := wordsSize S T m
    change sz (Form.ex n (Form.ex k A)) ≤ M
    simp only [k,A,sz,word,cell,typeSlot]; omega
  have l : sz G ≤ M := Nat.le_trans (optSize _ _ _ _ _) (by omega)
  apply RPrv.impI
  refine RPrv.have' _ e ((chooseLength S F (.head _)).mono (by omega)) ?_
  refine RPrv.exE (.head _) ?_
  let ctx := ((o.add (Form.ex k X)).add (Form.ex n (atLength S X))).up n
  refine RPrv.have' _ l (((ctx.add (atLength S X)).subMinimum m m Y
    (by simp [high,typeSlot,lo]) r).mono (by omega)) ?_
  refine RPrv.impE (a:=Form.ex k A) (b:=.ex k (first A L)) (.head _) (.hyp (.tail _ (.head _))) ?_
  have ren : (Form.ex k (first X (onSlice S T))).up n =
      Form.ex k (first Y (onSlice S T)) := by
    change Form.ex k ((first X (onSlice S T)).ren (lift k (wk n))) = _
    rw [firstRen]
    change Form.ex k (first Y (binary (onSlice S T) (wk n))) = _
    rw [onSliceRen]
  rw [ren]
  refine RPrv.exE (.head _) (RPrv.exHere ?_)
  have id (B : Form (k::n::g)) : B.ren (put (wk k) .z) = B :=
    Form.ident _ _ (by intro j v; cases v <;> rfl)
  rw [← id (first Y (onSlice S T)),← id (first A L)]
  exact (sliceWin S T Y m (wk k) .z r (.head _)).mono (by omega)

#print axioms OrderedOn.sliceMin
end FiniteTypes.Ordered.High
