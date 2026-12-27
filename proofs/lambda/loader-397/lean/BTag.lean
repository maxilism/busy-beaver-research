-- maxilism | CC BY 4.0 for original contributions
import HighCell
import HighRaise

/- Finite sums of sorts. The sort of a value is identified by its slot,
   a fixed numeral. There is no numerical cap-depth requirement. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered Ordered.High
variable {g h : Ctx} {j k t : Lev} {M P d : Nat} {Γ : Hyps g}

private def fixed (m : Nat) (i : VN g) := Form.ar fun r => r i = m

def tag (u : Le j t) (z : V g (cell t)) (x : V g j) :=
  Form.ex n ((fixed (typeSlot j) .z).conj
    (.ex t ((Emb u .z (.s (.s x))).conj (code (.s (.s z)) (.s .z) .z))))

theorem tagRen (u : Le j t) (z : V g (cell t)) (x : V g j) (ρ : Ren g h) :
    (tag u z x).ren ρ = tag u (ρ z) (ρ x) := by
  simp only [tag,fixed,Form.ren,Emb_ren,codeRen]; rfl

theorem tagSize (u : Le j t) (z : V g (cell t)) (x : V g j) :
    sz (tag u z x) ≤ 7*typeSlot t+40 := by
  have a := sz_Emb u (.z : V (t::n::g) t) (.s (.s x))
  have b := codeSize (.s (.s z) : V (t::n::g) (cell t)) (.s .z) .z
  simp only [tag,fixed,sz,typeSlot]; omega

variable {u : Le j t} {v : Le k t} {x x' : V g j} {y : V g k}
variable {z z' : V g (cell t)} {i l : VN g} {p q : V g t}

theorem tagUp (s : Lev) (a : tag u z x ∈ Γ) : tag u (.s z) (.s x) ∈ more s Γ := by
  have b := more_mem s a
  rwa [Form.up,tagRen] at b

private theorem newZero {b : Form g}
    (q : RPrv M P d (zeroF .z::more n Γ) (b.up n)) : RPrv M P (d+1) Γ b := by
  intro s z
  refine .zero ((q ((s.up (k:=n) s.three).cons (Nat.zero_le _)) (by rwa [sz_up])).thin (Nat.le_refl _) ?_)
  intro f u; change f ∈ zeroF .z::(b.up n).neg::more n Γ
  simp only [List.mem_cons] at *; grind only

private theorem newSucc (i : VN g) {b : Form g}
    (q : RPrv M P d (succF (.s i) .z::more n Γ) (b.up n)) : RPrv M P (d+1) Γ b := by
  intro s z
  refine .succ i ((q ((s.up (k:=n) s.three).cons (Nat.zero_le _)) (by rwa [sz_up])).thin (Nat.le_refl _) ?_)
  intro f u; change f ∈ succF (.s i) .z::(b.up n).neg::more n Γ
  simp only [List.mem_cons] at *; grind only

private theorem fixedExists (m : Nat) (w : 4 ≤ M) :
    RPrv M P (4*m+2) Γ (.ex n (fixed m .z)) := by
  induction m with
  | zero => exact newZero (RPrv.exHere (.hyp (.head _)))
  | succ m ih =>
    refine RPrv.mono (d:=4*m+6) ?_ (by omega)
    refine RPrv.have' (.ex n (fixed m .z)) (by simp only [fixed,sz,typeSlot]; omega)
      (ih.mono (by omega)) (RPrv.exE (.head _) ?_)
    refine newSucc .z (RPrv.exHere (b:=(fixed (m+1) .z).ren (keepArg n n)) ?_)
    apply RPrv.arith
    intro r a
    have f : r .z = r (.s .z) + 1 := a _ (.head _)
    have e : r (.s .z) = m := a _ (.tail _ (.head _))
    change r .z = m + 1
    omega

private structure Witness (Γ : Hyps g) (u : Le j t) (z : V g (cell t))
    (x : V g j) (i : VN g) (p : V g t) : Prop where
  num : fixed (typeSlot j) i ∈ Γ
  value : Emb u p x ∈ Γ
  graph : code z i p ∈ Γ

private theorem Witness.add (a : Witness Γ u z x i p) (f : Form g) : Witness (f::Γ) u z x i p :=
  ⟨.tail _ a.num,.tail _ a.value,.tail _ a.graph⟩

private theorem Witness.up (a : Witness Γ u z x i p) (s : Lev) :
    Witness (more s Γ) u (.s z) (.s x) (.s i) (.s p) :=
  ⟨more_mem s a.num, Emb.mem a.value, codeUp s a.graph⟩

private theorem Witness.into (a : Witness Γ u z x i p) : RPrv M P 4 Γ (tag u z x) := by
  unfold tag
  refine RPrv.exI i ?_
  simp only [Form.atV,fixed,Form.ren,Emb_ren,codeRen]
  refine RPrv.andI (.hyp a.num) (RPrv.exI p ?_)
  simp only [Form.atV,Form.ren,Emb_ren,codeRen]
  exact .andI (.hyp a.value) (.hyp a.graph)

private theorem encoded (w : 7*typeSlot t+100 ≤ M) (a : fixed (typeSlot j) i ∈ Γ)
    (b : Emb u p x ∈ Γ) :
    RPrv M P (100*typeSlot t+496) Γ (.ex (cell t) (tag u .z (.s x))) := by
  have s := codeSize (.z : V (cell t::g) (cell t)) (.s i) (.s p)
  refine RPrv.have' (.ex (cell t) (code .z (.s i) (.s p)))
    (by simp only [sz,cell,typeSlot] at s ⊢; omega) ((codeExists i p w).mono (by omega)) ?_
  refine RPrv.exE (.head _) (RPrv.exHere ?_)
  refine (Witness.into (i:=.s i) (p:=.s p) ?_).mono (by omega)
  exact ⟨.tail _ (.tail _ (more_mem (cell t) a)),.tail _ (.tail _ (Emb.mem b)),.head _⟩

theorem tagExists (u : Le j t) (x : V g j) (w : 7*typeSlot t+100 ≤ M) :
    RPrv M P (100*typeSlot t+500) Γ (.ex (cell t) (tag u .z (.s x))) := by
  have b := raiseSlot u
  refine RPrv.have' (.ex n (fixed (typeSlot j) .z)) (by simp only [fixed,sz,typeSlot]; omega)
    ((fixedExists _ (by omega)).mono (by omega)) (RPrv.exE (.head _) ?_)
  have s := sz_Emb u (.z : V (t::n::g) t) (.s (.s x))
  refine RPrv.have' (.ex t (Emb u .z (.s (.s x)))) (by simp only [sz]; omega)
    ((raiseExists u (.s x) (by omega)).mono (by omega)) (RPrv.exE (.head _) ?_)
  simp only [Form.up,Form.ren,tagRen]
  exact encoded (i:=.s .z) w (.tail _ (.tail _ (.head _))) (.head _)

private theorem twoTags {c : Form g} (a : tag u z x ∈ Γ) (b : tag v z' y ∈ Γ)
    (f : ∀ {Δ : Hyps (t::n::t::n::g)},
      Witness Δ u (.s (.s (.s (.s z)))) (.s (.s (.s (.s x)))) (.s (.s (.s .z))) (.s (.s .z)) →
      Witness Δ v (.s (.s (.s (.s z')))) (.s (.s (.s (.s y)))) (.s .z) .z →
      RPrv M P d Δ ((((c.up n).up t).up n).up t)) : RPrv M P (d+8) Γ c := by
  have b' := tagUp t (tagUp n b)
  unfold tag at a b'
  refine RPrv.exE a (RPrv.andE (.head _) ?_)
  refine RPrv.exE (.tail _ (.head _)) (RPrv.andE (.head _) ?_)
  refine RPrv.exE (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ b'))))))
    (RPrv.andE (.head _) ?_)
  refine RPrv.exE (.tail _ (.head _)) (RPrv.andE (.head _) ?_)
  refine f ((((((((Witness.up ?_ n).add _).add _).add _).up t).add _).add _).add _)
    ⟨.tail _ (.tail _ (.tail _ (.head _))),.head _,.tail _ (.head _)⟩
  exact ⟨.tail _ (.tail _ (.tail _ (.head _))),.head _,.tail _ (.head _)⟩

/- If the original values coincide, transport the first representation
   to the numerical and raised witnesses of the second one. -/
private theorem Witness.coalesce (w : 7*typeSlot t+100 ≤ M)
    (a : Witness Γ u z x i p) (b : Witness Γ u z' x l q) :
    RPrv M P (100*typeSlot t+400) Γ (Eqv z z') := by
  refine RPrv.have' (eqF i l) (Nat.zero_le _) ?_ ?_
  · exact RPrv.arith fun _ h => Eq.trans (h _ a.num) (Eq.symm (h _ b.num))
  refine RPrv.have' (Eqv p q) (by have := sz_Eqv p q; omega)
    ((raiseUnique u (.tail _ a.value) (.tail _ b.value)).mono (by omega)) ?_
  refine RPrv.have' (code z l p) (Nat.le_trans (codeSize _ _ _) (by omega)) ?_ ?_
  · let A := code (.s z : V (n::g) (cell t)) .z (.s p)
    have f (r : VN g) : A.atV r = code z r p := codeRen _ _ _ _
    rw [← f l]
    refine RPrv.replace A i l (.tail _ (.head _)) ?_
    rw [f]
    exact .tail _ (.tail _ a.graph)
  refine RPrv.have' (code z l q) (Nat.le_trans (codeSize _ _ _) (by omega)) ?_ ?_
  · let A := code (.s z : V (t::g) (cell t)) (.s l) .z
    have d : dep A ≤ 7*typeSlot t+28 := Nat.le_trans (dep_sz _) (codeSize _ _ _)
    have f (v : V g t) : A.atV v = code z l v := codeRen _ _ _ _
    rw [← f p,← f q]
    exact (eqMove A (by omega) (.tail _ (.head _)) (.head _)).mono (by omega)
  · exact (codeUnique w (.head _) (.tail _ (.tail _ (.tail _ (.tail _ b.graph))))).mono (by omega)

private theorem uniqueCore (w : 7*typeSlot t+100 ≤ M) (a : tag u z x ∈ Γ) (b : tag u z' x ∈ Γ) :
    RPrv M P (100*typeSlot t+408) Γ (Eqv z z') := by
  refine twoTags a b ?_
  intro Δ h i
  simp only [Eqv_up]
  exact Witness.coalesce w h i

theorem tagUnique (u : Le j t) (w : 7*typeSlot t+100 ≤ M) (a : tag u z x ∈ Γ) (b : tag u z' x ∈ Γ) :
    RPrv M P (100*typeSlot t+500) Γ (Eqv z z') := (uniqueCore w a b).mono (by omega)

/- If the cells coincide, the second projection identifies the raised
   values. Structural equality transport then gives a common embedding. -/
private theorem Witness.recover (w : 7*typeSlot t+100 ≤ M)
    (a : Witness Γ u z x i p) (b : Witness Γ u z x' l q) :
    RPrv M P (100*typeSlot t+400) Γ (Eqv x x') := by
  refine RPrv.have' (Eqv p q) (by have := sz_Eqv p q; omega)
    ((codeValue w a.graph b.graph).mono (by omega)) ?_
  refine RPrv.have' (Emb u q x) (Nat.le_trans (sz_Emb _ _ _) (by omega)) ?_ ?_
  · let A := Emb u (.z : V (t::g) t) (.s x)
    have d : dep A ≤ 7*typeSlot t := Nat.le_trans (dep_sz _) (sz_Emb _ _ _)
    have f (v : V g t) : A.atV v = Emb u v x := Emb_atV _ _ _ _
    rw [← f q]
    refine (eqMove A (x:=p) (by omega) (.head _) ?_).mono (by omega)
    rw [f]
    exact .tail _ a.value
  · exact (raiseInj u (by omega) (.head _) (.tail _ (.tail _ b.value))).mono (by omega)

private theorem injCore (w : 7*typeSlot t+100 ≤ M) (a : tag u z x ∈ Γ) (b : tag u z x' ∈ Γ) :
    RPrv M P (100*typeSlot t+408) Γ (Eqv x x') := by
  refine twoTags a b ?_
  intro Δ h i
  simp only [Eqv_up]
  exact Witness.recover w h i

theorem tagInj (u : Le j t) (w : 7*typeSlot t+100 ≤ M) (a : tag u z x ∈ Γ) (b : tag u z x' ∈ Γ) :
    RPrv M P (100*typeSlot t+500) Γ (Eqv x x') := (injCore w a b).mono (by omega)

private theorem slotInj (e : typeSlot j = typeSlot k) : j = k := by
  induction j generalizing k with
  | n =>
    cases k with
    | n => rfl
    | pwr k => have := typeSlot_pos k; simp only [typeSlot] at e; omega
  | pwr j ih =>
    cases k with
    | n => have := typeSlot_pos j; simp only [typeSlot] at e; omega
    | pwr k => exact congrArg pwr (ih (Nat.succ.inj e))

private theorem Witness.clash {c : Form g} (ne : j ≠ k) (w : 7*typeSlot t+100 ≤ M)
    (a : Witness Γ u z x i p) (b : Witness Γ v z y l q) :
    RPrv M P (100*typeSlot t+400) Γ c := by
  refine RPrv.have' (eqF i l) (Nat.zero_le _) ((codeKey w a.graph b.graph).mono (by omega)) ?_
  apply RPrv.arithF
  intro r h
  have e : r i = r l := h _ (.head _)
  have f : r i = typeSlot j := h _ (.tail _ a.num)
  have g : r l = typeSlot k := h _ (.tail _ b.num)
  exact ne (slotInj (f.symm.trans (e.trans g)))

private theorem sortCore {c : Form g} (ne : j ≠ k) (w : 7*typeSlot t+100 ≤ M)
    (a : tag u z x ∈ Γ) (b : tag v z y ∈ Γ) : RPrv M P (100*typeSlot t+408) Γ c := by
  refine twoTags a b ?_
  intro Δ h i
  exact Witness.clash ne w h i

theorem tagSort (u : Le j t) (v : Le k t) (ne : j ≠ k) (w : 7*typeSlot t+100 ≤ M)
    (a : tag u z x ∈ Γ) (b : tag v z y ∈ Γ) {c : Form g} : RPrv M P (100*typeSlot t+500) Γ c :=
  (sortCore ne w a b).mono (by omega)

/- Versions for provably equal coordinates. -/
theorem tagMoveValue (u : Le j t) (w : 7*typeSlot t+100 ≤ M)
    (a : tag u z x ∈ Γ) (e : Eqv x x' ∈ Γ) :
    RPrv M P (14*typeSlot t+90) Γ (tag u z x') := by
  let A := tag u (.s z : V (j::g) (cell t)) .z
  have d : dep A ≤ 7*typeSlot t+40 := Nat.le_trans (dep_sz _) (tagSize _ _ _)
  have b := raiseSlot u
  have f (y : V g j) : A.atV y = tag u z y := tagRen _ _ _ _
  rw [← f x] at a
  rw [← f x']
  exact (eqMove A (by omega) e a).mono (by omega)

theorem tagMoveCell (u : Le j t) (w : 7*typeSlot t+100 ≤ M)
    (a : tag u z x ∈ Γ) (e : Eqv z z' ∈ Γ) :
    RPrv M P (14*typeSlot t+90) Γ (tag u z' x) := by
  let A := tag u (.z : V (cell t::g) (cell t)) (.s x)
  have d : dep A ≤ 7*typeSlot t+40 := Nat.le_trans (dep_sz _) (tagSize _ _ _)
  have f (y : V g (cell t)) : A.atV y = tag u y x := tagRen _ _ _ _
  rw [← f z] at a
  rw [← f z']
  exact (eqMove A (by simp only [typeSlot]; omega) e a).mono (by omega)

theorem tagUniqueEq (u : Le j t) (w : 7*typeSlot t+100 ≤ M)
    (a : tag u z x ∈ Γ) (b : tag u z' x' ∈ Γ) (e : Eqv x x' ∈ Γ) :
    RPrv M P (100*typeSlot t+500) Γ (Eqv z z') := by
  refine RPrv.have' (tag u z x') (Nat.le_trans (tagSize _ _ _) (by omega))
    ((tagMoveValue u w a e).mono (by omega)) ?_
  exact (uniqueCore w (.head _) (.tail _ b)).mono (by omega)

theorem tagInjEq (u : Le j t) (w : 7*typeSlot t+100 ≤ M)
    (a : tag u z x ∈ Γ) (b : tag u z' x' ∈ Γ) (e : Eqv z z' ∈ Γ) :
    RPrv M P (100*typeSlot t+500) Γ (Eqv x x') := by
  refine RPrv.have' (tag u z' x) (Nat.le_trans (tagSize _ _ _) (by omega))
    ((tagMoveCell u w a e).mono (by omega)) ?_
  exact (injCore w (.head _) (.tail _ b)).mono (by omega)

theorem tagSortEq (u : Le j t) (v : Le k t) (ne : j ≠ k) (w : 7*typeSlot t+100 ≤ M)
    (a : tag u z x ∈ Γ) (b : tag v z' y ∈ Γ) (e : Eqv z z' ∈ Γ) {c : Form g} :
    RPrv M P (100*typeSlot t+500) Γ c := by
  refine RPrv.have' (tag u z' x) (Nat.le_trans (tagSize _ _ _) (by omega))
    ((tagMoveCell u w a e).mono (by omega)) ?_
  exact (sortCore ne w (.head _) (.tail _ b)).mono (by omega)

#print axioms tagExists
#print axioms tagUnique
#print axioms tagInj
#print axioms tagSort
#print axioms tagUniqueEq
#print axioms tagInjEq
#print axioms tagSortEq
end FiniteTypes.Birth
