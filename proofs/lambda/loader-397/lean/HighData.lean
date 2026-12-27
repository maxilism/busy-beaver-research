-- maxilism | CC BY 4.0 for original contributions
import Coordinates

/- Words over a fixed definable alphabet. A valid cell contains the
   numerical index lifted to the letter type, followed by the letter. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t : Lev} {Γ : Hyps g}

def nilR : Ren [] g := fun v => nomatch v

def allowed (S : Form [t]) (v : V g t) := S.ren (put nilR v)
def order (T : Form [t,t]) : Form (t::t::g) := binary T nilR

theorem allowedRen (S : Form [t]) (v : V g t) (ρ : Ren g h) :
    (allowed S v).ren ρ = allowed S (ρ v) := by
  unfold allowed
  rw [ren_ren]
  apply ren_ext
  intro j x
  cases x with
  | z => rfl
  | s x => cases x

theorem orderRen (T : Form [t,t]) (ρ : Ren g h) :
    binary (order T) ρ = order T := by
  unfold order binary
  rw [ren_ren]
  apply ren_ext
  intro j x
  cases x with
  | z => rfl
  | s x => cases x with
    | z => rfl
    | s x => cases x

def code (z : V g (cell t)) (i : VN g) (v : V g t) : Form g :=
  .ex t ((Emb (Le.num t) .z (.s i)).conj (Pair (.s z) .z (.s v)))

theorem codeRen (z : V g (cell t)) (i : VN g) (v : V g t) (ρ : Ren g h) :
    (code z i v).ren ρ = code (ρ z) (ρ i) (ρ v) := by
  simp only [code,Form.ren,Emb_ren,Pair_ren]; rfl

theorem codeSize (z : V g (cell t)) (i : VN g) (v : V g t) :
    sz (code z i v) ≤ 7*typeSlot t + 28 := by
  have a := sz_Emb (Le.num t) (.z : V (t::g) t) (.s i)
  have b := sz_Pair (.s z : V (t::g) (cell t)) .z (.s v)
  simp only [code,sz]; omega

theorem codeUp (k : Lev) {z : V g (cell t)} {i : VN g} {v : V g t} (a : code z i v ∈ Γ) :
    code (.s z) (.s i) (.s v) ∈ more k Γ := by
  have b := more_mem k a
  unfold Form.up at b
  rwa [codeRen] at b

def present (p : V g (word t)) (i : VN g) (v : V g t) :=
  Form.ex (cell t) ((Form.mem (.s p) .z).conj (code .z (.s i) (.s v)))

def readAt (S : Form [t]) (p : V g (word t)) (m i : VN g) (v : V g t) :=
  (allowed S v).conj ((leN m i).or (present p i v))

def fiber (S : Form [t]) (p : V g (word t)) (m i : VN g) : Form (t::g) :=
  readAt S (.s p) (.s m) (.s i) .z

def located (S : Form [t]) (z : V g (cell t)) (m : VN g) :=
  Form.ex n ((ltN .z (.s m)).conj
    (.ex t ((allowed S .z).conj (code (.s (.s z)) (.s .z) .z))))

def sound (S : Form [t]) (p : V g (word t)) (m : VN g) :=
  Form.all (cell t) ((Form.mem (.s p) .z).imp (located S .z (.s m)))

def complete (S : Form [t]) (p : V g (word t)) (m : VN g) :=
  Form.all n (.ex t (fiber S (.s p) (.s m) .z))

def plus (p q : V g (word t)) (m : VN g) (y : V g t) :=
  IsSet q ((Form.mem (.s p) .z).or (code .z (.s m) (.s y)))

theorem presentRen (p : V g (word t)) (i : VN g) (v : V g t) (ρ : Ren g h) :
    (present p i v).ren ρ = present (ρ p) (ρ i) (ρ v) := by
  simp only [present,Form.ren,codeRen]; rfl

theorem readRen (S : Form [t]) (p : V g (word t)) (m i : VN g) (v : V g t) (ρ : Ren g h) :
    (readAt S p m i v).ren ρ = readAt S (ρ p) (ρ m) (ρ i) (ρ v) := by
  simp only [readAt,Form.or,leN,Form.ren,allowedRen,presentRen]

theorem fiberRen (S : Form [t]) (p : V g (word t)) (m i : VN g) (ρ : Ren g h) :
    (fiber S p m i).ren (lift t ρ) = fiber S (ρ p) (ρ m) (ρ i) := by
  simp only [fiber,readRen]; rfl

theorem fiberAt (S : Form [t]) (p : V g (word t)) (m i : VN g) (v : V g t) :
    (fiber S p m i).atV v = readAt S p m i v := by
  simp only [fiber,Form.atV,readRen]; rfl

theorem locatedRen (S : Form [t]) (z : V g (cell t)) (m : VN g) (ρ : Ren g h) :
    (located S z m).ren ρ = located S (ρ z) (ρ m) := by
  simp only [located,ltN,Form.ren,allowedRen,codeRen]; rfl

theorem soundRen (S : Form [t]) (p : V g (word t)) (m : VN g) (ρ : Ren g h) :
    (sound S p m).ren ρ = sound S (ρ p) (ρ m) := by
  simp only [sound,allRen,impRen,Form.ren,locatedRen]; rfl

theorem completeRen (S : Form [t]) (p : V g (word t)) (m : VN g) (ρ : Ren g h) :
    (complete S p m).ren ρ = complete S (ρ p) (ρ m) := by
  simp only [complete,allRen,Form.ren,fiberRen]; rfl

theorem plusRen (p q : V g (word t)) (m : VN g) (y : V g t) (ρ : Ren g h) :
    (plus p q m y).ren ρ = plus (ρ p) (ρ q) (ρ m) (ρ y) := by
  simp only [plus,IsSet_ren,Form.or,Form.ren,codeRen]; rfl

def limit (S : Form [t]) := max (sz S) (7*typeSlot t+100)

theorem readSize (S : Form [t]) (p : V g (word t)) (m i : VN g) (v : V g t) :
    sz (readAt S p m i v) ≤ max (sz S) (7*typeSlot t+34) + 1 := by
  have a := codeSize (.z : V (cell t::g) (cell t)) (.s i) (.s v)
  simp only [readAt,allowed,present,leN,sz,sz_or,sz_ren,cell,typeSlot]; omega

theorem fiberSize (S : Form [t]) (p : V g (word t)) (m i : VN g) :
    sz (fiber S p m i) ≤ limit S + 1 := by
  refine Nat.le_trans (readSize _ _ _ _ _) ?_
  unfold limit; omega

theorem locatedSize (S : Form [t]) (z : V g (cell t)) (m : VN g) :
    sz (located S z m) ≤ limit S + 4 := by
  have a := codeSize (.s (.s z) : V (t::n::g) (cell t)) (.s .z) .z
  simp only [located,allowed,ltN,sz,sz_ren,typeSlot,limit]; omega

end FiniteTypes.Ordered.High
