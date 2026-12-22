-- maxilism | CC BY 4.0
import Raw
import KHier

/-! Loader's program loader.c as a function on natural numbers. The names Derive, Subst, Apply, Left, Right, Pair,
    `lastRight` and `accumulate` are those of Loader's unabbreviated source pure.c. The contest entry calls them D, S,
    A, L, Z, P, r and a. CSource.lean and SimA to SimD connect this model with the text of the entry.
    Partiality: every function has fuel as first argument and returns `none` when the fuel is used up. The program
    returns n iff some amount of fuel gives `some n`. Departures from the C source:
    * the unbounded signed ints of the contest are naturals here, except the argument `context`
    * the global `lastRight` is always overwritten by a call of Left or Right before it is read, so its value is
      inlined as `right x` of the last argument x, and the global `accumulate` is threaded as `acc`
    * `Right 0` (hence `Left 0`) recurses for ever in C, here it uses up any fuel
    * the order of evaluation that C leaves open (arguments of Apply and Pair) does not matter, because the
      only side effects there are on `lastRight`, and both orders leave the same value -/
set_option autoImplicit false
namespace Loader
/-- Pair (yy, xx) = yy - ~yy << xx -/
def pair (yy xx : Nat) : Nat := (2*yy+1)*2^xx
/-- Right (xx) = xx % 2 ? 0 : 1 + Right (xx / 2) -/
def right : Nat → Nat → Option Nat
  | 0, _ => none
  | f+1, xx => if xx % 2 = 1 then some 0 else (right f (xx/2)).map (1 + ·)
/-- Left (xx) = xx / 2 >> Right (xx) -/
def left (f xx : Nat) : Option Nat := (right f xx).map fun r => xx/2/2^r

/-- Subst (`mode` = none) and Apply (`mode` = some (yy, xx)) in one recursion on the fuel. -/
def run : Nat → (Nat × Nat × Int × Nat) ⊕ (Nat × Nat) → Option Nat
  | 0, _ => none
  | f+1, .inl (vv,yy,context,term) => do
    let aux ← left f term
    let xx ← right f term
    if aux = 2 then
      -- Apply (Subst (vv, yy, context, Left (xx)), Subst (vv, yy, context, Right (xx)))
      let a ← run f (.inl (vv,yy,context,← left f xx))
      let b ← run f (.inl (vv,yy,context,← right f xx))
      run f (.inr (a,b))
    else if aux > 2 then
      -- aux - vv ? term - (aux > vv) * context : yy
      if aux ≠ vv then some ((term:Int) - (if aux > vv then context else 0)).toNat else some yy
    else
      -- Pair (aux, Pair (Subst (vv, yy, context, Left (xx)), Subst (vv+2, term = Lift (yy), context, Right (xx))))
      let a ← run f (.inl (vv,yy,context,← left f xx))
      let l ← run f (.inl (4,13,-4,yy))
      let b ← run f (.inl (vv+2,l,context,← right f xx))
      some (pair aux (pair a b))
  | f+1, .inr (yy,xx) => do
    -- Left (yy) - 1 ? 5 << Pair (yy, xx) : Subst (4, xx, 4, Right (lastRight))
    if (← left f yy) ≠ 1 then some (5*2^(pair yy xx)) else run f (.inl (4,xx,4,← right f (← right f yy)))
def subst (f vv yy : Nat) (context : Int) (term : Nat) : Option Nat := run f (.inl (vv,yy,context,term))
def apply (f yy xx : Nat) : Option Nat := run f (.inr (yy,xx))
def lift (f xx : Nat) : Option Nat := subst f 4 13 (-4) xx

/-- The local variables of Derive. -/
structure St where
  xx : Nat
  context : Nat
  term : Nat
  type : Nat
  deriving DecidableEq, Repr
/-- context - lastRight || (APPLY , weakening): the rules with two antecedents. Second one: auxTerm, aux, ctx2. -/
def two (f auxTerm aux ctx2 : Nat) (s : St) : Option St := do
  if s.context ≠ ctx2 then return s
  -- Left (type) || Left (lastRight) - aux || MAYBE (type = Subst (4, auxTerm, 4, lastRight), term = Apply (term, auxTerm))
  let s ← (do
    if (← left f s.type) ≠ 0 then return s
    let r ← right f s.type
    if (← left f r) ≠ aux then return s
    let xx := s.xx/2
    if xx%2 = 0 then return {s with xx := xx}
    let type ← subst f 4 auxTerm 4 (← right f r)
    let term ← apply f s.term auxTerm
    return {s with xx := xx, type := type, term := term} : Option St)
  -- aux / 2 & MAYBE (context = Pair (auxTerm, context), term = Lift (term), type = Lift (type))
  let xx := s.xx/2
  if aux/2%2 = 1 ∧ xx%2 = 1 then
    let term ← lift f s.term
    let type ← lift f s.type
    return ⟨xx,pair auxTerm s.context,term,type⟩
  else return {s with xx := xx}
/-- context && MAYBE (LAMBDA or PI formation) -/
def bind (f : Nat) (s : St) : Option St := do
  if s.context = 0 then return s
  let xx := s.xx/2
  if xx%2 = 0 then return {s with xx := xx}
  let A ← left f s.context
  let context ← right f s.context
  -- ~type & 2 | MAYBE (type = 1 << Pair (Left (context), type))
  let xx := xx/2
  if s.type/2%2 = 0 ∨ xx%2 = 1 then return ⟨xx,context,pair 1 (pair A s.term),2^(pair A s.type)⟩
  else return ⟨xx,context,pair 0 (pair A s.term),s.type⟩
/-- type / 2 & MAYBE (context = Pair (term, context), type = Lift (term), term = 9) -/
def var (f : Nat) (s : St) : Option St := do
  let xx := s.xx/2
  if s.type/2%2 = 1 ∧ xx%2 = 1 then return ⟨xx,pair s.term s.context,9,← lift f s.term⟩
  else return {s with xx := xx}
/-- Derive (`mode` = none, start of the function) and its while loop (`mode` = some s), in one recursion on the
    fuel. The result is the new value of `accumulate`, which is also what Derive returns. -/
def go : Nat → Nat → Nat ⊕ St → Option Nat
  | 0, _, _ => none
  | f+1, acc, .inl xx => go f acc (.inr ⟨xx,0,7,14⟩)
  | f+1, acc, .inr s => do
    -- while (xx && Derive (xx - 1), (xx /= 2) % 2 && 1)
    let acc ← if s.xx = 0 then some acc else go f acc (.inl (s.xx-1))
    let xx := s.xx/2
    if xx%2 = 0 then return pair (pair s.term (pair s.type (pair xx s.context))) acc
    -- auxTerm = Left (Left (Derive (xx))), aux = Left (lastRight), xx = Left (lastRight)
    let acc ← go f acc (.inl xx)
    let r ← left f acc
    let auxTerm ← left f r
    let r ← right f r
    let aux ← left f r
    let r ← right f r
    let xx ← left f r
    let ctx2 ← right f r
    let s ← two f auxTerm aux ctx2 {s with xx := xx}
    let s ← bind f s
    let s ← var f s
    go f acc (.inr s)
def derive (f acc xx : Nat) : Option Nat := go f acc (.inl xx)
/-- main () = Derive (Derive (Derive (Derive (Derive (99))))) -/
def main (f : Nat) : Option Nat := do
  let y ← derive f 0 99
  let y ← derive f y y
  let y ← derive f y y
  let y ← derive f y y
  derive f y y
/-- Loader's program returns n. -/
def Returns (n : Nat) : Prop := ∃ f, main f = some n
/-- Loader's number: the value returned by the program (0 if it did not return, which `loader_lt12` in Chain.lean excludes). -/
noncomputable def number : Nat := open Classical in if h : ∃ n, Returns n then h.choose else 0

/-! ### More fuel changes nothing -/
theorem right_mono {f x n : Nat} (p : right f x = some n) : right (f+1) x = some n := by
  induction f generalizing x n with
  | zero => cases p
  | succ f ih =>
    rw [right] at p ⊢
    split at p
    · rw [ite_eq_left ‹_›]; exact p
    · rw [ite_eq_right ‹_›]
      obtain ⟨m,h,rfl⟩ := Option.map_eq_some_iff.mp p
      rw [ih h]; rfl
theorem left_mono {f x n : Nat} (p : left f x = some n) : left (f+1) x = some n := by
  obtain ⟨m,h,rfl⟩ := Option.map_eq_some_iff.mp p
  unfold left; rw [right_mono h]; rfl

/-- b knows at least as much as a. -/
def Le {α : Type} (a b : Option α) : Prop := ∀ n, a = some n → b = some n
theorem Le.refl {α : Type} (a : Option α) : Le a a := fun _ h => h
theorem Le.bind {α β : Type} {a a' : Option α} {k k' : α → Option β} (p : Le a a') (q : ∀ x, Le (k x) (k' x)) : Le (a >>= k) (a' >>= k') := by
  intro n h
  obtain ⟨x,h1,h2⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨x,p x h1,q x n h2⟩
theorem Le.ite {α : Type} {c : Prop} [Decidable c] {a b a' b' : Option α} (p : Le a a') (q : Le b b') : Le (if c then a else b) (if c then a' else b') := by
  split <;> assumption
theorem right_le (f x : Nat) : Le (right f x) (right (f+1) x) := fun _ h => right_mono h
theorem left_le (f x : Nat) : Le (left f x) (left (f+1) x) := fun _ h => left_mono h
theorem run_le (f : Nat) : ∀ m, Le (run f m) (run (f+1) m) := by
  induction f with
  | zero => intro m n h; cases h
  | succ f ih =>
    rintro (⟨vv,yy,c,t⟩|⟨yy,xx⟩)
    · rw [run,run]; repeat' first
        | exact Le.refl _ | exact right_le _ _ | exact left_le _ _ | exact ih _ | apply Le.bind | apply Le.ite | intro _
    · rw [run,run]; repeat' first
        | exact Le.refl _ | exact right_le _ _ | exact left_le _ _ | exact ih _ | apply Le.bind | apply Le.ite | intro _
theorem subst_le (f vv yy : Nat) (c : Int) (t : Nat) : Le (subst f vv yy c t) (subst (f+1) vv yy c t) := run_le f _
theorem apply_le (f yy xx : Nat) : Le (apply f yy xx) (apply (f+1) yy xx) := run_le f _
theorem lift_le (f xx : Nat) : Le (lift f xx) (lift (f+1) xx) := run_le f _
theorem two_le (f a b c : Nat) (s : St) : Le (two f a b c s) (two (f+1) a b c s) := by
  unfold two; repeat' first
    | exact Le.refl _ | exact right_le _ _ | exact left_le _ _ | exact subst_le _ _ _ _ _ | exact apply_le _ _ _ | exact lift_le _ _ | apply Le.bind | apply Le.ite | intro _
theorem bind_le (f : Nat) (s : St) : Le (bind f s) (bind (f+1) s) := by
  unfold bind; repeat' first
    | exact Le.refl _ | exact right_le _ _ | exact left_le _ _ | apply Le.bind | apply Le.ite | intro _
theorem var_le (f : Nat) (s : St) : Le (var f s) (var (f+1) s) := by
  unfold var; repeat' first
    | exact Le.refl _ | exact lift_le _ _ | apply Le.bind | apply Le.ite | intro _
theorem go_le (f : Nat) : ∀ acc m, Le (go f acc m) (go (f+1) acc m) := by
  induction f with
  | zero => intro acc m n h; cases h
  | succ f ih =>
    rintro acc (xx|s)
    · rw [go,go]; exact ih _ _
    · rw [go,go]; repeat' first
        | exact Le.refl _ | exact right_le _ _ | exact left_le _ _ | exact ih _ _ | exact two_le _ _ _ _ _ | exact bind_le _ _ | exact var_le _ _ | apply Le.bind | apply Le.ite | intro _
theorem derive_le {f f' acc xx : Nat} (l : f ≤ f') : Le (derive f acc xx) (derive f' acc xx) := by
  induction l with
  | refl => exact Le.refl _
  | step _ ih => exact fun n h => go_le _ _ _ n (ih n h)
theorem main_le {f f' : Nat} (l : f ≤ f') : Le (main f) (main f') := by
  unfold main; repeat' first
    | exact derive_le l | apply Le.bind | intro _
/-- The value does not depend on the fuel. -/
theorem Returns.unique {m n : Nat} (p : Returns m) (q : Returns n) : m = n := by
  obtain ⟨f,p⟩ := p; obtain ⟨f',q⟩ := q
  have a := main_le (Nat.le_max_left f f') m p
  have b := main_le (Nat.le_max_right f f') n q
  exact Option.some.inj (a.symm.trans b)
theorem number_eq {n : Nat} (p : Returns n) : number = n := by
  have h : ∃ n, Returns n := ⟨n,p⟩
  unfold number; rw [dite_eq_left h]; exact h.choose_spec.unique p
end Loader
