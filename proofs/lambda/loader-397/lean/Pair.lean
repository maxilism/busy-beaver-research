-- maxilism | CC BY 4.0
import Code

/-! Kuratowski pairs inside the calculus, first at one level, then for objects of any two levels.
    Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
variable {g h l : Ctx} {i j k : Lev} {M P d d' : Nat} {Γ Δ : Hyps g}

@[simp] theorem Eqv_ren' (x y : V g k) (ρ : Ren g h) : (Eqv x y).ren ρ = Eqv (ρ x) (ρ y) := Eqv_ren _ _ _
@[simp] theorem Emb_ren' (e : Le i k) (y : V g k) (x : V g i) (ρ : Ren g h) : (Emb e y x).ren ρ = Emb e (ρ y) (ρ x) := Emb_ren _ _ _ _

/-- y = {x, q}. -/
def Db (y : V g (pwr k)) (x q : V g k) : Form g := IsSet y (.or (Eqv .z (.s x)) (Eqv .z (.s q)))
theorem Db_ren (y : V g (pwr k)) (x q : V g k) (ρ : Ren g h) : (Db y x q).ren ρ = Db (ρ y) (ρ x) (ρ q) := by
  simp only [Db,IsSet_ren,Form.or,Form.ren,Eqv_ren]; rfl
theorem sz_Db (y : V g (pwr k)) (x q : V g k) : sz (Db y x q) ≤ typeSlot k + 16 := by
  have a := sz_Eqv (.z : V (k::g) k) (.s x); have b := sz_Eqv (.z : V (k::g) k) (.s q)
  rw [Db,sz_IsSet,sz_or]; omega
theorem db_at (x q u : V g k) : (Form.or (Eqv .z (.s x)) (Eqv .z (.s q))).atV u = .or (Eqv u x) (Eqv u q) := by
  simp only [Form.or,Form.atV,Form.ren,Eqv_ren]; rfl
/-- p = {{x}, {x, q}}. -/
def Pair (p : V g (pwr (pwr k))) (x q : V g k) : Form g :=
  IsSet p (.or (Db .z (.s x) (.s x)) (Db .z (.s x) (.s q)))
theorem Pair_ren (p : V g (pwr (pwr k))) (x q : V g k) (ρ : Ren g h) : (Pair p x q).ren ρ = Pair (ρ p) (ρ x) (ρ q) := by
  simp only [Pair,IsSet_ren,Form.or,Form.ren,Db_ren]; rfl
theorem sz_Pair (p : V g (pwr (pwr k))) (x q : V g k) : sz (Pair p x q) ≤ typeSlot k + 26 := by
  have a := sz_Db (.z : V (pwr k::g) (pwr k)) (.s x) (.s x); have b := sz_Db (.z : V (pwr k::g) (pwr k)) (.s x) (.s q)
  rw [Pair,sz_IsSet,sz_or]; simp only [typeSlot]; omega

theorem pair_at (x q : V g k) (u : V g (pwr k)) :
    (Form.or (Db .z (.s x) (.s x)) (Db .z (.s x) (.s q))).atV u = .or (Db u x x) (Db u x q) := by
  simp only [Form.or,Form.atV,Form.ren,Db_ren]; rfl

/-! Hypotheses seen from under a new variable. -/
theorem Eqv.mem {x y : V g k} (i : Eqv x y ∈ Γ) : Eqv (.s x) (.s y) ∈ more j Γ := by
  have t := more_mem j i; rwa [Form.up,Eqv_ren] at t
theorem Emb.mem {e : Le i k} {y : V g k} {x : V g i} (m : Emb e y x ∈ Γ) : Emb e (.s y) (.s x) ∈ more j Γ := by
  have t := more_mem j m; rwa [Form.up,Emb_ren] at t
theorem Pair.mem {p : V g (pwr (pwr k))} {x q : V g k} (m : Pair p x q ∈ Γ) : Pair (.s p) (.s x) (.s q) ∈ more j Γ := by
  have t := more_mem j m; rwa [Form.up,Pair_ren] at t

namespace Prv
variable {c : Form g}
theorem dbE {y : V g (pwr k)} {x q : V g k} (i : Db y x q ∈ Γ) (u : V g k) (l : typeSlot k + 16 ≤ M)
    (p : Prv M P d Γ (.mem y u))
    (r : Prv M P d (Eqv u x::Γ) c) (s : Prv M P d (Eqv u q::Γ) c) : Prv M P (d+5) Γ c := by
  have a := sz_Eqv u x; have b := sz_Eqv u q
  refine .have' (d:=d+4) (.or (Eqv u x) (Eqv u q)) (by rw [sz_or]; omega) ?_ (.mono (.orE (.head _) ?_ ?_) (by omega : d+2 ≤ _))
  · have t := setE (d:=d) i u p
    rwa [db_at] at t
  · exact r.thin (by intro b h; simp only [List.mem_cons] at *; grind only)
  · exact s.thin (by intro b h; simp only [List.mem_cons] at *; grind only)
theorem dbI {y : V g (pwr k)} {x q : V g k} (i : Db y x q ∈ Γ) (u : V g k)
    (p : Prv M P d Γ (.or (Eqv u x) (Eqv u q))) : Prv M P (d+4) Γ (.mem y u) :=
  setI (d:=d) i u (by rw [db_at]; exact p)
theorem dbL {y : V g (pwr k)} {x q : V g k} (i : Db y x q ∈ Γ) : Prv M P (d+11) Γ (.mem y x) :=
  .mono (.dbI i x (.orL (d:=d+5) (.refl x))) (by omega)
theorem dbR {y : V g (pwr k)} {x q : V g k} (i : Db y x q ∈ Γ) : Prv M P (d+11) Γ (.mem y q) :=
  .mono (.dbI i q (.orR (d:=d+5) (.refl q))) (by omega)
theorem pairE {p : V g (pwr (pwr k))} {x q : V g k} (i : Pair p x q ∈ Γ) (u : V g (pwr k)) (l : typeSlot k + 26 ≤ M)
    (m : Prv M P d Γ (.mem p u))
    (r : Prv M P d (Db u x x::Γ) c) (s : Prv M P d (Db u x q::Γ) c) : Prv M P (d+5) Γ c := by
  have a := sz_Db u x x; have b := sz_Db u x q
  refine .have' (d:=d+4) (.or (Db u x x) (Db u x q)) (by rw [sz_or]; omega) ?_ (.mono (.orE (.head _) ?_ ?_) (by omega : d+2 ≤ _))
  · have t := setE (d:=d) i u m
    rwa [pair_at] at t
  · exact r.thin (by intro b h; simp only [List.mem_cons] at *; grind only)
  · exact s.thin (by intro b h; simp only [List.mem_cons] at *; grind only)
theorem pairI {p : V g (pwr (pwr k))} {x q : V g k} (i : Pair p x q ∈ Γ) (u : V g (pwr k))
    (m : Prv M P d Γ (.or (Db u x x) (Db u x q))) : Prv M P (d+4) Γ (.mem p u) :=
  setI (d:=d) i u (by rw [pair_at]; exact m)

theorem db_total (x q : V g k) (l : typeSlot k + 16 ≤ M) : Prv M P (d+2) Γ (.ex (pwr k) (Db .z (.s x) (.s q))) := by
  have a := sz_Eqv (.z : V (k::g) k) (.s x); have b := sz_Eqv (.z : V (k::g) k) (.s q)
  refine .exSet (.or (Eqv .z (.s x)) (Eqv .z (.s q))) (by rw [sz_or]; omega) (.hyp ?_)
  simp only [Db,Form.or,Form.ren,Eqv_ren]; exact .head _
theorem pair_total (x q : V g k) (l : typeSlot k + 26 ≤ M) : Prv M P (d+2) Γ (.ex (pwr (pwr k)) (Pair .z (.s x) (.s q))) := by
  have a := sz_Db (.z : V (pwr k::g) (pwr k)) (.s x) (.s x); have b := sz_Db (.z : V (pwr k::g) (pwr k)) (.s x) (.s q)
  refine .exSet (.or (Db .z (.s x) (.s x)) (Db .z (.s x) (.s q))) (by rw [sz_or]; simp only [typeSlot]; omega) (.hyp ?_)
  simp only [Pair,Form.or,Form.ren,Db_ren]; exact .head _

/-- First coordinate of a pair. -/
theorem pair_fst {p : V g (pwr (pwr k))} {x q x' q' : V g k} (l : typeSlot k + 26 ≤ M)
    (i : Pair p x q ∈ Γ) (j : Pair p x' q' ∈ Γ) : Prv M P (d+60) Γ (Eqv x x') := by
  have a := sz_Db (.z : V (pwr k::g) (pwr k)) (.s x) (.s x)
  refine .have' (d:=d+59) _ ?_ (.mono (db_total (d:=0) x x (by omega)) (by omega)) (.exE (d:=d+58) (.head _) ?_)
  · simp only [sz,typeSlot]; omega
  have i' := more_mem (pwr k) i; have j' := more_mem (pwr k) j
  rw [Form.up,Pair_ren] at i' j'
  rw [Eqv_up]
  refine .mono (.pairE (d:=d+53) (.tail _ (.tail _ j')) .z (by omega) ?_ ?_ ?_) (by omega)
  · exact .mono (.pairI (.tail _ (.tail _ i')) .z (.orL (d:=0) (.hyp (.head _)))) (by omega)
  all_goals
    refine .mono (.dbE (d:=d+40) (.tail _ (.head _)) (.s x') (by omega) (.mono (.dbL (d:=0) (.head _)) (by omega)) ?_ ?_) (by omega)
    all_goals exact .mono (.symm (d:=0) (by omega) (.head _)) (by omega)

/-- What the pairs say about the second coordinate, one direction. -/
theorem pair_snd1 {p : V g (pwr (pwr k))} {x q x' q' : V g k} (l : typeSlot k + 26 ≤ M)
    (i : Pair p x q ∈ Γ) (j : Pair p x' q' ∈ Γ) : Prv M P (d+30) Γ (.or (Eqv q x') (Eqv q q')) := by
  have a := sz_Db (.z : V (pwr k::g) (pwr k)) (.s x) (.s q)
  refine .have' (d:=d+29) _ ?_ (.mono (db_total (d:=0) x q (by omega)) (by omega)) (.exE (d:=d+28) (.head _) ?_)
  · simp only [sz,typeSlot]; omega
  have i' := more_mem (pwr k) i; have j' := more_mem (pwr k) j
  rw [Form.up,Pair_ren] at i' j'
  have e : (Form.or (Eqv q x') (Eqv q q')).up (pwr k) = .or (Eqv (.s q) (.s x')) (Eqv (.s q) (.s q')) := by
    simp only [Form.or,Form.up,Form.ren,Eqv_ren]; rfl
  rw [e]
  refine .mono (.pairE (d:=d+20) (.tail _ (.tail _ j')) .z (by omega) ?_ ?_ ?_) (by omega)
  · exact .mono (.pairI (.tail _ (.tail _ i')) .z (.orR (d:=0) (.hyp (.head _)))) (by omega)
  · refine .mono (.dbE (d:=d+11) (.head _) (.s q) (by omega) (.dbR (.tail _ (.head _))) ?_ ?_) (by omega)
    · exact .mono (.orL (d:=0) (.hyp (.head _))) (by omega)
    · exact .mono (.orL (d:=0) (.hyp (.head _))) (by omega)
  · refine .mono (.dbE (d:=d+11) (.head _) (.s q) (by omega) (.dbR (.tail _ (.head _))) ?_ ?_) (by omega)
    · exact .mono (.orL (d:=0) (.hyp (.head _))) (by omega)
    · exact .mono (.orR (d:=0) (.hyp (.head _))) (by omega)

/-- Second coordinate of a pair. -/
theorem pair_snd {p : V g (pwr (pwr k))} {x q x' q' : V g k} (l : typeSlot k + 26 ≤ M)
    (i : Pair p x q ∈ Γ) (j : Pair p x' q' ∈ Γ) : Prv M P (d+70) Γ (Eqv q q') := by
  have s1 := sz_Eqv q x'; have s2 := sz_Eqv q q'; have s3 := sz_Eqv q' x; have s4 := sz_Eqv q' q; have s5 := sz_Eqv x x'
  refine .have' (d:=d+69) (Eqv x x') (by omega) (.mono (.pair_fst (d:=0) l i j) (by omega)) ?_
  refine .have' (d:=d+68) (.or (Eqv q x') (Eqv q q')) (by rw [sz_or]; omega) (.mono (.pair_snd1 (d:=0) l (.tail _ i) (.tail _ j)) (by omega)) ?_
  refine .mono (.orE (d:=d+66) (.head _) ?_ (.hyp (.head _))) (by omega)
  refine .have' (d:=d+65) (.or (Eqv q' x) (Eqv q' q)) (by rw [sz_or]; omega)
    (.mono (.pair_snd1 (d:=0) l (.tail _ (.tail _ (.tail _ j))) (.tail _ (.tail _ (.tail _ i)))) (by omega)) ?_
  refine .mono (.orE (d:=d+60) (.head _) ?_ (.mono (.symm (d:=0) (by omega) (.head _)) (by omega))) (by omega)
  -- q = x', x = x', q' = x
  refine .have' (d:=d+59) (Eqv q' x') (by have := sz_Eqv q' x'; omega) (.mono (.trans (d:=0) (y:=x) (by omega) (.head _) (by inn)) (by omega)) ?_
  refine .have' (d:=d+58) (Eqv x' q') (by have := sz_Eqv x' q'; omega) (.mono (.symm (d:=0) (by omega) (.head _)) (by omega)) ?_
  exact .mono (.trans (d:=0) (y:=x') (by omega) (by inn) (.head _)) (by omega)
end Prv

/-! ### Pairs of objects of any two levels -/
def Lev.add (i : Lev) : Lev → Lev
  | n => i
  | pwr j => pwr (Lev.add i j)
def Le.left (i : Lev) : (j : Lev) → Le i (Lev.add i j)
  | n => .refl i
  | pwr j => .up (Le.left i j)
def Le.pwr : {i k : Lev} → Le i k → Le (Lev.pwr i) (Lev.pwr k)
  | _, _, .refl _ => .refl _
  | _, _, .up e => .up (Le.pwr e)
def Le.num : (k : Lev) → Le n k
  | n => .refl n
  | Lev.pwr k => .up (Le.num k)
def Le.right (i : Lev) : (j : Lev) → Le j (Lev.add i j)
  | n => .num i
  | Lev.pwr j => (Le.right i j).pwr
theorem slot_add (i j : Lev) : typeSlot (Lev.add i j) + 3 = typeSlot i + typeSlot j := by
  induction j with
  | n => rfl
  | pwr j ih => simp only [Lev.add,typeSlot]; omega
/-- The level of a pair of objects of levels i and j. -/
abbrev pl (i j : Lev) : Lev := pwr (pwr (Lev.add i j))
theorem slot_pl (i j : Lev) : typeSlot (pl i j) + 1 = typeSlot i + typeSlot j := by
  have := slot_add i j; simp only [typeSlot]; omega

/-- p codes the pair of x (level i) and q (level j). -/
def HP (p : V g (pl i j)) (x : V g i) (q : V g j) : Form g :=
  .ex (Lev.add i j) (.ex (Lev.add i j) (.conj (Emb (.left i j) (.s .z) (.s (.s x)))
    (.conj (Emb (.right i j) .z (.s (.s q))) (Pair (.s (.s p)) (.s .z) .z))))
@[simp] theorem HP_ren (p : V g (pl i j)) (x : V g i) (q : V g j) (ρ : Ren g h) : (HP p x q).ren ρ = HP (ρ p) (ρ x) (ρ q) := by
  simp only [HP,Form.ren,Emb_ren,Pair_ren]; rfl
theorem sz_HP (p : V g (pl i j)) (x : V g i) (q : V g j) : sz (HP p x q) ≤ 7 * (typeSlot i + typeSlot j) + 10 := by
  have a := sz_Emb (.left i j) (.s .z : V (Lev.add i j::Lev.add i j::g) _) (.s (.s x))
  have b := sz_Emb (.right i j) (.z : V (Lev.add i j::Lev.add i j::g) _) (.s (.s q))
  have c := sz_Pair (.s (.s p) : V (Lev.add i j::Lev.add i j::g) _) (.s .z) .z
  have e := slot_add i j; have := typeSlot_pos i; have := typeSlot_pos j
  simp only [HP,sz]; omega

/-- Size that is enough for pairs of levels i and j. -/
def ps (i j : Lev) : Nat := 7 * (typeSlot i + typeSlot j) + 24
namespace Prv
variable {c : Form g}
theorem hp_total (x : V g i) (q : V g j) (l : ps i j ≤ M) : Prv M P (d+20) Γ (.ex (pl i j) (HP .z (.s x) (.s q))) := by
  have e := slot_add i j; have := typeSlot_pos i; have := typeSlot_pos j
  unfold ps at l
  have a := sz_Emb (.left i j) (.z : V (Lev.add i j::g) _) (.s x)
  refine .have' (d:=d+19) _ ?_ (.mono (.emb_total (d:=0) (.left i j) x (by omega)) (by omega)) (.exE (d:=d+18) (.head _) ?_)
  · simp only [sz]; omega
  have b := sz_Emb (.right i j) (.z : V (Lev.add i j::Lev.add i j::g) _) (.s (.s q))
  refine .have' (d:=d+17) _ ?_ (.mono (.emb_total (d:=0) (.right i j) (.s q) (by omega)) (by omega)) (.exE (d:=d+16) (.head _) ?_)
  · simp only [sz]; omega
  have c := sz_Pair (.z : V (pl i j::Lev.add i j::Lev.add i j::g) _) (.s (.s .z)) (.s .z)
  refine .have' (d:=d+15) _ ?_ (.mono (.pair_total (d:=0) (.s .z) .z (by omega)) (by omega)) (.exE (d:=d+14) (.head _) ?_)
  · simp only [sz,typeSlot]; omega
  refine .mono (.exI (d:=d+6) .z ?_) (by omega)
  simp only [HP,Form.atV,Form.ren,Emb_ren,Pair_ren]
  refine .exI (d:=d+5) (.s (.s .z)) (.exI (d:=d+4) (.s .z) ?_)
  simp only [Form.atV,Form.ren,Emb_ren,Pair_ren]
  exact .mono (.andI (d:=1) (.hyp (.tail _ (Emb.mem (.tail _ (.tail _ (Emb.mem (.tail _ (.head _))))))))
    (.andI (d:=0) (.hyp (.tail _ (Emb.mem (.tail _ (.head _))))) (.hyp (.head _)))) (by omega)

/-- Opens HP: two embedded copies and their pair. -/
theorem hpE {p : V g (pl i j)} {x : V g i} {q : V g j} (m : HP p x q ∈ Γ)
    (r : Prv M P d (Emb (.left i j) (.s .z) (.s (.s x))::Emb (.right i j) .z (.s (.s q))::Pair (.s (.s p)) (.s .z) .z::
      more (Lev.add i j) (more (Lev.add i j) Γ)) ((c.up (Lev.add i j)).up (Lev.add i j))) : Prv M P (d+4) Γ c := by
  refine .exE (d:=d+3) m (.exE (d:=d+2) (.head _) (.andE (d:=d+1) (.head _) (.andE (d:=d) (.tail _ (.head _)) ?_)))
  refine r.thin ?_
  intro b h
  simp only [List.mem_cons] at h
  rcases h with rfl|rfl|rfl|h
  · exact .tail _ (.tail _ (.head _))
  · exact .head _
  · exact .tail _ (.head _)
  · refine .tail _ (.tail _ (.tail _ (.tail _ (.tail _ ?_))))
    obtain ⟨u,hu,e⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨u,.tail _ hu,e⟩

theorem hp_fst {p : V g (pl i j)} {x x' : V g i} {q q' : V g j} (l : ps i j ≤ M)
    (m : HP p x q ∈ Γ) (m' : HP p x' q' ∈ Γ) : Prv M P (d+12*(typeSlot i+typeSlot j)+120) Γ (Eqv x x') := by
  have e := slot_add i j; have := typeSlot_pos i; have := typeSlot_pos j
  unfold ps at l
  refine .hpE (d:=d+12*(typeSlot i+typeSlot j)+116) m ?_
  have m2 := more_mem (Lev.add i j) (more_mem (Lev.add i j) m')
  simp only [Form.up,HP_ren] at m2
  refine .hpE (d:=d+12*(typeSlot i+typeSlot j)+112) (.tail _ (.tail _ (.tail _ m2))) ?_
  simp only [Eqv_up]
  -- variables: y' = 1, z' = 0, y = 3, z = 2
  let y : V (Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::g) (Lev.add i j) := .s (.s (.s .z))
  let y' : V (Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::g) (Lev.add i j) := .s .z
  refine .have' (d:=d+12*(typeSlot i+typeSlot j)+111) (Eqv y y') (by have := sz_Eqv y y'; omega)
    (.mono (.pair_fst (d:=0) (p:=.s (.s (.s (.s p)))) (q:=.s (.s .z)) (q':=.z) (by omega)
      (.tail _ (.tail _ (.tail _ (Pair.mem (Pair.mem (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _)))) (by omega)) ?_
  let X : V (Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::g) i := .s (.s (.s (.s x)))
  have r : (Emb (.left i j) (.z : V (Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::g) _) (.s X)).atV y'
      = Emb (.left i j) y' X := Emb_ren _ _ _ _
  have r0 : (Emb (.left i j) (.z : V (Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::g) _) (.s X)).atV y
      = Emb (.left i j) y X := Emb_ren _ _ _ _
  have s := sz_Emb (.left i j) (.z : V (Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::g) _) (.s X)
  refine .have' (d:=d+12*(typeSlot i+typeSlot j)+110) (Emb (.left i j) y' X) (by have := sz_Emb (.left i j) y' X; omega) ?_ ?_
  · rw [← r]
    refine .mono (.leib (d:=0) _ (by omega) (.head _) ?_) (by omega)
    rw [r0]
    exact .hyp (.tail _ (.tail _ (.tail _ (.tail _ (Emb.mem (Emb.mem (.head _)))))))
  · exact .mono (.emb_inj (d:=d) (.left i j) (by omega) (.head _) (.tail _ (.tail _ (.head _)))) (by omega)

theorem hp_snd {p : V g (pl i j)} {x x' : V g i} {q q' : V g j} (l : ps i j ≤ M)
    (m : HP p x q ∈ Γ) (m' : HP p x' q' ∈ Γ) : Prv M P (d+12*(typeSlot i+typeSlot j)+120) Γ (Eqv q q') := by
  have e := slot_add i j; have := typeSlot_pos i; have := typeSlot_pos j
  unfold ps at l
  refine .hpE (d:=d+12*(typeSlot i+typeSlot j)+116) m ?_
  have m2 := more_mem (Lev.add i j) (more_mem (Lev.add i j) m')
  simp only [Form.up,HP_ren] at m2
  refine .hpE (d:=d+12*(typeSlot i+typeSlot j)+112) (.tail _ (.tail _ (.tail _ m2))) ?_
  simp only [Eqv_up]
  let z : V (Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::g) (Lev.add i j) := .s (.s .z)
  let z' : V (Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::g) (Lev.add i j) := .z
  refine .have' (d:=d+12*(typeSlot i+typeSlot j)+111) (Eqv z z') (by have := sz_Eqv z z'; omega)
    (.mono (.pair_snd (d:=0) (p:=.s (.s (.s (.s p)))) (x:=.s (.s (.s .z))) (x':=.s .z) (by omega)
      (.tail _ (.tail _ (.tail _ (Pair.mem (Pair.mem (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _)))) (by omega)) ?_
  let X : V (Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::g) j := .s (.s (.s (.s q)))
  have r : (Emb (.right i j) (.z : V (Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::g) _) (.s X)).atV z'
      = Emb (.right i j) z' X := Emb_ren _ _ _ _
  have r0 : (Emb (.right i j) (.z : V (Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::g) _) (.s X)).atV z
      = Emb (.right i j) z X := Emb_ren _ _ _ _
  have s := sz_Emb (.right i j) (.z : V (Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::Lev.add i j::g) _) (.s X)
  refine .have' (d:=d+12*(typeSlot i+typeSlot j)+110) (Emb (.right i j) z' X) (by have := sz_Emb (.right i j) z' X; omega) ?_ ?_
  · rw [← r]
    refine .mono (.leib (d:=0) _ (by omega) (.head _) ?_) (by omega)
    rw [r0]
    exact .hyp (.tail _ (.tail _ (.tail _ (.tail _ (Emb.mem (Emb.mem (.tail _ (.head _))))))))
  · exact .mono (.emb_inj (d:=d) (.right i j) (by omega) (.head _) (.tail _ (.tail _ (.tail _ (.head _))))) (by omega)
end Prv
end FiniteTypes
