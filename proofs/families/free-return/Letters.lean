-- maxilism | CC BY 4.0 for original contributions
-- Free Return by hzyhhzy.
import Multi
import Result397

set_option autoImplicit false

namespace Letter

/-! ### Streams -/
abbrev Str (α : Type) := Nat → α
def cons {α : Type} (a : α) (s : Str α) : Str α
  | 0 => a
  | n+1 => s n
infixr:67 " ;; " => cons
def tail {α : Type} (s : Str α) : Str α := fun n => s (n+1)
def pre {α : Type} : List α → Str α → Str α
  | [], s => s
  | a::w, s => a ;; pre w s
theorem cons_eta {α : Type} (s : Str α) : s 0 ;; tail s = s := by
  funext n; cases n <;> rfl

inductive Let | d | o | z | h
  deriving DecidableEq, Repr
abbrev S := Str Let
inductive Port | B | C0 | C1 | CF | D0 | D1 | E | ES | F | KY | KZ | RW | S0 | S1 | SR | VR

structure Layout where
  stop : Nat
  rule : Multi.Rule
  port : Port → Nat
  symbol : Let → Nat

class Machine extends Layout
variable [m : Machine]

abbrev Cfg := Multi.Cfg
abbrev Act := Nat × Bool × Nat
def act (q b : Nat) : Act :=
  let x := m.rule q b
  (x%8, decide (x/8%2 = 1), x/16)
def Port.q (p : Port) : Nat := m.port p

def go (c : Cfg) : Act → Cfg
  | (w,true,t) => ⟨t, w ;; c.l, tail c.r⟩
  | (w,false,t) => ⟨t, tail c.l, c.l 0 ;; w ;; tail c.r⟩
def step (c : Cfg) : Cfg := go c (act c.q (c.r 0))

/-- Exactly n transitions, none of them from the halt state. -/
inductive Runs : Nat → Cfg → Cfg → Prop
  | nil (c) : Runs 0 c c
  | cons {n c d} : c.q < m.stop → Runs n (step c) d → Runs (n+1) c d
def Many (k : Nat) (a b : Cfg) : Prop := ∃ n, k ≤ n ∧ Runs n a b
abbrev Star := Many 0
abbrev Later := Many 1

variable {a b c : Cfg} {n k j : Nat}
theorem Runs.trans (u : Runs n a b) (v : Runs k b c) : Runs (n+k) a c := by
  induction u with
  | nil => simpa using v
  | cons h _ ih => rw [Nat.succ_add]; exact .cons h (ih v)
theorem Many.trans (u : Many k a b) (v : Many j b c) : Many (k+j) a c := by
  obtain ⟨x,hx,r⟩ := u
  obtain ⟨y,hy,s⟩ := v
  exact ⟨x+y, Nat.add_le_add hx hy, r.trans s⟩
theorem Many.weaken (u : Many k a b) (h : j ≤ k) : Many j a b := by
  obtain ⟨x,hx,r⟩ := u
  exact ⟨x, Nat.le_trans h hx, r⟩
theorem Star.refl (a : Cfg) : Star a a := ⟨0, Nat.le_refl _, .nil a⟩
theorem Many.s (u : Many k a b) : Star a b := u.weaken (Nat.zero_le _)
theorem Star.t (u : Star a b) (v : Star b c) : Star a c := Many.trans u v
/-- A nonempty run followed by a star is nonempty. -/
theorem Later.t (u : Later a b) (v : Star b c) : Later a c := Many.trans u v

/-! ### Finite window runs, lifted to the infinite tape -/
/-- Runs inside a window. Exit to the right: (true, state, cells left of the head, nearest first).
    Exit to the left: (false, state, the window from left to right). -/
def fin : Nat → Nat → List Nat → List Nat → Option (Bool × Nat × List Nat)
  | 0, _, _, _ => none
  | _+1, _, _, [] => none
  | f+1, q, L, b::R =>
    if ¬ q < m.stop then none else
    match act q b with
    | (w,true,t) => match R with
      | [] => some (true,t,w::L)
      | x::R => fin f t (w::L) (x::R)
    | (w,false,t) => match L with
      | [] => some (false,t,w::R)
      | x::L => fin f t L (x::w::R)

def exitCfg (l r : Str Nat) : Bool × Nat × List Nat → Cfg
  | (true,t,X) => ⟨t, pre X l, r⟩
  | (false,t,X) => ⟨t, tail l, l 0 ;; pre X r⟩

theorem one (h : a.q < m.stop) : Later a (step a) := ⟨1, Nat.le_refl _, .cons h (.nil _)⟩

theorem fin_sound (l r : Str Nat) : ∀ (f q : Nat) (L R : List Nat) (o : Bool × Nat × List Nat),
    fin f q L R = some o → Later ⟨q, pre L l, pre R r⟩ (exitCfg l r o) := by
  intro f
  induction f with
  | zero => intro q L R o h; cases h
  | succ f ih =>
    intro q L R o h
    cases R with
    | nil => cases h
    | cons b R =>
      rw [fin] at h
      by_cases hq : ¬ q < m.stop
      · rw [ite_eq_left hq] at h; cases h
      rw [ite_eq_right hq] at h
      have s := one (a := ⟨q, pre L l, pre (b::R) r⟩) (Classical.byContradiction hq)
      have e : step ⟨q, pre L l, pre (b::R) r⟩ = go ⟨q, pre L l, pre (b::R) r⟩ (act q b) := rfl
      rw [e] at s
      generalize act q b = m at h s
      obtain ⟨w,d,t⟩ := m
      cases d with
      | true =>
        cases R with
        | nil => cases h; exact s
        | cons x R => exact s.t (ih t (w::L) (x::R) o h).s
      | false =>
        cases L with
        | nil => cases h; exact s
        | cons x L => exact s.t (ih t L (x::w::R) o h).s

def cr (w : S) : Str Nat := fun i => m.symbol (w i)
abbrev cl := cr
def crw (w : List Let) : List Nat := w.map m.symbol
abbrev clw := crw
theorem cr_cons (l : Let) (w : S) : cr (l ;; w) = m.symbol l ;; cr w := by
  funext i
  cases i <;> rfl
theorem cr_pre (w : List Let) (s : S) : cr (pre w s) = pre (crw w) (cr s) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [pre,crw,List.map_cons,cr_cons,ih]
theorem cl_pre (w : List Let) (s : S) : cl (pre w s) = pre (clw w) (cl s) := cr_pre w s
def Port.lf : Port → Bool
  | .C0 | .C1 | .F | .RW | .S0 | .S1 => true
  | _ => false
def at_ (p : Port) (l r : S) : Cfg :=
  if p.lf then ⟨p.q, tail (cl l), cl l 0 ;; cr r⟩ else ⟨p.q, cl l, cr r⟩

/-- Checks one window on the literal table: letters A (nearest first) left of the boundary and
    B right of it become A' and B'. -/
def chk (p : Port) (A B : List Let) (p' : Port) (A' B' : List Let) : Bool :=
  (if p.lf then
    match clw A with
    | [] => false
    | c::L => fin 40 p.q L (c :: crw B) = some (if p'.lf then (false,p'.q,crw B') else (true,p'.q,clw A'))
   else fin 40 p.q (clw A) (crw B) = some (if p'.lf then (false,p'.q,crw B') else (true,p'.q,clw A')))
  && (if p'.lf then A' = [] else B' = [])

theorem win (p : Port) (A B : List Let) (p' : Port) (A' B' : List Let) (h : chk p A B p' A' B' = true)
    (l r : S) : Later (at_ p (pre A l) (pre B r)) (at_ p' (pre A' l) (pre B' r)) := by
  have out : ∀ {x y}, fin 40 p.q x y = some (if p'.lf then (false,p'.q,crw B') else (true,p'.q,clw A')) →
      (if p'.lf then A' = [] else B' = []) →
      Later ⟨p.q, pre x (cl l), pre y (cr r)⟩ (at_ p' (pre A' l) (pre B' r)) := by
    intro x y e g
    have s := fin_sound (cl l) (cr r) _ _ _ _ _ e
    unfold at_
    cases hp : p'.lf with
    | true =>
      rw [hp] at s g; simp only [ite_true] at s g ⊢
      subst g; rw [cr_pre]; exact s
    | false =>
      rw [hp] at s g; simp only [Bool.false_eq_true, ite_false] at s g ⊢
      subst g; rw [cl_pre]; exact s
  unfold chk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h,g⟩ := h
  have g : (if p'.lf then A' = [] else B' = []) := by simpa using g
  show Later (if p.lf then ⟨p.q, tail (cl (pre A l)), cl (pre A l) 0 ;; cr (pre B r)⟩
    else ⟨p.q, cl (pre A l), cr (pre B r)⟩) _
  cases hp : p.lf with
  | false =>
    rw [hp] at h; simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at h ⊢
    rw [cl_pre,cr_pre]; exact out h g
  | true =>
    rw [hp] at h; simp only [ite_true] at h ⊢
    rw [cl_pre,cr_pre]
    cases hA : clw A with
    | nil => rw [hA] at h; cases h
    | cons c L =>
      rw [hA] at h; simp only [decide_eq_true_eq] at h
      exact out h g

class Checked [m : Machine] : Prop where
  check0 : chk .B [] [.h] .E [.z] [] = true
  check1 : chk .B [.h] [.d] .RW [] [.z,.d] = true
  check2 : chk .B [] [.z] .B [.z] [] = true
  check3 : chk .B [.z] [.d] .S0 [] [.z,.d] = true
  check4 : chk .B [] [.o] .B [.o] [] = true
  check5 : chk .C0 [.h] [] .S0 [] [.h] = true
  check6 : chk .C0 [.z] [] .C0 [] [.z] = true
  check7 : chk .C0 [.o] [] .C0 [] [.o] = true
  check8 : chk .C1 [.h] [] .S1 [] [.h] = true
  check9 : chk .C1 [.z] [] .C1 [] [.z] = true
  check10 : chk .C1 [.o] [] .C1 [] [.o] = true
  check11 : chk .CF [] [.h] .B [.h] [] = true
  check12 : chk .CF [] [.d,.h] .C0 [] [.z,.h] = true
  check13 : chk .CF [] [.d,.z] .C0 [] [.z,.d] = true
  check14 : chk .CF [] [.d,.o] .C1 [] [.o,.d] = true
  check15 : chk .CF [] [.z] .CF [.z] [] = true
  check16 : chk .CF [] [.o] .CF [.o] [] = true
  check17 : chk .D0 [] [.o,.z,.z,.o] .E [.d,.h,.d,.d] [] = true
  check18 : chk .D0 [] [.o,.z,.o,.z] .VR [.z,.o,.d,.d] [] = true
  check19 : chk .D0 [] [.o,.o,.z,.z] .E [.d,.z,.d,.d] [] = true
  check20 : chk .D0 [] [.o,.o,.o,.z,.z] .E [.d,.z,.h,.d,.d] [] = true
  check21 : chk .E [.d] [.d] .E [.d,.o] [] = true
  check22 : chk .E [] [.z] .F [] [.h] = true
  check23 : chk .E [.z] [.d] .E [.d,.z] [] = true
  check24 : chk .E [] [.o] .E [.h] [] = true
  check25 : chk .ES [] [.h] .S0 [] [.o] = true
  check26 : chk .ES [] [.z] .ES [.z] [] = true
  check27 : chk .ES [] [.o] .ES [.o] [] = true
  check28 : chk .F [.h] [] .B [.o] [] = true
  check29 : chk .F [.d,.h] [] .KZ [.h,.z] [] = true
  check30 : chk .F [.d,.z,.h] [] .KY [.d,.z,.d] [] = true
  check31 : chk .F [.d,.d] [] .KY [.d,.h] [] = true
  check32 : chk .F [.d,.z,.d] [] .ES [.h,.d,.d] [] = true
  check33 : chk .F [.z] [] .F [] [.z] = true
  check34 : chk .F [.d,.z,.z] [] .C0 [] [.z,.z,.d] = true
  check35 : chk .F [.o] [] .F [] [.o] = true
  check36 : chk .F [.d,.o] [] .KY [.d,.o] [] = true
  check37 : chk .KY [.d,.h] [.h] .E [.d,.h,.z] [] = true
  check38 : chk .KY [] [.z] .KY [.z] [] = true
  check39 : chk .KY [.z] [.h] .S0 [] [.h,.d] = true
  check40 : chk .KY [] [.o] .KY [.o] [] = true
  check41 : chk .KZ [] [.h] .B [.h] [] = true
  check42 : chk .KZ [] [.z] .KZ [.h] [] = true
  check43 : chk .KZ [] [.o] .KZ [.h] [] = true
  check44 : chk .RW [.h] [] .B [.h] [] = true
  check45 : chk .RW [.d] [] .D0 [.d] [] = true
  check46 : chk .RW [.z] [] .RW [] [.z] = true
  check47 : chk .RW [.o] [] .RW [] [.o] = true
  check48 : chk .S0 [.h] [] .RW [] [.z] = true
  check49 : chk .S0 [.z] [] .S0 [] [.z] = true
  check50 : chk .S0 [.o] [] .S1 [] [.z] = true
  check51 : chk .S1 [.h] [] .RW [] [.o] = true
  check52 : chk .S1 [.d,.h] [] .SR [.o,.z] [] = true
  check53 : chk .S1 [.d,.d] [] .SR [.o,.d] [] = true
  check54 : chk .S1 [.z] [] .S0 [] [.o] = true
  check55 : chk .S1 [.d,.z] [] .KY [.o,.d] [] = true
  check56 : chk .S1 [.o] [] .S1 [] [.o] = true
  check57 : chk .S1 [.d,.o] [] .B [.o,.o] [] = true
  check58 : chk .SR [] [.h,.d] .E [.d,.h] [] = true
  check59 : chk .SR [] [.h,.o] .CF [.o,.h] [] = true
  check60 : chk .SR [] [.z] .SR [.z] [] = true
  check61 : chk .SR [] [.o] .SR [.o] [] = true
  check62 : chk .VR [] [.z,.o] .E [.d,.d] [] = true
  check63 : chk .VR [] [.o,.z] .VR [.z,.o] [] = true
  check64 : chk .D0 [] [.z] .D1 [.d] [] = true
  check65 : chk .D1 [] [.z] .D1 [.d] [] = true
  check66 : chk .D1 [] [.o] .D0 [.d] [] = true

  endState : Port.D1.q < m.stop
  halt : (act Port.D1.q (m.symbol .d)).2.2 = m.stop

variable [v : Checked]
include v
/-! ### The windows. Port, letters read. `d o z h` stand for `. 1 0 #`. -/
theorem wB_h (l r : S) : Later (at_ .B l (.h ;; r)) (at_ .E (.z ;; l) r) :=
  win .B [] [.h] .E [.z] [] v.check0 l r
theorem wB_hd (l r : S) : Later (at_ .B (.h ;; l) (.d ;; r)) (at_ .RW l (.z ;; .d ;; r)) :=
  win .B [.h] [.d] .RW [] [.z,.d] v.check1 l r
theorem wB_z (l r : S) : Later (at_ .B l (.z ;; r)) (at_ .B (.z ;; l) r) :=
  win .B [] [.z] .B [.z] [] v.check2 l r
theorem wB_zd (l r : S) : Later (at_ .B (.z ;; l) (.d ;; r)) (at_ .S0 l (.z ;; .d ;; r)) :=
  win .B [.z] [.d] .S0 [] [.z,.d] v.check3 l r
theorem wB_o (l r : S) : Later (at_ .B l (.o ;; r)) (at_ .B (.o ;; l) r) :=
  win .B [] [.o] .B [.o] [] v.check4 l r
theorem wC0_h (l r : S) : Later (at_ .C0 (.h ;; l) r) (at_ .S0 l (.h ;; r)) :=
  win .C0 [.h] [] .S0 [] [.h] v.check5 l r
theorem wC0_z (l r : S) : Later (at_ .C0 (.z ;; l) r) (at_ .C0 l (.z ;; r)) :=
  win .C0 [.z] [] .C0 [] [.z] v.check6 l r
theorem wC0_o (l r : S) : Later (at_ .C0 (.o ;; l) r) (at_ .C0 l (.o ;; r)) :=
  win .C0 [.o] [] .C0 [] [.o] v.check7 l r
theorem wC1_h (l r : S) : Later (at_ .C1 (.h ;; l) r) (at_ .S1 l (.h ;; r)) :=
  win .C1 [.h] [] .S1 [] [.h] v.check8 l r
theorem wC1_z (l r : S) : Later (at_ .C1 (.z ;; l) r) (at_ .C1 l (.z ;; r)) :=
  win .C1 [.z] [] .C1 [] [.z] v.check9 l r
theorem wC1_o (l r : S) : Later (at_ .C1 (.o ;; l) r) (at_ .C1 l (.o ;; r)) :=
  win .C1 [.o] [] .C1 [] [.o] v.check10 l r
theorem wCF_h (l r : S) : Later (at_ .CF l (.h ;; r)) (at_ .B (.h ;; l) r) :=
  win .CF [] [.h] .B [.h] [] v.check11 l r
theorem wCF_dh (l r : S) : Later (at_ .CF l (.d ;; .h ;; r)) (at_ .C0 l (.z ;; .h ;; r)) :=
  win .CF [] [.d,.h] .C0 [] [.z,.h] v.check12 l r
theorem wCF_dz (l r : S) : Later (at_ .CF l (.d ;; .z ;; r)) (at_ .C0 l (.z ;; .d ;; r)) :=
  win .CF [] [.d,.z] .C0 [] [.z,.d] v.check13 l r
theorem wCF_do (l r : S) : Later (at_ .CF l (.d ;; .o ;; r)) (at_ .C1 l (.o ;; .d ;; r)) :=
  win .CF [] [.d,.o] .C1 [] [.o,.d] v.check14 l r
theorem wCF_z (l r : S) : Later (at_ .CF l (.z ;; r)) (at_ .CF (.z ;; l) r) :=
  win .CF [] [.z] .CF [.z] [] v.check15 l r
theorem wCF_o (l r : S) : Later (at_ .CF l (.o ;; r)) (at_ .CF (.o ;; l) r) :=
  win .CF [] [.o] .CF [.o] [] v.check16 l r
theorem wD0_ozzo (l r : S) : Later (at_ .D0 l (.o ;; .z ;; .z ;; .o ;; r)) (at_ .E (.d ;; .h ;; .d ;; .d ;; l) r) :=
  win .D0 [] [.o,.z,.z,.o] .E [.d,.h,.d,.d] [] v.check17 l r
theorem wD0_ozoz (l r : S) : Later (at_ .D0 l (.o ;; .z ;; .o ;; .z ;; r)) (at_ .VR (.z ;; .o ;; .d ;; .d ;; l) r) :=
  win .D0 [] [.o,.z,.o,.z] .VR [.z,.o,.d,.d] [] v.check18 l r
theorem wD0_oozz (l r : S) : Later (at_ .D0 l (.o ;; .o ;; .z ;; .z ;; r)) (at_ .E (.d ;; .z ;; .d ;; .d ;; l) r) :=
  win .D0 [] [.o,.o,.z,.z] .E [.d,.z,.d,.d] [] v.check19 l r
theorem wD0_ooozz (l r : S) : Later (at_ .D0 l (.o ;; .o ;; .o ;; .z ;; .z ;; r)) (at_ .E (.d ;; .z ;; .h ;; .d ;; .d ;; l) r) :=
  win .D0 [] [.o,.o,.o,.z,.z] .E [.d,.z,.h,.d,.d] [] v.check20 l r
theorem wE_dd (l r : S) : Later (at_ .E (.d ;; l) (.d ;; r)) (at_ .E (.d ;; .o ;; l) r) :=
  win .E [.d] [.d] .E [.d,.o] [] v.check21 l r
theorem wE_z (l r : S) : Later (at_ .E l (.z ;; r)) (at_ .F l (.h ;; r)) :=
  win .E [] [.z] .F [] [.h] v.check22 l r
theorem wE_zd (l r : S) : Later (at_ .E (.z ;; l) (.d ;; r)) (at_ .E (.d ;; .z ;; l) r) :=
  win .E [.z] [.d] .E [.d,.z] [] v.check23 l r
theorem wE_o (l r : S) : Later (at_ .E l (.o ;; r)) (at_ .E (.h ;; l) r) :=
  win .E [] [.o] .E [.h] [] v.check24 l r
theorem wES_h (l r : S) : Later (at_ .ES l (.h ;; r)) (at_ .S0 l (.o ;; r)) :=
  win .ES [] [.h] .S0 [] [.o] v.check25 l r
theorem wES_z (l r : S) : Later (at_ .ES l (.z ;; r)) (at_ .ES (.z ;; l) r) :=
  win .ES [] [.z] .ES [.z] [] v.check26 l r
theorem wES_o (l r : S) : Later (at_ .ES l (.o ;; r)) (at_ .ES (.o ;; l) r) :=
  win .ES [] [.o] .ES [.o] [] v.check27 l r
theorem wF_h (l r : S) : Later (at_ .F (.h ;; l) r) (at_ .B (.o ;; l) r) :=
  win .F [.h] [] .B [.o] [] v.check28 l r
theorem wF_hd (l r : S) : Later (at_ .F (.d ;; .h ;; l) r) (at_ .KZ (.h ;; .z ;; l) r) :=
  win .F [.d,.h] [] .KZ [.h,.z] [] v.check29 l r
theorem wF_hzd (l r : S) : Later (at_ .F (.d ;; .z ;; .h ;; l) r) (at_ .KY (.d ;; .z ;; .d ;; l) r) :=
  win .F [.d,.z,.h] [] .KY [.d,.z,.d] [] v.check30 l r
theorem wF_dd (l r : S) : Later (at_ .F (.d ;; .d ;; l) r) (at_ .KY (.d ;; .h ;; l) r) :=
  win .F [.d,.d] [] .KY [.d,.h] [] v.check31 l r
theorem wF_dzd (l r : S) : Later (at_ .F (.d ;; .z ;; .d ;; l) r) (at_ .ES (.h ;; .d ;; .d ;; l) r) :=
  win .F [.d,.z,.d] [] .ES [.h,.d,.d] [] v.check32 l r
theorem wF_z (l r : S) : Later (at_ .F (.z ;; l) r) (at_ .F l (.z ;; r)) :=
  win .F [.z] [] .F [] [.z] v.check33 l r
theorem wF_zzd (l r : S) : Later (at_ .F (.d ;; .z ;; .z ;; l) r) (at_ .C0 l (.z ;; .z ;; .d ;; r)) :=
  win .F [.d,.z,.z] [] .C0 [] [.z,.z,.d] v.check34 l r
theorem wF_o (l r : S) : Later (at_ .F (.o ;; l) r) (at_ .F l (.o ;; r)) :=
  win .F [.o] [] .F [] [.o] v.check35 l r
theorem wF_od (l r : S) : Later (at_ .F (.d ;; .o ;; l) r) (at_ .KY (.d ;; .o ;; l) r) :=
  win .F [.d,.o] [] .KY [.d,.o] [] v.check36 l r
theorem wKY_hdh (l r : S) : Later (at_ .KY (.d ;; .h ;; l) (.h ;; r)) (at_ .E (.d ;; .h ;; .z ;; l) r) :=
  win .KY [.d,.h] [.h] .E [.d,.h,.z] [] v.check37 l r
theorem wKY_z (l r : S) : Later (at_ .KY l (.z ;; r)) (at_ .KY (.z ;; l) r) :=
  win .KY [] [.z] .KY [.z] [] v.check38 l r
theorem wKY_zh (l r : S) : Later (at_ .KY (.z ;; l) (.h ;; r)) (at_ .S0 l (.h ;; .d ;; r)) :=
  win .KY [.z] [.h] .S0 [] [.h,.d] v.check39 l r
theorem wKY_o (l r : S) : Later (at_ .KY l (.o ;; r)) (at_ .KY (.o ;; l) r) :=
  win .KY [] [.o] .KY [.o] [] v.check40 l r
theorem wKZ_h (l r : S) : Later (at_ .KZ l (.h ;; r)) (at_ .B (.h ;; l) r) :=
  win .KZ [] [.h] .B [.h] [] v.check41 l r
theorem wKZ_z (l r : S) : Later (at_ .KZ l (.z ;; r)) (at_ .KZ (.h ;; l) r) :=
  win .KZ [] [.z] .KZ [.h] [] v.check42 l r
theorem wKZ_o (l r : S) : Later (at_ .KZ l (.o ;; r)) (at_ .KZ (.h ;; l) r) :=
  win .KZ [] [.o] .KZ [.h] [] v.check43 l r
theorem wRW_h (l r : S) : Later (at_ .RW (.h ;; l) r) (at_ .B (.h ;; l) r) :=
  win .RW [.h] [] .B [.h] [] v.check44 l r
theorem wRW_d (l r : S) : Later (at_ .RW (.d ;; l) r) (at_ .D0 (.d ;; l) r) :=
  win .RW [.d] [] .D0 [.d] [] v.check45 l r
theorem wRW_z (l r : S) : Later (at_ .RW (.z ;; l) r) (at_ .RW l (.z ;; r)) :=
  win .RW [.z] [] .RW [] [.z] v.check46 l r
theorem wRW_o (l r : S) : Later (at_ .RW (.o ;; l) r) (at_ .RW l (.o ;; r)) :=
  win .RW [.o] [] .RW [] [.o] v.check47 l r
theorem wS0_h (l r : S) : Later (at_ .S0 (.h ;; l) r) (at_ .RW l (.z ;; r)) :=
  win .S0 [.h] [] .RW [] [.z] v.check48 l r
theorem wS0_z (l r : S) : Later (at_ .S0 (.z ;; l) r) (at_ .S0 l (.z ;; r)) :=
  win .S0 [.z] [] .S0 [] [.z] v.check49 l r
theorem wS0_o (l r : S) : Later (at_ .S0 (.o ;; l) r) (at_ .S1 l (.z ;; r)) :=
  win .S0 [.o] [] .S1 [] [.z] v.check50 l r
theorem wS1_h (l r : S) : Later (at_ .S1 (.h ;; l) r) (at_ .RW l (.o ;; r)) :=
  win .S1 [.h] [] .RW [] [.o] v.check51 l r
theorem wS1_hd (l r : S) : Later (at_ .S1 (.d ;; .h ;; l) r) (at_ .SR (.o ;; .z ;; l) r) :=
  win .S1 [.d,.h] [] .SR [.o,.z] [] v.check52 l r
theorem wS1_dd (l r : S) : Later (at_ .S1 (.d ;; .d ;; l) r) (at_ .SR (.o ;; .d ;; l) r) :=
  win .S1 [.d,.d] [] .SR [.o,.d] [] v.check53 l r
theorem wS1_z (l r : S) : Later (at_ .S1 (.z ;; l) r) (at_ .S0 l (.o ;; r)) :=
  win .S1 [.z] [] .S0 [] [.o] v.check54 l r
theorem wS1_zd (l r : S) : Later (at_ .S1 (.d ;; .z ;; l) r) (at_ .KY (.o ;; .d ;; l) r) :=
  win .S1 [.d,.z] [] .KY [.o,.d] [] v.check55 l r
theorem wS1_o (l r : S) : Later (at_ .S1 (.o ;; l) r) (at_ .S1 l (.o ;; r)) :=
  win .S1 [.o] [] .S1 [] [.o] v.check56 l r
theorem wS1_od (l r : S) : Later (at_ .S1 (.d ;; .o ;; l) r) (at_ .B (.o ;; .o ;; l) r) :=
  win .S1 [.d,.o] [] .B [.o,.o] [] v.check57 l r
theorem wSR_hd (l r : S) : Later (at_ .SR l (.h ;; .d ;; r)) (at_ .E (.d ;; .h ;; l) r) :=
  win .SR [] [.h,.d] .E [.d,.h] [] v.check58 l r
theorem wSR_ho (l r : S) : Later (at_ .SR l (.h ;; .o ;; r)) (at_ .CF (.o ;; .h ;; l) r) :=
  win .SR [] [.h,.o] .CF [.o,.h] [] v.check59 l r
theorem wSR_z (l r : S) : Later (at_ .SR l (.z ;; r)) (at_ .SR (.z ;; l) r) :=
  win .SR [] [.z] .SR [.z] [] v.check60 l r
theorem wSR_o (l r : S) : Later (at_ .SR l (.o ;; r)) (at_ .SR (.o ;; l) r) :=
  win .SR [] [.o] .SR [.o] [] v.check61 l r
theorem wVR_zo (l r : S) : Later (at_ .VR l (.z ;; .o ;; r)) (at_ .E (.d ;; .d ;; l) r) :=
  win .VR [] [.z,.o] .E [.d,.d] [] v.check62 l r
theorem wVR_oz (l r : S) : Later (at_ .VR l (.o ;; .z ;; r)) (at_ .VR (.z ;; .o ;; l) r) :=
  win .VR [] [.o,.z] .VR [.z,.o] [] v.check63 l r
theorem wD0_z (l r : S) : Later (at_ .D0 l (.z ;; r)) (at_ .D1 (.d ;; l) r) :=
  win .D0 [] [.z] .D1 [.d] [] v.check64 l r
theorem wD1_z (l r : S) : Later (at_ .D1 l (.z ;; r)) (at_ .D1 (.d ;; l) r) :=
  win .D1 [] [.z] .D1 [.d] [] v.check65 l r
theorem wD1_o (l r : S) : Later (at_ .D1 l (.o ;; r)) (at_ .D0 (.d ;; l) r) :=
  win .D1 [] [.o] .D0 [.d] [] v.check66 l r

theorem wD1_halt (l r : S) : ∃ c, Runs 1 (at_ .D1 l (.d ;; r)) c ∧ c.q = m.stop := by
  refine ⟨step (at_ .D1 l (.d ;; r)), .cons v.endState (.nil _), ?_⟩
  change (go _ (act Port.D1.q (m.symbol .d))).q = m.stop
  generalize he : act Port.D1.q (m.symbol .d) = t
  have e := v.halt
  rw [he] at e
  obtain ⟨w,b,p⟩ := t
  cases b <;> exact e
end Letter

/- A tree is a leaf 0 or a node 1 followed by its two subtrees.
   The evaluator works on the preorder encoding. -/
namespace Letter
variable [m : Machine] [v : Checked]

/-! ### Words over 1 (true) and 0 (false) -/
def lt : Bool → Let | true => .o | false => .z
def rb : List Bool → S → S
  | [], r => r
  | b::w, r => lt b ;; rb w r
/-- The word w, read from left to right, to the left of the boundary. -/
def lb : List Bool → S → S
  | [], l => l
  | b::w, l => lb w (lt b ;; l)
omit m v in
theorem rb_app (u v : List Bool) (r : S) : rb (u++v) r = rb u (rb v r) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append,rb,ih]
omit m v in
theorem lb_app (u v : List Bool) (l : S) : lb (u++v) l = lb v (lb u l) := by
  induction u generalizing l with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append,lb,ih]
def bl : S := fun _ => .d
omit m v in
theorem bl_eq : .d ;; bl = bl := by funext n; cases n <;> rfl

omit v in
theorem passR (p : Port) (h : ∀ b l r, Later (at_ p l (lt b ;; r)) (at_ p (lt b ;; l) r))
    (w : List Bool) (l r : S) : Star (at_ p l (rb w r)) (at_ p (lb w l) r) := by
  induction w generalizing l with
  | nil => exact .refl _
  | cons b w ih => exact (h b l _).s.t (ih _)
omit v in
theorem passL (p : Port) (h : ∀ b l r, Later (at_ p (lt b ;; l) r) (at_ p l (lt b ;; r)))
    (w : List Bool) (l r : S) : Star (at_ p (lb w l) r) (at_ p l (rb w r)) := by
  induction w generalizing l with
  | nil => exact .refl _
  | cons b w ih => exact (ih _).t (h b l _).s

theorem pB (w : List Bool) (l r : S) : Star (at_ .B l (rb w r)) (at_ .B (lb w l) r) :=
  passR .B (fun b l r => by cases b; exact wB_z l r; exact wB_o l r) w l r
theorem pKY (w : List Bool) (l r : S) : Star (at_ .KY l (rb w r)) (at_ .KY (lb w l) r) :=
  passR .KY (fun b l r => by cases b; exact wKY_z l r; exact wKY_o l r) w l r
theorem pCF (w : List Bool) (l r : S) : Star (at_ .CF l (rb w r)) (at_ .CF (lb w l) r) :=
  passR .CF (fun b l r => by cases b; exact wCF_z l r; exact wCF_o l r) w l r
theorem pES (w : List Bool) (l r : S) : Star (at_ .ES l (rb w r)) (at_ .ES (lb w l) r) :=
  passR .ES (fun b l r => by cases b; exact wES_z l r; exact wES_o l r) w l r
theorem pSR (w : List Bool) (l r : S) : Star (at_ .SR l (rb w r)) (at_ .SR (lb w l) r) :=
  passR .SR (fun b l r => by cases b; exact wSR_z l r; exact wSR_o l r) w l r
theorem pF (w : List Bool) (l r : S) : Star (at_ .F (lb w l) r) (at_ .F l (rb w r)) :=
  passL .F (fun b l r => by cases b; exact wF_z l r; exact wF_o l r) w l r
theorem pRW (w : List Bool) (l r : S) : Star (at_ .RW (lb w l) r) (at_ .RW l (rb w r)) :=
  passL .RW (fun b l r => by cases b; exact wRW_z l r; exact wRW_o l r) w l r
def cz : Bool → Port | true => .C1 | false => .C0
def sh : Bool → Port | true => .S1 | false => .S0
theorem pC (c : Bool) (w : List Bool) (l r : S) : Star (at_ (cz c) (lb w l) r) (at_ (cz c) l (rb w r)) := by
  refine passL (cz c) (fun b l r => ?_) w l r
  cases c <;> cases b
  · exact wC0_z l r
  · exact wC0_o l r
  · exact wC1_z l r
  · exact wC1_o l r

/-- Shifting a word left by one letter: the carry c enters at the right end. -/
theorem shift (w : List Bool) (c a : Bool) (u : List Bool) (l r : S) (h : w ++ [c] = a :: u) :
    Star (at_ (sh c) (lb w l) r) (at_ (sh a) l (rb u r)) := by
  induction w generalizing l a u with
  | nil => cases h; exact .refl _
  | cons b w ih =>
    have h : b :: (w ++ [c]) = a :: u := h
    obtain ⟨h1,h2⟩ := List.cons.inj h
    rw [← h1,← h2]
    obtain ⟨a',u',e⟩ : ∃ a' u', w ++ [c] = a' :: u' := by
      cases w with
      | nil => exact ⟨_,_,rfl⟩
      | cons x w => exact ⟨_,_,rfl⟩
    rw [e]
    refine (ih a' u' (lt b ;; l) e).t ?_
    exact (show Later (at_ (sh a') (lt b ;; l) (rb u' r)) (at_ (sh b) l (lt a' ;; rb u' r)) by
      cases a' <;> cases b
      · exact wS0_z _ _
      · exact wS0_o _ _
      · exact wS1_z _ _
      · exact wS1_o _ _).s

/-! ### Trees in preorder. The balance argument is the induction on the tree. -/
inductive Tr | z | n (a b : Tr)
/-- The code without its last letter 0: a balanced word. -/
def bd : Tr → List Bool
  | .z => []
  | .n a b => true :: (bd a ++ false :: bd b)
def code (t : Tr) : List Bool := bd t ++ [false]
omit m v in
theorem code_z : code .z = [false] := rfl
omit m v in
theorem code_n (a b : Tr) : code (.n a b) = true :: (code a ++ code b) := by simp [code,bd]
omit m v in
/-- Self-delimiting: a code is never a proper prefix situation, whatever follows. -/
theorem code_prefix (t : Tr) : ∀ (u : Tr) (r s : List Bool), code t ++ r = code u ++ s → t = u ∧ r = s := by
  induction t with
  | z => intro u r s h; cases u with
    | z => exact ⟨rfl, by simpa [code,bd] using h⟩
    | n a b => simp [code,bd] at h
  | n a b ih jh => intro u r s h; cases u with
    | z => simp [code,bd] at h
    | n c d =>
      rw [code_n,code_n] at h
      simp only [List.cons_append,List.append_assoc,List.cons.injEq,true_and] at h
      obtain ⟨h1,h2⟩ := ih _ _ _ h
      obtain ⟨h3,h4⟩ := jh _ _ _ h2
      exact ⟨by rw [h1,h3],h4⟩
omit m v in
theorem bd_shape (b : Tr) : ∀ a, ∃ w, bd (.n a b) = true :: (w ++ [false]) := by
  induction b with
  | z => intro a; exact ⟨bd a, rfl⟩
  | n c d _ ih =>
    intro a; obtain ⟨w,e⟩ := ih c
    exact ⟨bd a ++ false :: true :: w, by rw [bd,e]; simp⟩

theorem E_bd (t : Tr) (l r : S) : Star (at_ .E l (rb (bd t) r)) (at_ .E (lb (bd t) l) r) := by
  induction t generalizing l r with
  | z => exact .refl _
  | n a b ih jh =>
    simp only [bd,rb,rb_app,lb,lb_app]
    refine (wE_o l _).s.t ?_
    refine (ih _ _).t ?_
    refine (wE_z _ _).s.t ?_
    refine (pF _ _ _).t ?_
    refine (wF_h _ _).s.t ?_
    refine (pB _ _ _).t ?_
    refine (wB_h _ _).s.t ?_
    exact jh _ _
/-- The scanner. From the left end of one coded object the head finds its last letter, marks it
    with `#`, restores all other letters and returns to the left end. -/
theorem scan (t : Tr) (l r : S) : Later (at_ .E l (rb (code t) r)) (at_ .F l (rb (bd t) (.h ;; r))) := by
  rw [code,rb_app]
  exact Many.trans (E_bd t l _) (Later.t (wE_z _ _) (pF _ _ _))

/-! ### Shifts next to a separator -/
theorem ky (w : List Bool) (l r : S) :
    Star (at_ .KY (.o ;; l) (rb (w ++ [false]) (.h ;; r)))
      (at_ .S1 l (rb (w ++ [false]) (.h ;; .d ;; r))) := by
  refine (pKY _ _ _).t ?_
  rw [lb_app]
  refine (wKY_zh _ _).s.t ?_
  exact shift (true :: w) false true (w ++ [false]) l _ rfl
theorem ky' (w : List Bool) (l r : S) :
    Star (at_ .KY l (rb (true :: (w ++ [false])) (.h ;; r)))
      (at_ .S1 l (rb (w ++ [false]) (.h ;; .d ;; r))) :=
  (wKY_o l _).s.t (ky w l r)

/-- Deleting the separator nearest to the right end. A new letter 0 appears at the end:
    this is where the two modified B windows create a further marker. -/
def Z0 (s : List Bool) : Prop := s = [] ∨ ∃ w, s = w ++ [false]
omit m v in
theorem Z0.snoc (s : List Bool) : Z0 (s ++ [false]) := .inr ⟨s,rfl⟩
omit m v in
theorem Z0.app {s : List Bool} (u : List Bool) (h : Z0 s) (hu : Z0 u) : Z0 (u ++ s) := by
  rcases h with rfl | ⟨w,rfl⟩
  · simpa using hu
  · exact .inr ⟨u ++ w, by simp⟩
omit m v in
theorem Z0.cd (t : Tr) : Z0 (code t) := .inr ⟨_,rfl⟩
theorem del {s : List Bool} (h : Z0 s) (l : S) :
    Star (at_ .B (.h ;; l) (rb s bl)) (at_ .RW l (rb (s ++ [false]) bl)) := by
  rcases h with rfl | ⟨w,rfl⟩
  · have e := (wB_hd l bl).s
    rw [bl_eq] at e; exact e
  · refine (pB _ _ _).t ?_
    rw [lb_app]
    have e := (wB_zd (lb w (.h ;; l)) bl).s
    rw [bl_eq] at e
    refine e.t ?_
    obtain ⟨a,u,k⟩ : ∃ a u, w ++ [false] = a :: u := by
      cases w with
      | nil => exact ⟨_,_,rfl⟩
      | cons x w => exact ⟨_,_,rfl⟩
    refine (shift w false a u _ _ k).t ?_
    rw [k]
    simp only [List.cons_append,rb,rb_app]
    cases a
    · exact (wS0_h _ _).s
    · exact (wS1_h _ _).s

/-! ### Wiping one object: every letter becomes `#`, then all marks are deleted -/
def hs : Nat → S → S
  | 0, l => l
  | n+1, l => .h ;; hs n l
omit m v in
theorem hs_comm (n : Nat) (l : S) : hs n (.h ;; l) = .h ;; hs n l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [hs,ih]
theorem pKZ (w : List Bool) (l r : S) : Star (at_ .KZ l (rb w r)) (at_ .KZ (hs w.length l) r) := by
  induction w generalizing l with
  | nil => exact .refl _
  | cons b w ih =>
    have e : Later (at_ .KZ l (lt b ;; rb w r)) (at_ .KZ (.h ;; l) (rb w r)) := by
      cases b
      · exact wKZ_z _ _
      · exact wKZ_o _ _
    have k := e.s.t (ih _)
    rw [hs_comm] at k; exact k
theorem wipe (n : Nat) (l : S) : ∀ {s : List Bool}, Z0 s →
    Star (at_ .B (hs (n+1) l) (rb s bl)) (at_ .RW l (rb (s ++ List.replicate (n+1) false) bl)) := by
  induction n with
  | zero => intro s h; exact del h l
  | succ n ih =>
    intro s h
    refine (del h _).t ?_
    refine (wRW_h _ _).s.t ?_
    have k := ih (Z0.snoc s)
    rw [List.append_assoc] at k
    exact k

/-- Return to the left end: the blank there leads to D0. -/
theorem home (w v : List Bool) : Star (at_ .RW (lb w bl) (rb v bl)) (at_ .D0 bl (rb (w ++ v) bl)) := by
  refine (pRW _ _ _).t ?_
  have e := (wRW_d bl (rb w (rb v bl))).s
  rw [bl_eq] at e; rw [rb_app]; exact e

/-- Object s, between K 0 and the rest, is wiped, at the price of |s|+1 new markers. -/
theorem kill (s : Tr) (K : List Bool) {v : List Bool} (hv : Z0 v) :
    Later (at_ .E (.d ;; .h ;; lb K bl) (rb (code s) (rb v bl)))
      (at_ .D0 bl (rb (K ++ false :: (v ++ List.replicate ((code s).length+1) false)) bl)) := by
  refine (scan s _ _).t ?_
  refine (wF_hd _ _).s.t ?_
  refine (pKZ _ _ _).t ?_
  refine (wKZ_h _ _).s.t ?_
  rw [hs_comm]
  refine (wipe ((bd s).length+1) _ hv).t ?_
  have k := home (K ++ [false]) (v ++ List.replicate ((code s).length+1) false)
  rw [lb_app,List.append_assoc] at k
  rw [show (bd s).length + 1 + 1 = (code s).length + 1 by simp [code]]
  exact k

/-! ### Copying -/
/-- The letter c is appended to the word left of `#`, which moves left by one. -/
theorem push (c : Bool) (w : List Bool) (r : S) :
    Star (at_ (cz c) (.h ;; lb (true :: w) bl) (.o ;; r))
      (at_ .CF (.o ;; .h ;; lb (true :: (w ++ [c])) bl) r) := by
  have e : Later (at_ (cz c) (.h ;; lb (true :: w) bl) (.o ;; r)) (at_ (sh c) (lb (true :: w) bl) (.h ;; .o ;; r)) := by
    cases c
    · exact wC0_h _ _
    · exact wC1_h _ _
  refine e.s.t ?_
  refine (shift (true :: w) c true (w ++ [c]) bl _ rfl).t ?_
  have k := wS1_dd bl (rb (w ++ [c]) (.h ;; .o ;; r))
  rw [bl_eq,bl_eq] at k
  refine k.s.t ?_
  refine (pSR _ _ _).t ?_
  exact (wSR_ho _ _).s

/-- `P u # 1 Q u . v #` becomes `P u v 0 # 1 Q u v 0 #`: a coded object is copied. -/
theorem copy (q : List Bool) (p : List Bool) (r : S) (v : List Bool) : ∀ u : List Bool,
    Star (at_ .CF (lb (true :: (q ++ u)) (.h ;; lb (true :: (p ++ u)) bl)) (.d ;; rb v (.h ;; r)))
      (at_ .B (.h ;; lb (true :: (q ++ u ++ v ++ [false])) (.h ;; lb (true :: (p ++ u ++ v ++ [false])) bl)) r) := by
  induction v with
  | nil =>
    intro u
    refine (wCF_dh _ _).s.t ?_
    refine (pC false _ _ _).t ?_
    refine (push false _ _).t ?_
    refine (pCF _ _ _).t ?_
    refine (wCF_z _ _).s.t ?_
    refine (wCF_h _ _).s.t ?_
    simp only [lb,lb_app,List.append_nil]
    exact .refl _
  | cons b v ih =>
    intro u
    have e : Later (at_ .CF (lb (true :: (q ++ u)) (.h ;; lb (true :: (p ++ u)) bl)) (.d ;; lt b ;; rb v (.h ;; r)))
        (at_ (cz b) (lb (true :: (q ++ u)) (.h ;; lb (true :: (p ++ u)) bl)) (lt b ;; .d ;; rb v (.h ;; r))) := by
      cases b
      · exact wCF_dz _ _
      · exact wCF_do _ _
    refine e.s.t ?_
    refine (pC b _ _ _).t ?_
    refine (push b _ _).t ?_
    refine (pCF _ _ _).t ?_
    have e : Later (at_ .CF (lb (q ++ u) (.o ;; .h ;; lb (true :: (p ++ u ++ [b])) bl)) (lt b ;; .d ;; rb v (.h ;; r)))
        (at_ .CF (lt b ;; lb (q ++ u) (.o ;; .h ;; lb (true :: (p ++ u ++ [b])) bl)) (.d ;; rb v (.h ;; r))) := by
      cases b
      · exact wCF_z _ _
      · exact wCF_o _ _
    refine e.s.t ?_
    have k := ih (u ++ [b])
    simp only [lb,lb_app,List.append_assoc,List.cons_append,List.nil_append] at k ⊢
    exact k

/-! ### The transitions. Blanks surround every configuration. -/
abbrev D (w : List Bool) : Cfg := at_ .D0 bl (rb w bl)

/-- Application: `11100 P Q e S` becomes `P e 1 Q e S 00`. -/
theorem app_step (p₁ p₂ q₁ q₂ e : Tr) {s : List Bool} (hs : Z0 s) :
    Later (D (true :: true :: true :: false :: false ::
        (code (.n p₁ p₂) ++ (code (.n q₁ q₂) ++ (code e ++ s)))))
      (D (code (.n p₁ p₂) ++ (code e ++ true :: (code (.n q₁ q₂) ++ (code e ++ (s ++ [false,false])))))) := by
  obtain ⟨p,hp⟩ := bd_shape p₂ p₁
  obtain ⟨q,hq⟩ := bd_shape q₂ q₁
  simp only [D,rb,rb_app]
  -- the function part
  refine (wD0_ooozz _ _).t ?_
  refine (scan _ _ _).s.t ?_
  rw [hp]
  refine (wF_hzd _ _).s.t ?_
  refine (ky' p _ _).t ?_
  refine (wS1_zd _ _).s.t ?_
  refine (ky p _ _).t ?_
  refine (wS1_dd _ _).s.t ?_
  refine (pSR _ _ _).t ?_
  refine (wSR_hd _ _).s.t ?_
  refine (wE_dd _ _).s.t ?_
  -- the argument
  refine (scan _ _ _).s.t ?_
  rw [hq]
  refine (wF_od _ _).s.t ?_
  refine (ky' q _ _).t ?_
  refine (wS1_od _ _).s.t ?_
  refine (pB _ _ _).t ?_
  refine (wB_h _ _).s.t ?_
  refine (wE_zd _ _).s.t ?_
  -- the environment, copied letter by letter
  refine (scan _ _ _).s.t ?_
  rw [lb_app]
  refine (wF_zzd _ _).s.t ?_
  refine (pC false (true :: true :: q) _ _).t ?_
  simp only [bl_eq]
  refine (push false (p ++ [false]) _).t ?_
  have k := passR .CF (fun b l r => by cases b; exact wCF_z l r; exact wCF_o l r)
    (true :: (q ++ [false,false])) (.o ;; .h ;; lb (true :: (p ++ [false] ++ [false])) bl)
    (.d ;; rb (bd e) (.h ;; rb s bl))
  simp only [rb,rb_app] at k
  refine k.t ?_
  have k := copy (true :: (q ++ [false,false])) (p ++ [false] ++ [false]) (rb s bl) (bd e) []
  simp only [List.append_nil] at k
  refine Star.t (b := _) k ?_
  -- both separators go, two markers come
  refine (del hs _).t ?_
  refine (pRW _ _ _).t ?_
  refine (wRW_h _ _).s.t ?_
  have k := del (s := true :: (true :: (q ++ [false,false]) ++ bd e ++ [false]) ++ (s ++ [false]))
    ((Z0.snoc s).app _ (.inr ⟨true :: (true :: (q ++ [false,false]) ++ bd e),by simp⟩))
    (lb (true :: (p ++ [false] ++ [false] ++ bd e ++ [false])) bl)
  rw [rb_app] at k
  refine Star.t (b := _) k ?_
  have k := home (true :: (p ++ [false] ++ [false] ++ bd e ++ [false]))
    (true :: (true :: (q ++ [false,false]) ++ bd e ++ [false]) ++ (s ++ [false]) ++ [false])
  have h1 : code (.n p₁ p₂) = true :: (p ++ [false] ++ [false]) := by rw [code,hp]; simp
  have h2 : code (.n q₁ q₂) = true :: (q ++ [false,false]) := by rw [code,hq]; simp
  rw [h1,h2,code]
  refine Star.t (b := _) k ?_
  simp only [List.append_assoc,List.cons_append,List.nil_append,rb,rb_app]
  exact .refl _

/-- Abstraction: `1100 P Y` becomes `P 1 Y`. With Y = e c S this puts the entry c into the environment. -/
theorem lam_step (p₁ p₂ : Tr) (y : List Bool) :
    Later (D (true :: true :: false :: false :: (code (.n p₁ p₂) ++ y)))
      (D (code (.n p₁ p₂) ++ true :: y)) := by
  obtain ⟨p,hp⟩ := bd_shape p₂ p₁
  simp only [D,rb,rb_app]
  refine (wD0_oozz _ _).t ?_
  refine (scan _ _ _).s.t ?_
  refine (wF_dzd _ _).s.t ?_
  refine (pES _ _ _).t ?_
  refine (wES_h _ _).s.t ?_
  refine (shift (bd (.n p₁ p₂)) false true (p ++ [false,false]) _ _ (by rw [hp]; simp)).t ?_
  refine (wS1_h _ _).s.t ?_
  have k := (wRW_d (.d ;; bl) (.o ;; rb (p ++ [false,false]) (.o ;; rb y bl))).s
  rw [bl_eq,bl_eq] at k
  have h1 : code (.n p₁ p₂) = true :: (p ++ [false,false]) := by rw [code,hp]; simp
  simp only [bl_eq,h1]; exact k

/-- The tree of the de Bruijn index j. Its code is `(10)^j 100`. -/
def vt : Nat → Tr
  | 0 => .n .z .z
  | j+1 => .n .z (vt j)
def vrest : Nat → List Bool
  | 0 => [false]
  | j+1 => code (vt j)
omit m v in
theorem vt_code (j : Nat) : code (vt j) = true :: false :: vrest j := by
  cases j <;> simp [vt,code_n,code_z,vrest]
theorem var_pass (j : Nat) : ∀ l r : S,
    Star (at_ .VR (.z ;; .o ;; l) (rb (vrest j) (.o ;; r))) (at_ .E (.d ;; .d ;; lb (bd (vt j)) l) r) := by
  induction j with
  | zero => intro l r; exact (wVR_zo _ _).s
  | succ j ih =>
    intro l r
    rw [vrest,vt_code]
    exact (wVR_oz _ _).s.t (ih _ _)

/-- Index j+1: `(10)^(j+1) 100 1 e c S` becomes `(10)^j 100 e S 0^(|c|+1)`. -/
theorem next_step (j : Nat) (e c : Tr) {s : List Bool} (hs : Z0 s) :
    Later (D (code (vt (j+1)) ++ true :: (code e ++ (code c ++ s))))
      (D (code (vt j) ++ (code e ++ (s ++ List.replicate ((code c).length+1) false)))) := by
  have h1 : code (vt (j+1)) = true :: false :: true :: false :: vrest j := by
    rw [vt_code (j+1),vrest,vt_code]
  rw [h1]
  simp only [D,List.cons_append,rb,rb_app]
  refine (wD0_ozoz _ _).t ?_
  refine (var_pass j _ _).t ?_
  rw [bl_eq,bl_eq]
  refine (scan _ _ _).s.t ?_
  refine (wF_dd _ _).s.t ?_
  have mid : Star (at_ .KY (.d ;; .h ;; lb (bd (vt j)) bl) (rb (bd e) (.h ;; rb (code c) (rb s bl))))
      (at_ .E (.d ;; .h ;; lb (bd e) (.z ;; lb (bd (vt j)) bl)) (rb (code c) (rb s bl))) := by
    cases e with
    | z => exact (wKY_hdh _ _).s
    | n e₁ e₂ =>
      obtain ⟨w,hw⟩ := bd_shape e₂ e₁
      rw [hw]
      refine (ky' w _ _).t ?_
      refine (wS1_hd _ _).s.t ?_
      refine (pSR _ _ _).t ?_
      exact (wSR_hd _ _).s
  refine mid.t ?_
  have k := (kill c (bd (vt j) ++ false :: bd e) hs).s
  simp only [lb_app,lb] at k
  refine Star.t (b := _) k ?_
  simp only [code,List.append_assoc,List.cons_append,rb_app,rb]
  exact .refl _

/-- Index 0: `100 1 e c S` becomes `0 c S 0^(|e|+1)`. -/
theorem hit_step (e c : Tr) {s : List Bool} (hs : Z0 s) :
    Later (D (code (vt 0) ++ true :: (code e ++ (code c ++ s))))
      (D (false :: (code c ++ (s ++ List.replicate ((code e).length+1) false)))) := by
  simp only [D,vt_code,vrest,List.cons_append,List.nil_append,rb,rb_app]
  refine (wD0_ozzo _ _).t ?_
  have k := (kill e [] (hs.app (code c) (Z0.cd c))).s
  simp only [lb,rb_app,List.nil_append,List.append_assoc,rb] at k
  rw [bl_eq,bl_eq]
  exact k

/-- Leading zeros at D0 lead to the skipping loop D1 (state 115). -/
abbrev K (w : List Bool) : Cfg := at_ .D1 bl (rb w bl)
theorem skip_step (w : List Bool) : Later (D (false :: w)) (K w) := by
  have k := wD0_z bl (rb w bl); rw [bl_eq] at k; exact k
theorem more_step (w : List Bool) : Later (K (false :: w)) (K w) := by
  have k := wD1_z bl (rb w bl); rw [bl_eq] at k; exact k
/-- The leading 1 of an entry is erased and its closure becomes the configuration. -/
theorem enter_step (w : List Bool) : Later (K (true :: w)) (D w) := by
  have k := wD1_o bl (rb w bl); rw [bl_eq] at k; exact k
theorem halt_step (n : Nat) : ∃ c, Later (K (List.replicate n false)) c ∧ c.q = m.stop := by
  induction n with
  | zero =>
    obtain ⟨c,h,e⟩ := wD1_halt bl bl
    rw [bl_eq] at h
    exact ⟨c,⟨1,by decide,h⟩,e⟩
  | succ n ih =>
    obtain ⟨c,h,e⟩ := ih
    exact ⟨c,(more_step _).t h.s,e⟩

end Letter

namespace Letter
variable [m : Machine] [v : Checked]
open BBZ.Head (E Cl)

/-! ### Terms, environments and stacks as trees -/
/-- `11100 P Q`, `1100 P`, `(10)^j 100`. -/
def tt : E → Tr
  | .var j => vt j
  | .lam p => .n (.n .z .z) (tt p)
  | .ap p q => .n (.n (.n .z .z) (tt p)) (tt q)
mutual
/-- A stack entry: `0` for a marker, `1 term env` for a closure. -/
def ent : Cl → Tr
  | .mark => .z
  | .close t e => .n (tt t) (env e)
/-- An environment is `0` or `1 rest entry`. The entry of index 0 comes last. -/
def env : List Cl → Tr
  | [] => .z
  | x::e => .n (env e) (ent x)
end
def ents : List Cl → List Bool
  | [] => []
  | x::s => code (ent x) ++ ents s
/-- The tape after s: k lazy markers, then blanks. -/
def rest (s : List Cl) (k : Nat) : List Bool := ents s ++ List.replicate k false
def word (t : E) (e s : List Cl) (k : Nat) : List Bool :=
  code (tt t) ++ (code (env e) ++ rest s k)
/-- The machine configuration: D0 at a term, or the skipping loop D1 after a marker. -/
def conf : Cl → List Cl → Nat → Cfg
  | .mark, s, k => K (rest s k)
  | .close t e, s, k => D (word t e s k)

omit m v in
theorem tt_node (t : E) : ∃ a b, tt t = .n a b := by
  cases t with
  | var j => cases j <;> exact ⟨_,_,rfl⟩
  | lam p => exact ⟨_,_,rfl⟩
  | ap p q => exact ⟨_,_,rfl⟩
omit m v in
theorem rest_Z0 (s : List Cl) (k : Nat) : Z0 (rest s k) := by
  induction s with
  | nil =>
    cases k with
    | zero => exact .inl rfl
    | succ k => exact .inr ⟨List.replicate k false, by simp [rest,ents,← List.replicate_succ']⟩
  | cons x s ih =>
    have := ih.app _ (Z0.cd (ent x))
    simpa [rest,ents] using this
omit m v in
theorem rest_more (s : List Cl) (k j : Nat) :
    rest s k ++ List.replicate j false = rest s (k+j) := by
  simp [rest,List.append_assoc,List.replicate_append_replicate]
omit m v in
theorem rest_cons (x : Cl) (s : List Cl) (k : Nat) : rest (x::s) k = code (ent x) ++ rest s k := by
  simp [rest,ents]

/-! ### Each transition, on typed configurations -/
theorem ap_conf (p q : E) (e s : List Cl) (k : Nat) :
    Later (conf (.close (.ap p q) e) s k) (conf (.close p e) (.close q e :: s) (k+2)) := by
  obtain ⟨p₁,p₂,hp⟩ := tt_node p
  obtain ⟨q₁,q₂,hq⟩ := tt_node q
  have h := app_step p₁ p₂ q₁ q₂ (env e) (rest_Z0 s k)
  rw [show [false,false] = List.replicate 2 false from rfl, rest_more, ← hp, ← hq] at h
  simp only [conf,word,rest_cons,tt,ent,code_n,code_z,List.cons_append,List.nil_append,
    List.append_assoc] at h ⊢
  exact h
theorem lam_conf (p : E) (x : Cl) (e s : List Cl) (k : Nat) :
    Later (conf (.close (.lam p) e) (x::s) k) (conf (.close p (x::e)) s k) := by
  obtain ⟨p₁,p₂,hp⟩ := tt_node p
  have h := lam_step p₁ p₂ (code (env e) ++ rest (x::s) k)
  rw [← hp] at h
  simp only [conf,word,rest_cons,tt,env,code_n,code_z,List.cons_append,List.nil_append,
    List.append_assoc] at h ⊢
  exact h
theorem miss_conf (j : Nat) (x : Cl) (e s : List Cl) (k : Nat) :
    Later (conf (.close (.var (j+1)) (x::e)) s k)
      (conf (.close (.var j) e) s (k + ((code (ent x)).length+1))) := by
  have h := next_step j (env e) (ent x) (rest_Z0 s k)
  rw [rest_more] at h
  simp only [conf,word,tt,env,code_n (env e) (ent x),List.cons_append,List.append_assoc] at h ⊢
  exact h
/-- A marker or closure is entered: a marker leads to D1, a closure to D0 at its term. -/
theorem enter (x : Cl) (s : List Cl) (k : Nat) : Later (K (rest (x::s) k)) (conf x s k) := by
  rw [rest_cons]
  cases x with
  | mark => exact more_step _
  | close t e =>
    have h := enter_step (word t e s k)
    simp only [ent,code_n,List.cons_append,List.append_assoc,conf,word] at h ⊢
    exact h
theorem hit_conf (x : Cl) (e s : List Cl) (k : Nat) :
    Later (conf (.close (.var 0) (x::e)) s k) (conf x s (k + ((code (env e)).length+1))) := by
  have h := hit_step (env e) (ent x) (rest_Z0 s k)
  rw [rest_more] at h
  have h' : Later (conf (.close (.var 0) (x::e)) s k)
      (D (false :: rest (x::s) (k + ((code (env e)).length+1)))) := by
    simp only [conf,word,tt,env,code_n (env e) (ent x),rest_cons,List.cons_append,List.append_assoc] at h ⊢
    exact h
  exact (h'.t (skip_step _).s).t (enter _ _ _).s

/-! ### Halting -/
/-- From c the table halts, after at least m transitions. -/
def Halts (count : Nat) (c : Cfg) : Prop := ∃ n, count ≤ n ∧ ∃ d, Runs n c d ∧ d.q = m.stop
omit v in
theorem Many.halts {k m : Nat} {a b : Cfg} (h : Many k a b) (g : Halts m b) : Halts (k+m) a := by
  obtain ⟨x,hx,r⟩ := h
  obtain ⟨n,hn,d,r',e⟩ := g
  exact ⟨x+n, Nat.add_le_add hx hn, d, r.trans r', e⟩
omit v in
theorem Halts.weaken {m j : Nat} {a : Cfg} (h : Halts m a) (le : j ≤ m) : Halts j a := by
  obtain ⟨n,hn,g⟩ := h
  exact ⟨n, Nat.le_trans le hn, g⟩

/-- Soundness of the literal table for the environment machine: a run with d successor
    markers is executed, halts, and takes more than d transitions, whatever number k of
    lazy markers follows the stack. -/
theorem drive {x : Cl} {s : List Cl} {d : Nat} (h : BBZ.Head.Runs x s d) :
    ∀ k, Halts (d+1) (conf x s k) := by
  induction h with
  | zero =>
    intro k
    obtain ⟨c,⟨n,hn,r⟩,e⟩ := halt_step k
    exact ⟨n,hn,c,by simpa [conf,rest,ents] using r,e⟩
  | next _ ih => intro k; exact ((enter _ _ k).halts (ih k)).weaken (by omega)
  | hit _ ih => intro k; exact ((hit_conf _ _ _ k).halts (ih _)).weaken (by omega)
  | miss _ ih => intro k; exact ((miss_conf _ _ _ _ k).halts (ih _)).weaken (by omega)
  | lam _ ih => intro k; exact ((lam_conf _ _ _ _ k).halts (ih _)).weaken (by omega)
  | ap _ ih => intro k; exact ((ap_conf _ _ _ _ k).halts (ih _)).weaken (by omega)

/-- The word of a term with the empty environment and no markers. -/
def start (t : E) : List Bool := code (tt t) ++ [false]
/-- The first application creates two lazy markers. They serve as successor and zero. -/
theorem start_ap (p q : E) :
    Later (D (start (.ap p q))) (conf (.close p []) [.close q [],.mark,.mark] 0) := by
  have h := ap_conf p q [] [] 0
  simpa [start,conf,word,rest,ents,env,ent,code_z] using h
/-- The literal table on an application that yields d markers. -/
theorem start_halts {p q : E} {d : Nat} (h : BBZ.Head.Runs (.close (.ap p q) []) [.mark,.mark] d) :
    Halts (d+2) (D (start (.ap p q))) := by
  cases h with
  | ap h => exact ((start_ap p q).halts (drive h 0)).weaken (by omega)
end Letter

namespace Letter
variable [m : Machine]

theorem step_eq (c : Cfg) : step c = Multi.step m.rule c := by
  by_cases e : m.rule c.q (c.r 0) / 8 % 2 = 1 <;>
    simp [step,act,go,Multi.step,e] <;> exact ⟨rfl,rfl⟩

theorem exact_steps {i : Nat} {c d : Cfg} (r : Runs i c d) (h : d.q = m.stop) :
    Multi.Halts m.rule m.stop i c := by
  induction r with
  | nil => exact h
  | cons g _ ih => rw [Multi.Halts,← step_eq]; exact ⟨g, ih h⟩

def pack : List Bool → Nat
  | [] => 0
  | b::w => m.symbol (lt b) + 8*pack w

theorem cells (h0 : m.symbol .d = 0) (hb : ∀ b, m.symbol (lt b) < 8) (w : List Bool) :
    Multi.digits (pack w) = cr (rb w bl) := by
  induction w with
  | nil => rw [pack,Multi.digits_zero]; funext i; exact h0.symm
  | cons b w ih =>
    rw [pack,rb,cr_cons,← ih]
    have h := hb b
    funext j
    cases j with
    | zero => simp only [Multi.digits,cons]; omega
    | succ i => simp only [Multi.digits,cons]; congr 1; omega

variable [Checked]
open BBZ.Head
theorem from_num {p t : E} {d : Nat}
    (h0 : m.symbol .d = 0) (hb : ∀ b, m.symbol (lt b) < 8)
    (pr : Has [] (.ap p t) (Num d)) :
    ∃ s, d+2 ≤ s ∧ Multi.Halts m.rule m.stop s
      ⟨m.port .D0, Multi.digits 0, Multi.digits (pack (start (.ap p t)))⟩ := by
  obtain ⟨s,g,c,r,h⟩ := start_halts (BBZ.Head.observe pr)
  rw [cells h0 hb,Multi.digits_zero,show (fun _ : Nat => 0) = cl bl by funext i; exact h0.symm]
  exact ⟨s,g,exact_steps r h⟩
open BBZ.DOne.T397 (program chain numeral397)
open BBZ.DOne.Rev (V)
theorem run397 (h0 : m.symbol .d = 0) (hb : ∀ b, m.symbol (lt b) < 8) :
    ∃ s, chain V 16 + 2 ≤ s ∧ Multi.Halts m.rule m.stop s
      ⟨m.port .D0, Multi.digits 0, Multi.digits (pack (start program))⟩ :=
  from_num h0 hb numeral397
end Letter
