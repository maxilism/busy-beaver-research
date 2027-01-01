-- maxilism | CC BY 4.0 for original contributions
-- Free Return by hzyhhzy.
import Multi
import Result397

set_option autoImplicit false

namespace BitTape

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

/-! ### The machine. An action is (written bit, moves right?, next state). State 155 is the halt. -/
abbrev Act := Bool × Bool × Nat
def rows : List (Act × Act) := [
  ((true,true,82),(false,true,1)),
  ((true,true,87),(false,true,1)),
  ((true,true,82),(true,false,1)),
  ((false,true,25),(true,false,2)),
  ((false,true,36),(true,true,48)),
  ((true,true,82),(true,false,2)),
  ((true,false,0),(true,false,31)),
  ((false,true,46),(true,true,25)),
  ((false,false,2),(true,false,5)),
  ((false,true,25),(true,true,21)),
  ((false,false,9),(true,true,16)),
  ((false,false,10),(true,false,20)),
  ((false,false,3),(true,false,5)),
  ((true,true,82),(true,false,19)),
  ((false,false,8),(true,true,32)),
  ((false,false,14),(true,true,22)),
  ((false,false,15),(true,false,12)),
  ((false,false,0),(true,false,0)),
  ((false,true,9),(true,true,58)),
  ((false,true,73),(true,false,6)),
  ((false,true,61),(true,false,14)),
  ((false,false,20),(true,false,44)),
  ((false,false,4),(true,false,52)),
  ((false,false,22),(true,false,71)),
  ((false,false,7),(true,false,23)),
  ((false,false,17),(true,false,52)),
  ((false,false,19),(true,false,25)),
  ((false,false,26),(true,false,24)),
  ((false,false,2),(true,false,27)),
  ((false,false,28),(true,false,15)),
  ((false,false,29),(true,true,18)),
  ((false,true,56),(true,true,32)),
  ((false,false,18),(true,false,10)),
  ((false,true,50),(true,true,74)),
  ((false,false,33),(true,false,30)),
  ((false,false,2),(true,false,8)),
  ((false,false,12),(true,false,71)),
  ((false,false,25),(true,false,13)),
  ((false,false,37),(true,false,36)),
  ((false,false,5),(true,true,38)),
  ((false,false,39),(true,false,38)),
  ((false,false,40),(true,false,33)),
  ((false,false,31),(true,false,41)),
  ((false,false,7),(true,false,42)),
  ((false,true,73),(true,false,3)),
  ((false,false,6),(true,false,18)),
  ((false,false,45),(true,false,60)),
  ((false,false,18),(true,false,2)),
  ((false,false,47),(true,false,46)),
  ((false,false,32),(true,false,48)),
  ((false,false,49),(true,false,43)),
  ((false,false,4),(true,false,50)),
  ((false,true,26),(true,false,9)),
  ((false,false,52),(true,false,51)),
  ((false,false,53),(true,false,34)),
  ((false,false,3),(true,false,54)),
  ((false,false,55),(true,false,21)),
  ((false,false,56),(true,false,20)),
  ((false,false,39),(true,false,7)),
  ((false,false,58),(true,false,57)),
  ((false,true,72),(true,false,8)),
  ((false,false,60),(true,false,44)),
  ((false,false,61),(true,false,52)),
  ((false,true,53),(true,true,47)),
  ((false,false,63),(true,false,14)),
  ((false,false,64),(true,false,62)),
  ((false,false,65),(true,false,39)),
  ((false,false,9),(true,false,66)),
  ((false,false,67),(true,false,59)),
  ((false,false,68),(true,false,16)),
  ((false,false,44),(true,false,71)),
  ((false,true,27),(true,true,34)),
  ((false,false,71),(true,false,70)),
  ((false,false,47),(true,false,35)),
  ((false,false,6),(true,false,73)),
  ((false,false,74),(true,false,72)),
  ((false,false,75),(true,false,69)),
  ((false,false,76),(true,false,11)),
  ((false,false,39),(true,false,77)),
  ((false,false,78),(true,false,71)),
  ((false,false,79),(true,false,63)),
  ((false,false,152),(true,false,117)),
  ((false,true,105),(true,true,82)),
  ((false,true,102),(false,true,143)),
  ((false,false,107),(true,false,100)),
  ((false,true,147),(true,true,82)),
  ((false,true,151),(true,true,121)),
  ((false,true,122),(true,true,87)),
  ((true,false,123),(true,false,107)),
  ((false,true,93),(true,true,87)),
  ((false,false,140),(false,true,138)),
  ((false,true,94),(true,true,94)),
  ((true,false,142),(false,false,144)),
  ((false,true,101),(true,false,100)),
  ((true,true,145),(true,true,91)),
  ((false,false,101),(false,true,90)),
  ((true,false,117),(false,true,130)),
  ((false,false,137),(true,true,112)),
  ((true,true,97),(true,true,119)),
  ((false,false,127),(true,false,132)),
  ((false,false,84),(true,false,84)),
  ((false,true,102),(true,true,153)),
  ((false,true,136),(true,true,98)),
  ((true,false,99),(true,false,120)),
  ((true,true,155),(false,true,110)),
  ((false,true,85),(true,true,82)),
  ((false,true,89),(true,true,87)),
  ((false,false,88),(false,false,103)),
  ((false,true,106),(true,true,87)),
  ((true,false,130),(true,false,111)),
  ((false,true,90),(false,true,115)),
  ((true,true,134),(true,false,128)),
  ((true,false,126),(false,true,141)),
  ((false,false,97),(true,true,95)),
  ((false,false,142),(false,false,150)),
  ((false,true,104),(false,true,115)),
  ((true,true,154),(true,true,129)),
  ((false,false,120),(true,false,81)),
  ((false,false,140),(true,true,138)),
  ((false,true,98),(true,true,98)),
  ((true,false,88),(true,false,103)),
  ((false,true,86),(true,true,86)),
  ((false,true,108),(true,false,108)),
  ((false,false,135),(false,false,124)),
  ((true,true,140),(false,true,129)),
  ((true,false,142),(false,false,113)),
  ((true,false,150),(true,true,138)),
  ((false,true,115),(true,false,99)),
  ((false,true,95),(false,false,130)),
  ((false,true,116),(true,true,116)),
  ((false,true,129),(true,true,96)),
  ((false,true,91),(true,true,82)),
  ((false,true,119),(true,false,99)),
  ((true,true,94),(false,true,146)),
  ((false,true,112),(false,true,118)),
  ((false,true,121),(true,true,119)),
  ((false,false,98),(false,true,125)),
  ((false,true,98),(false,false,139)),
  ((false,true,133),(false,true,134)),
  ((true,true,96),(true,false,103)),
  ((true,true,86),(true,true,136)),
  ((true,true,112),(true,false,148)),
  ((false,false,109),(true,false,114)),
  ((true,true,83),(true,true,83)),
  ((true,false,100),(false,true,96)),
  ((false,false,117),(false,false,103)),
  ((true,true,133),(true,false,124)),
  ((false,true,131),(true,false,105)),
  ((false,false,114),(false,false,92)),
  ((false,false,149),(true,false,80)),
  ((true,true,90),(true,true,92)),
  ((true,true,83),(true,true,113)),
  ((false,false,149),(true,false,81)),
  ((false,true,101),(true,true,101)),
  ((false,false,124),(false,false,148))]
def act (q : Nat) (b : Bool) : Act :=
  match rows.getD q ((false,true,155),(false,true,155)) with
  | (x,y) => if b then y else x

/-- `r 0` is the scanned cell, `r 1, r 2, …` lie to its right and `l 0, l 1, …` to its left. -/
structure Cfg where
  q : Nat
  l : Str Bool
  r : Str Bool
def go (c : Cfg) : Act → Cfg
  | (w,true,t) => ⟨t, w ;; c.l, tail c.r⟩
  | (w,false,t) => ⟨t, tail c.l, c.l 0 ;; w ;; tail c.r⟩
def step (c : Cfg) : Cfg := go c (act c.q (c.r 0))

def flags : Nat := 0x3ef33bffffff3fffcffffffcc3fffff3f333cc0000000000000000000000000000000000000000
def live (q : Nat) (b : Bool) : Bool :=
  decide (q < 155) && flags.testBit (2*q+b.toNat)

/-- Exactly n transitions, none of them from the halt state. -/
inductive Runs : Nat → Cfg → Cfg → Prop
  | nil (c) : Runs 0 c c
  | cons {n c d} : live c.q (c.r 0) = true → Runs n (step c) d → Runs (n+1) c d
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
def fin : Nat → Nat → List Bool → List Bool → Option (Bool × Nat × List Bool)
  | 0, _, _, _ => none
  | _+1, _, _, [] => none
  | f+1, q, L, b::R =>
    if live q b ≠ true then none else
    match act q b with
    | (w,true,t) => match R with
      | [] => some (true,t,w::L)
      | x::R => fin f t (w::L) (x::R)
    | (w,false,t) => match L with
      | [] => some (false,t,w::R)
      | x::L => fin f t L (x::w::R)

def exitCfg (l r : Str Bool) : Bool × Nat × List Bool → Cfg
  | (true,t,X) => ⟨t, pre X l, r⟩
  | (false,t,X) => ⟨t, tail l, l 0 ;; pre X r⟩

theorem one (h : live a.q (a.r 0) = true) : Later a (step a) := ⟨1, Nat.le_refl _, .cons h (.nil _)⟩

theorem fin_sound (l r : Str Bool) : ∀ (f q : Nat) (L R : List Bool) (o : Bool × Nat × List Bool),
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
      by_cases hq : live q b ≠ true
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

/-! ### Letters: two cells each -/
/-- `d` is the blank `.`, `o` is `1`, `z` is `0`, `h` is `#`. -/
inductive Let | d | o | z | h
  deriving DecidableEq, Repr
abbrev S := Str Let
def Let.x : Let → Bool | .d => false | .o => true | .z => true | .h => false
def Let.y : Let → Bool | .d => false | .o => false | .z => true | .h => true
/-- Cells of the letters to the right, and to the left, of a letter boundary. -/
def cr : S → Nat → Bool
  | s, 0 => (s 0).x
  | s, 1 => (s 0).y
  | s, n+2 => cr (tail s) n
def cl : S → Nat → Bool
  | s, 0 => (s 0).y
  | s, 1 => (s 0).x
  | s, n+2 => cl (tail s) n
theorem cr_cons (a : Let) (s : S) : cr (a ;; s) = a.x ;; a.y ;; cr s := by
  funext n; rcases n with _ | _ | n <;> rfl
theorem cl_cons (a : Let) (s : S) : cl (a ;; s) = a.y ;; a.x ;; cl s := by
  funext n; rcases n with _ | _ | n <;> rfl
def crw : List Let → List Bool | [] => [] | a::w => a.x :: a.y :: crw w
def clw : List Let → List Bool | [] => [] | a::w => a.y :: a.x :: clw w
theorem cr_pre (w : List Let) (s : S) : cr (pre w s) = pre (crw w) (cr s) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [pre,crw,cr_cons,ih]
theorem cl_pre (w : List Let) (s : S) : cl (pre w s) = pre (clw w) (cl s) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [pre,clw,cl_cons,ih]

/-! ### Ports. Left ports scan the last cell of the letter to the left of the boundary. -/
inductive Port | B | C0 | C1 | CF | D0 | D1 | E | ES | F | KY | KZ | RW | S0 | S1 | SR | VR
def Port.q : Port → Nat
  | .B => 98
  | .C0 => 81
  | .C1 => 100
  | .CF => 101
  | .D0 => 104
  | .D1 => 115
  | .E => 112
  | .ES => 94
  | .F => 114
  | .KY => 116
  | .KZ => 83
  | .RW => 99
  | .S0 => 120
  | .S1 => 107
  | .SR => 86
  | .VR => 95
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

/-! ### The windows. Port, letters read. `d o z h` stand for `. 1 0 #`. -/
theorem wB_h (l r : S) : Later (at_ .B l (.h ;; r)) (at_ .E (.z ;; l) r) :=
  win .B [] [.h] .E [.z] [] (by decide +kernel) l r
theorem wB_hd (l r : S) : Later (at_ .B (.h ;; l) (.d ;; r)) (at_ .RW l (.z ;; .d ;; r)) :=
  win .B [.h] [.d] .RW [] [.z,.d] (by decide +kernel) l r
theorem wB_z (l r : S) : Later (at_ .B l (.z ;; r)) (at_ .B (.z ;; l) r) :=
  win .B [] [.z] .B [.z] [] (by decide +kernel) l r
theorem wB_zd (l r : S) : Later (at_ .B (.z ;; l) (.d ;; r)) (at_ .S0 l (.z ;; .d ;; r)) :=
  win .B [.z] [.d] .S0 [] [.z,.d] (by decide +kernel) l r
theorem wB_o (l r : S) : Later (at_ .B l (.o ;; r)) (at_ .B (.o ;; l) r) :=
  win .B [] [.o] .B [.o] [] (by decide +kernel) l r
theorem wC0_h (l r : S) : Later (at_ .C0 (.h ;; l) r) (at_ .S0 l (.h ;; r)) :=
  win .C0 [.h] [] .S0 [] [.h] (by decide +kernel) l r
theorem wC0_z (l r : S) : Later (at_ .C0 (.z ;; l) r) (at_ .C0 l (.z ;; r)) :=
  win .C0 [.z] [] .C0 [] [.z] (by decide +kernel) l r
theorem wC0_o (l r : S) : Later (at_ .C0 (.o ;; l) r) (at_ .C0 l (.o ;; r)) :=
  win .C0 [.o] [] .C0 [] [.o] (by decide +kernel) l r
theorem wC1_h (l r : S) : Later (at_ .C1 (.h ;; l) r) (at_ .S1 l (.h ;; r)) :=
  win .C1 [.h] [] .S1 [] [.h] (by decide +kernel) l r
theorem wC1_z (l r : S) : Later (at_ .C1 (.z ;; l) r) (at_ .C1 l (.z ;; r)) :=
  win .C1 [.z] [] .C1 [] [.z] (by decide +kernel) l r
theorem wC1_o (l r : S) : Later (at_ .C1 (.o ;; l) r) (at_ .C1 l (.o ;; r)) :=
  win .C1 [.o] [] .C1 [] [.o] (by decide +kernel) l r
theorem wCF_h (l r : S) : Later (at_ .CF l (.h ;; r)) (at_ .B (.h ;; l) r) :=
  win .CF [] [.h] .B [.h] [] (by decide +kernel) l r
theorem wCF_dh (l r : S) : Later (at_ .CF l (.d ;; .h ;; r)) (at_ .C0 l (.z ;; .h ;; r)) :=
  win .CF [] [.d,.h] .C0 [] [.z,.h] (by decide +kernel) l r
theorem wCF_dz (l r : S) : Later (at_ .CF l (.d ;; .z ;; r)) (at_ .C0 l (.z ;; .d ;; r)) :=
  win .CF [] [.d,.z] .C0 [] [.z,.d] (by decide +kernel) l r
theorem wCF_do (l r : S) : Later (at_ .CF l (.d ;; .o ;; r)) (at_ .C1 l (.o ;; .d ;; r)) :=
  win .CF [] [.d,.o] .C1 [] [.o,.d] (by decide +kernel) l r
theorem wCF_z (l r : S) : Later (at_ .CF l (.z ;; r)) (at_ .CF (.z ;; l) r) :=
  win .CF [] [.z] .CF [.z] [] (by decide +kernel) l r
theorem wCF_o (l r : S) : Later (at_ .CF l (.o ;; r)) (at_ .CF (.o ;; l) r) :=
  win .CF [] [.o] .CF [.o] [] (by decide +kernel) l r
theorem wD0_ozzo (l r : S) : Later (at_ .D0 l (.o ;; .z ;; .z ;; .o ;; r)) (at_ .E (.d ;; .h ;; .d ;; .d ;; l) r) :=
  win .D0 [] [.o,.z,.z,.o] .E [.d,.h,.d,.d] [] (by decide +kernel) l r
theorem wD0_ozoz (l r : S) : Later (at_ .D0 l (.o ;; .z ;; .o ;; .z ;; r)) (at_ .VR (.z ;; .o ;; .d ;; .d ;; l) r) :=
  win .D0 [] [.o,.z,.o,.z] .VR [.z,.o,.d,.d] [] (by decide +kernel) l r
theorem wD0_oozz (l r : S) : Later (at_ .D0 l (.o ;; .o ;; .z ;; .z ;; r)) (at_ .E (.d ;; .z ;; .d ;; .d ;; l) r) :=
  win .D0 [] [.o,.o,.z,.z] .E [.d,.z,.d,.d] [] (by decide +kernel) l r
theorem wD0_ooozz (l r : S) : Later (at_ .D0 l (.o ;; .o ;; .o ;; .z ;; .z ;; r)) (at_ .E (.d ;; .z ;; .h ;; .d ;; .d ;; l) r) :=
  win .D0 [] [.o,.o,.o,.z,.z] .E [.d,.z,.h,.d,.d] [] (by decide +kernel) l r
theorem wE_dd (l r : S) : Later (at_ .E (.d ;; l) (.d ;; r)) (at_ .E (.d ;; .o ;; l) r) :=
  win .E [.d] [.d] .E [.d,.o] [] (by decide +kernel) l r
theorem wE_z (l r : S) : Later (at_ .E l (.z ;; r)) (at_ .F l (.h ;; r)) :=
  win .E [] [.z] .F [] [.h] (by decide +kernel) l r
theorem wE_zd (l r : S) : Later (at_ .E (.z ;; l) (.d ;; r)) (at_ .E (.d ;; .z ;; l) r) :=
  win .E [.z] [.d] .E [.d,.z] [] (by decide +kernel) l r
theorem wE_o (l r : S) : Later (at_ .E l (.o ;; r)) (at_ .E (.h ;; l) r) :=
  win .E [] [.o] .E [.h] [] (by decide +kernel) l r
theorem wES_h (l r : S) : Later (at_ .ES l (.h ;; r)) (at_ .S0 l (.o ;; r)) :=
  win .ES [] [.h] .S0 [] [.o] (by decide +kernel) l r
theorem wES_z (l r : S) : Later (at_ .ES l (.z ;; r)) (at_ .ES (.z ;; l) r) :=
  win .ES [] [.z] .ES [.z] [] (by decide +kernel) l r
theorem wES_o (l r : S) : Later (at_ .ES l (.o ;; r)) (at_ .ES (.o ;; l) r) :=
  win .ES [] [.o] .ES [.o] [] (by decide +kernel) l r
theorem wF_h (l r : S) : Later (at_ .F (.h ;; l) r) (at_ .B (.o ;; l) r) :=
  win .F [.h] [] .B [.o] [] (by decide +kernel) l r
theorem wF_hd (l r : S) : Later (at_ .F (.d ;; .h ;; l) r) (at_ .KZ (.h ;; .z ;; l) r) :=
  win .F [.d,.h] [] .KZ [.h,.z] [] (by decide +kernel) l r
theorem wF_hzd (l r : S) : Later (at_ .F (.d ;; .z ;; .h ;; l) r) (at_ .KY (.d ;; .z ;; .d ;; l) r) :=
  win .F [.d,.z,.h] [] .KY [.d,.z,.d] [] (by decide +kernel) l r
theorem wF_dd (l r : S) : Later (at_ .F (.d ;; .d ;; l) r) (at_ .KY (.d ;; .h ;; l) r) :=
  win .F [.d,.d] [] .KY [.d,.h] [] (by decide +kernel) l r
theorem wF_dzd (l r : S) : Later (at_ .F (.d ;; .z ;; .d ;; l) r) (at_ .ES (.h ;; .d ;; .d ;; l) r) :=
  win .F [.d,.z,.d] [] .ES [.h,.d,.d] [] (by decide +kernel) l r
theorem wF_z (l r : S) : Later (at_ .F (.z ;; l) r) (at_ .F l (.z ;; r)) :=
  win .F [.z] [] .F [] [.z] (by decide +kernel) l r
theorem wF_zzd (l r : S) : Later (at_ .F (.d ;; .z ;; .z ;; l) r) (at_ .C0 l (.z ;; .z ;; .d ;; r)) :=
  win .F [.d,.z,.z] [] .C0 [] [.z,.z,.d] (by decide +kernel) l r
theorem wF_o (l r : S) : Later (at_ .F (.o ;; l) r) (at_ .F l (.o ;; r)) :=
  win .F [.o] [] .F [] [.o] (by decide +kernel) l r
theorem wF_od (l r : S) : Later (at_ .F (.d ;; .o ;; l) r) (at_ .KY (.d ;; .o ;; l) r) :=
  win .F [.d,.o] [] .KY [.d,.o] [] (by decide +kernel) l r
theorem wKY_hdh (l r : S) : Later (at_ .KY (.d ;; .h ;; l) (.h ;; r)) (at_ .E (.d ;; .h ;; .z ;; l) r) :=
  win .KY [.d,.h] [.h] .E [.d,.h,.z] [] (by decide +kernel) l r
theorem wKY_z (l r : S) : Later (at_ .KY l (.z ;; r)) (at_ .KY (.z ;; l) r) :=
  win .KY [] [.z] .KY [.z] [] (by decide +kernel) l r
theorem wKY_zh (l r : S) : Later (at_ .KY (.z ;; l) (.h ;; r)) (at_ .S0 l (.h ;; .d ;; r)) :=
  win .KY [.z] [.h] .S0 [] [.h,.d] (by decide +kernel) l r
theorem wKY_o (l r : S) : Later (at_ .KY l (.o ;; r)) (at_ .KY (.o ;; l) r) :=
  win .KY [] [.o] .KY [.o] [] (by decide +kernel) l r
theorem wKZ_h (l r : S) : Later (at_ .KZ l (.h ;; r)) (at_ .B (.h ;; l) r) :=
  win .KZ [] [.h] .B [.h] [] (by decide +kernel) l r
theorem wKZ_z (l r : S) : Later (at_ .KZ l (.z ;; r)) (at_ .KZ (.h ;; l) r) :=
  win .KZ [] [.z] .KZ [.h] [] (by decide +kernel) l r
theorem wKZ_o (l r : S) : Later (at_ .KZ l (.o ;; r)) (at_ .KZ (.h ;; l) r) :=
  win .KZ [] [.o] .KZ [.h] [] (by decide +kernel) l r
theorem wRW_h (l r : S) : Later (at_ .RW (.h ;; l) r) (at_ .B (.h ;; l) r) :=
  win .RW [.h] [] .B [.h] [] (by decide +kernel) l r
theorem wRW_d (l r : S) : Later (at_ .RW (.d ;; l) r) (at_ .D0 (.d ;; l) r) :=
  win .RW [.d] [] .D0 [.d] [] (by decide +kernel) l r
theorem wRW_z (l r : S) : Later (at_ .RW (.z ;; l) r) (at_ .RW l (.z ;; r)) :=
  win .RW [.z] [] .RW [] [.z] (by decide +kernel) l r
theorem wRW_o (l r : S) : Later (at_ .RW (.o ;; l) r) (at_ .RW l (.o ;; r)) :=
  win .RW [.o] [] .RW [] [.o] (by decide +kernel) l r
theorem wS0_h (l r : S) : Later (at_ .S0 (.h ;; l) r) (at_ .RW l (.z ;; r)) :=
  win .S0 [.h] [] .RW [] [.z] (by decide +kernel) l r
theorem wS0_z (l r : S) : Later (at_ .S0 (.z ;; l) r) (at_ .S0 l (.z ;; r)) :=
  win .S0 [.z] [] .S0 [] [.z] (by decide +kernel) l r
theorem wS0_o (l r : S) : Later (at_ .S0 (.o ;; l) r) (at_ .S1 l (.z ;; r)) :=
  win .S0 [.o] [] .S1 [] [.z] (by decide +kernel) l r
theorem wS1_h (l r : S) : Later (at_ .S1 (.h ;; l) r) (at_ .RW l (.o ;; r)) :=
  win .S1 [.h] [] .RW [] [.o] (by decide +kernel) l r
theorem wS1_hd (l r : S) : Later (at_ .S1 (.d ;; .h ;; l) r) (at_ .SR (.o ;; .z ;; l) r) :=
  win .S1 [.d,.h] [] .SR [.o,.z] [] (by decide +kernel) l r
theorem wS1_dd (l r : S) : Later (at_ .S1 (.d ;; .d ;; l) r) (at_ .SR (.o ;; .d ;; l) r) :=
  win .S1 [.d,.d] [] .SR [.o,.d] [] (by decide +kernel) l r
theorem wS1_z (l r : S) : Later (at_ .S1 (.z ;; l) r) (at_ .S0 l (.o ;; r)) :=
  win .S1 [.z] [] .S0 [] [.o] (by decide +kernel) l r
theorem wS1_zd (l r : S) : Later (at_ .S1 (.d ;; .z ;; l) r) (at_ .KY (.o ;; .d ;; l) r) :=
  win .S1 [.d,.z] [] .KY [.o,.d] [] (by decide +kernel) l r
theorem wS1_o (l r : S) : Later (at_ .S1 (.o ;; l) r) (at_ .S1 l (.o ;; r)) :=
  win .S1 [.o] [] .S1 [] [.o] (by decide +kernel) l r
theorem wS1_od (l r : S) : Later (at_ .S1 (.d ;; .o ;; l) r) (at_ .B (.o ;; .o ;; l) r) :=
  win .S1 [.d,.o] [] .B [.o,.o] [] (by decide +kernel) l r
theorem wSR_hd (l r : S) : Later (at_ .SR l (.h ;; .d ;; r)) (at_ .E (.d ;; .h ;; l) r) :=
  win .SR [] [.h,.d] .E [.d,.h] [] (by decide +kernel) l r
theorem wSR_ho (l r : S) : Later (at_ .SR l (.h ;; .o ;; r)) (at_ .CF (.o ;; .h ;; l) r) :=
  win .SR [] [.h,.o] .CF [.o,.h] [] (by decide +kernel) l r
theorem wSR_z (l r : S) : Later (at_ .SR l (.z ;; r)) (at_ .SR (.z ;; l) r) :=
  win .SR [] [.z] .SR [.z] [] (by decide +kernel) l r
theorem wSR_o (l r : S) : Later (at_ .SR l (.o ;; r)) (at_ .SR (.o ;; l) r) :=
  win .SR [] [.o] .SR [.o] [] (by decide +kernel) l r
theorem wVR_zo (l r : S) : Later (at_ .VR l (.z ;; .o ;; r)) (at_ .E (.d ;; .d ;; l) r) :=
  win .VR [] [.z,.o] .E [.d,.d] [] (by decide +kernel) l r
theorem wVR_oz (l r : S) : Later (at_ .VR l (.o ;; .z ;; r)) (at_ .VR (.z ;; .o ;; l) r) :=
  win .VR [] [.o,.z] .VR [.z,.o] [] (by decide +kernel) l r
theorem wD0_z (l r : S) : Later (at_ .D0 l (.z ;; r)) (at_ .D1 (.d ;; l) r) :=
  win .D0 [] [.z] .D1 [.d] [] (by decide +kernel) l r
theorem wD1_z (l r : S) : Later (at_ .D1 l (.z ;; r)) (at_ .D1 (.d ;; l) r) :=
  win .D1 [] [.z] .D1 [.d] [] (by decide +kernel) l r
theorem wD1_o (l r : S) : Later (at_ .D1 l (.o ;; r)) (at_ .D0 (.d ;; l) r) :=
  win .D1 [] [.o] .D0 [.d] [] (by decide +kernel) l r

/-- The last blank pair takes two transitions to halt. -/
theorem wD1_halt (l r : S) : ∃ c, Runs 2 (at_ .D1 l (.d ;; r)) c ∧ c.q = 155 :=
  ⟨step (step (at_ .D1 l (.d ;; r))),
    .cons (show live 115 false = true by decide) (.cons (show live 104 false = true by decide) (.nil _)), by rfl⟩
end BitTape

/- A tree is a leaf 0 or a node 1 followed by its two subtrees.
   The evaluator works on the preorder encoding. -/
namespace BitTape

/-! ### Words over 1 (true) and 0 (false) -/
def lt : Bool → Let | true => .o | false => .z
def rb : List Bool → S → S
  | [], r => r
  | b::w, r => lt b ;; rb w r
/-- The word w, read from left to right, to the left of the boundary. -/
def lb : List Bool → S → S
  | [], l => l
  | b::w, l => lb w (lt b ;; l)
theorem rb_app (u v : List Bool) (r : S) : rb (u++v) r = rb u (rb v r) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append,rb,ih]
theorem lb_app (u v : List Bool) (l : S) : lb (u++v) l = lb v (lb u l) := by
  induction u generalizing l with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append,lb,ih]
def bl : S := fun _ => .d
theorem bl_eq : .d ;; bl = bl := by funext n; cases n <;> rfl

theorem passR (p : Port) (h : ∀ b l r, Later (at_ p l (lt b ;; r)) (at_ p (lt b ;; l) r))
    (w : List Bool) (l r : S) : Star (at_ p l (rb w r)) (at_ p (lb w l) r) := by
  induction w generalizing l with
  | nil => exact .refl _
  | cons b w ih => exact (h b l _).s.t (ih _)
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
theorem code_z : code .z = [false] := rfl
theorem code_n (a b : Tr) : code (.n a b) = true :: (code a ++ code b) := by simp [code,bd]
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
theorem Z0.snoc (s : List Bool) : Z0 (s ++ [false]) := .inr ⟨s,rfl⟩
theorem Z0.app {s : List Bool} (u : List Bool) (h : Z0 s) (hu : Z0 u) : Z0 (u ++ s) := by
  rcases h with rfl | ⟨w,rfl⟩
  · simpa using hu
  · exact .inr ⟨u ++ w, by simp⟩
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
theorem halt_step (n : Nat) : ∃ c, Later (K (List.replicate n false)) c ∧ c.q = 155 := by
  induction n with
  | zero =>
    obtain ⟨c,h,e⟩ := wD1_halt bl bl
    rw [bl_eq] at h
    exact ⟨c,⟨2,by decide,h⟩,e⟩
  | succ n ih =>
    obtain ⟨c,h,e⟩ := ih
    exact ⟨c,(more_step _).t h.s,e⟩

end BitTape

namespace BitTape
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

theorem tt_node (t : E) : ∃ a b, tt t = .n a b := by
  cases t with
  | var j => cases j <;> exact ⟨_,_,rfl⟩
  | lam p => exact ⟨_,_,rfl⟩
  | ap p q => exact ⟨_,_,rfl⟩
theorem rest_Z0 (s : List Cl) (k : Nat) : Z0 (rest s k) := by
  induction s with
  | nil =>
    cases k with
    | zero => exact .inl rfl
    | succ k => exact .inr ⟨List.replicate k false, by simp [rest,ents,← List.replicate_succ']⟩
  | cons x s ih =>
    have := ih.app _ (Z0.cd (ent x))
    simpa [rest,ents] using this
theorem rest_more (s : List Cl) (k j : Nat) :
    rest s k ++ List.replicate j false = rest s (k+j) := by
  simp [rest,List.append_assoc,List.replicate_append_replicate]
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
def Halts (m : Nat) (c : Cfg) : Prop := ∃ n, m ≤ n ∧ ∃ d, Runs n c d ∧ d.q = 155
theorem Many.halts {k m : Nat} {a b : Cfg} (h : Many k a b) (g : Halts m b) : Halts (k+m) a := by
  obtain ⟨x,hx,r⟩ := h
  obtain ⟨n,hn,d,r',e⟩ := g
  exact ⟨x+n, Nat.add_le_add hx hn, d, r.trans r', e⟩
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
end BitTape

set_option maxRecDepth 20000
namespace BitTape
open BBZ.DOne.T397 (program numeral397 chain)
open BBZ.DOne.Rev (V)

theorem run397 : Halts (chain V 16 + 2) (D (start program)) :=
  start_halts (BBZ.Head.observe numeral397)

end BitTape

namespace Link
open BitTape
open BBZ.DOne.T397 (chain program)
open BBZ.DOne.Rev (V)

def sim (f : Nat → Nat) (c : Cfg) : Multi.Cfg :=
  ⟨f c.q, fun i => (c.l i).toNat, fun i => (c.r i).toNat⟩

def ok (a : Multi.Rule) (n : Nat) (f : Nat → Nat) (q : Nat) (b : Bool) : Prop :=
  let t := act q b
  f q < n ∧ a (f q) b.toNat = t.1.toNat + 8*t.2.1.toNat + 16*f t.2.2

def Fits (a : Multi.Rule) (n : Nat) (f : Nat → Nat) : Prop :=
  f 155 = n ∧ ∀ q b, live q b = true → ok a n f q b

def test (a : Multi.Rule) (n : Nat) (f : Nat → Nat) : Bool :=
  decide (f 155 = n) && (List.range 155).all fun q => [false,true].all fun b =>
    !live q b || (decide (f q < n) && decide
      (a (f q) b.toNat = (act q b).1.toNat + 8*(act q b).2.1.toNat + 16*f (act q b).2.2))

theorem test_sound {a n f} (h : test a n f = true) : Fits a n f := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun q b hb => ?_⟩
  have lt := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).1
  have g := h.2 q (List.mem_range.mpr lt) b (by cases b <;> simp)
  simpa only [ok, hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] using g

theorem reduce {a n f} (h : Fits a n f) (c : Cfg) (hc : live c.q (c.r 0) = true) :
    Multi.step a (sim f c) = sim f (step c) := by
  have g := (h.2 c.q (c.r 0) hc).2
  unfold Multi.step
  simp only [sim,step,g]
  generalize act c.q (c.r 0) = t
  obtain ⟨w,d,p⟩ := t
  cases d <;> cases w <;> simp [go] <;> split <;> first | omega | skip
  all_goals simp only [Multi.Cfg.mk.injEq]
  all_goals refine ⟨by first | trivial | omega, ?_, ?_⟩ <;> first | rfl | skip
  all_goals funext i; rcases i with _|_|i <;> first | rfl | (simp [Multi.cons,cons]; omega)

theorem tailrun {a n f} (h : Fits a n f) {m c d} (r : Runs m c d) (e : d.q = 155) :
    Multi.Halts a n m (sim f c) := by
  induction r with
  | nil => simp only [Multi.Halts,sim,e,h.1]
  | cons hc _ ih => rw [Multi.Halts,reduce h _ hc]; exact ⟨(h.2 _ _ hc).1, ih e⟩

def pack : List Bool → Nat
  | [] => 0
  | true::w => 1 + 64*pack w
  | false::w => 9 + 64*pack w

theorem zero (i : Nat) : Multi.digits 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem left : Multi.digits 0 = fun i => (cl bl i).toNat := by
  funext i
  rw [zero]
  induction i using Nat.strongRecOn with
  | ind i ih => rcases i with _|_|i; rfl; rfl; exact ih i (by omega)

theorem right (w : List Bool) : Multi.digits (pack w) = fun i => (cr (rb w bl) i).toNat := by
  induction w with
  | nil =>
    funext i
    rw [pack,zero]
    induction i using Nat.strongRecOn with
    | ind i ih => rcases i with _|_|i; rfl; rfl; exact ih i (by omega)
  | cons b w ih =>
    funext i
    rw [rb,cr_cons]
    cases b <;> rcases i with _|_|i <;> simp [pack,Multi.digits,cons,BitTape.lt,Let.x,Let.y]
    all_goals first | omega | (rw [← congrFun ih i]; congr 1; omega)

theorem transfer {a n f} (h : Fits a n f) :
    ∃ s, chain V 16 + 2 ≤ s ∧ Multi.Halts a n s
     ⟨f 104, Multi.digits 0, Multi.digits (pack (start program))⟩ := by
  obtain ⟨s,hs,d,r,e⟩ := run397
  refine ⟨s,hs,?_⟩
  rw [left,right]
  exact tailrun h r e
end Link
