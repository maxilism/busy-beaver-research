-- maxilism | CC BY 4.0 for original contributions
-- Free Return evaluator and local windows by hzyhhzy.
set_option autoImplicit false
namespace FreeReturn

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

/-- Exactly n transitions, none of them from the halt state. -/
inductive Runs : Nat → Cfg → Cfg → Prop
  | nil (c) : Runs 0 c c
  | cons {n c d} : c.q ≠ 155 → Runs n (step c) d → Runs (n+1) c d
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
    if q = 155 then none else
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

theorem one (h : a.q ≠ 155) : Later a (step a) := ⟨1, Nat.le_refl _, .cons h (.nil _)⟩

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
      by_cases hq : q = 155
      · rw [ite_eq_left hq] at h; cases h
      rw [ite_eq_right hq] at h
      have s := one (a := ⟨q, pre L l, pre (b::R) r⟩) hq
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
    .cons (show ¬ (115 = 155) by decide) (.cons (show ¬ (104 = 155) by decide) (.nil _)), by rfl⟩
end FreeReturn
