-- maxilism | CC BY 4.0 for original contributions
-- Free Return by hzyhhzy.
import Binary
import Contest

set_option autoImplicit false

namespace BB64x5

def transitions : String :=
  "0RQ1R[60]2RA3RA4RA_0L[59]1Ld2LD3Lc2LO_0RQ0R[52]3RA4RA2RC_0LT1LP3RJ3LE4LU_0R[58]1Rh2LF3LM4LP_1Li1LT2L[61]3L[59]4LI_0Ly0Rw3RJ4RA2RC_0RJ1RJ2L[60]4RJ4L[60]_1L[51]0L[53]2LK4RJ4L[59]_1R[54]1RH2RJ3RJ4RJ_0LA0RG2L[58]4RA4LL_1Ld0Rp3RA3L[60]4L[60]_0Lv1RX2L[59]3LN4L[60]_1RM1Rf2L[57]3L[56]4L[60]_0Lm1Lq2LO0RA0RA_0LD1LD2LQ3L[57]4LT_0Ru1RN2L[59]3LG4LR_1LO1Lg3RJ3L[56]2RC_1RZ0RV0RS0RA0RA_0LF0LR2LR3L[60]2RC_1Lp1LW2L[55]3LV4LX_0RG0Rb2LW3L[61]4LN_1Rs1Ln2L[60]3L[57]4L[56]_1Ll0Rz2LY3La4LR_0LM1RK3RA4RA4LT_0L[51]0L[57]2Lb3L[56]4L[57]_0RS0Rb2LR3LR4LR_1R[61]1Ro2Ld3Lj4Ls_0Lg1LB2Le3Li4LG_0Ly1Rw2L[55]3Lf4Lh_0RN1RN2L[57]3Lg4LT_1LF1LR2LR4RA4LR_0RE1RE2LQ3LT4LG_0Lt0Lj2LQ3L[56]4L[55]_1Ry0Ro2Lk3Lm4Li_1L[51]0LY2LN3Ll4LQ_1L[57]1Rw2L[56]4RA4LR_0Rb1LO2Ln3Lp4Lq_0RK0Lp2LG3Lo4L[56]_0Rc1Rc2L[60]3L[57]4LR_0Ro1RL2LH3Lo4La_0Rf1LO2Lo3Lr2R[62]_1RJ0R[55]2L[57]3LG4LG_0RX0Re2LN3Lt4Lz_0Rh1Rf2Lu3Lx4Ly_0LN0Rk2Lv3LQ4Lw_0RN0Lx2L[60]3L[58]2R[62]_0Rr0Rs2Lb3L[57]4LR_1RL1LR3RA3LG4Lw_1RE1Ru2L[58]3Lo4Lg_1RX1L[56]2LM3L[51]4L[53]_0LU1La2L[52]3LW4LL_1RC1RC2LY3LL4L[58]_1LP0RL2L[54]3Lr2RC_0Ld0LR2LL3LK4L[57]_1Rr1Lj3L[60]3L[60]4L[61]_0La0LI4RA0RA2R[62]_1RG1RI2LH2RC0RA_1RC1RY3LG3LG4L[60]_3R[62]1LB2LH2R[62]0RA_0RA1RA2LG2R[62]0RA_0Lj0L[56]3L[60]3L[60]4L[59]_3R[63]0RA3RJ4RJ2R[62]_1LB2L[63]3L[63]2R[63]0RA"

/- Each round computes to the left of the output and shuttles over the output.
   The shuttle lemmas hold for every output length. Cells are digits in base 8. -/
namespace Writer

/-- Number of rows, used as the halting state. -/
def stop : Nat := 64

/-- Action of state q on symbol b, twelve bits: write + 8*(1 = right) + 16*target. Target stop is halt.
    Symbols the machine does not have carry the padding action 0,R,stop. -/
def codeM : Nat := 0x4084084080083fa3f33f20114084084083ea09c09b0083fb4084084083b43c33c33802204084084080083ea0620090084084084080083ea0720113eb4084084083c406306318902940840840800802a0720890694084084083ea00800c0801904084084083d43c33c32212a94084084083940a30b21101c040840840802a2a33620b80f14084084083a40b31820290294084084080b41633421911404084084083543330c23811794084084081f42733a22d90494084084082f406300b1110b94084084081143931a22b82a84084084083ea3a33c23000d84084084082f41032e22380d04084084083143032d21e92084084084083242c30d21d81784084084080640633923780994084084083ea2a32720e11e84084084081942730720b92784084084081143933c21b91b84084084083842730622800a84084084082942832620e11a840840840811400c3822f93914084084081042430d21803314084084082142532322783194084084083743831022202c040840840806413310204904840840840811400c1121110514084084081341f33920d90d84084084082041e33722f93104084084080642131d20111f04084084082b42231c22793d94084084081141131121a81284084084083943831a239033040840840813400c00b0a90c04084084081141931823282414084084083843933c22612b94084084080d43d31621a806840840840817415337216128140840840802a3c311211005040840840800800812815840940840840802a38309b1f10e14084084081140633b20d92d84084084081343931020310304084084080080080e22912504084084083c43833921e90c94084084083c40d33b21792e04084084083c43c300b2881c14084084080b400c3a206800040840840809c09b09a0793694084084083b409c0a23503314084084083c409c3c209909840840840802a00c09b2f83104084084080843b33d21312114084084080f40c30522093a840840840814404309b0f113040840840802a00c00b3481084084084080e21b30321c13b040840840800c00b00a3c9108
def act (q b : Nat) : Nat := (codeM >>> (12*(8*q+b))) % 4096

/-- State, cells left of the head and cells from the head on, as base 8 numbers with the nearest cell
    in the units place. Finite numbers have zeros beyond, so this is exactly a two-way tape with
    finitely many nonzero cells, and the blank tape is ⟨q,0,0⟩. -/
structure Cfg where
  q : Nat
  l : Nat
  r : Nat
deriving DecidableEq

def step (c : Cfg) : Cfg :=
  if c.q = stop then c else
  let a := act c.q (c.r % 8)
  if a/8%2 = 1 then ⟨a/16, 8*c.l + a%8, c.r/8⟩
  else ⟨a/16, c.l/8, 8*(8*(c.r/8) + a%8) + c.l%8⟩
def iter : Nat → Cfg → Cfg
  | 0,c => c
  | n+1,c => iter n (step c)
def blank : Cfg := ⟨0,0,0⟩

open BBZ.Head
/-- The letters 0 and 1 of the evaluator's word (cells 11 and 10). -/
abbrev W := List Bool

def index : Nat → W
  | 0 => [true,false,false]
  | j+1 => true :: false :: index j
def term : E → W
  | .var j => index j
  | .lam p => true :: true :: false :: false :: term p
  | .ap p q => true :: true :: true :: false :: false :: (term p ++ term q)

theorem iter_add (m n : Nat) (c : Cfg) : iter (m+n) c = iter n (iter m c) := by
  induction m generalizing c with
  | zero => simp [iter]
  | succ m ih => rw [Nat.succ_add]; exact ih _

/-- Two cells per letter, the letter 1 is 10 and the letter 0 is 11. -/
def code : W → Nat
  | [] => 0
  | true::w => 1 + 64*code w
  | false::w => 9 + 64*code w
/-- The cells of w pushed on the left half. -/
def push : W → Nat → Nat
  | [],l => l
  | true::w,l => push w (64*l+8)
  | false::w,l => push w (64*l+9)
/-- The head enters the left half from the right, r is what it leaves behind. -/
def lft (q l r : Nat) : Cfg := ⟨q, l/8, l%8 + 8*r⟩

theorem cfg {q l r q' l' r' : Nat} (a : q = q') (b : l = l') (c : r = r') : Cfg.mk q l r = ⟨q',l',r'⟩ := by
  subst a b c; rfl

/-- One step to the right or to the left, from the value of the action. -/
theorem goR {l r : Nat} (q b w p : Nat) (hq : q ≠ stop) (hb : r % 8 = b)
    (h : act q b = w + 8 + 16*p) (hw : w < 8) : step ⟨q,l,r⟩ = ⟨p,8*l+w,r/8⟩ := by
  simp only [step,hq,hb,h,ite_false]
  rw [ite_eq_left (by omega)]
  exact cfg (by omega) (by omega) rfl
theorem goL {l r : Nat} (q b w p : Nat) (hq : q ≠ stop) (hb : r % 8 = b)
    (h : act q b = w + 16*p) (hw : w < 8) : step ⟨q,l,r⟩ = ⟨p,l/8,8*(8*(r/8)+w)+l%8⟩ := by
  simp only [step,hq,hb,h,ite_false]
  rw [ite_eq_right (by omega)]
  exact cfg (by omega) rfl (by omega)

/-- Expand one transition with explicit write, direction and target. -/
theorem toR {l r l' r' : Nat} (q b w p : Nat) (hq : q ≠ stop) (hb : r % 8 = b) (h : act q b = w + 8 + 16*p)
    (hw : w < 8) (hl : 8*l+w = l') (hr : r/8 = r') : step ⟨q,l,r⟩ = ⟨p,l',r'⟩ := by
  rw [goR q b w p hq hb h hw,hl,hr]
theorem toL {l r l' r' : Nat} (q b w p : Nat) (hq : q ≠ stop) (hb : r % 8 = b) (h : act q b = w + 16*p)
    (hw : w < 8) (hl : l/8 = l') (hr : 8*(8*(r/8)+w)+l%8 = r') : step ⟨q,l,r⟩ = ⟨p,l',r'⟩ := by
  rw [goL q b w p hq hb h hw,hl,hr]
theorem nb {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

/-! ### The shuttle -/
theorem right9 (w : W) : ∀ l z, iter (2*w.length) ⟨9,l,code w + 64^w.length*z⟩ = ⟨9,push w l,z⟩ := by
  induction w with
  | nil => intro l z; simp [iter,code,push]
  | cons b w ih =>
    intro l z
    have e : 64^(w.length+1)*z = 64*(64^w.length*z) := by rw [Nat.pow_succ,Nat.mul_comm _ 64,Nat.mul_assoc]
    cases b with
    | true =>
      rw [List.length_cons,show 2*(w.length+1) = 2*w.length+1+1 by omega,iter,iter,code,e,
        goR 9 1 1 7 (by decide) (by omega) (by decide +kernel) (by decide),
        goR 7 0 0 9 (by decide) (by omega) (by decide +kernel) (by decide)]
      refine Eq.trans ?_ (ih (64*l+8) z)
      exact congrArg _ (cfg rfl (by omega) (by omega))
    | false =>
      rw [List.length_cons,show 2*(w.length+1) = 2*w.length+1+1 by omega,iter,iter,code,e,
        goR 9 1 1 7 (by decide) (by omega) (by decide +kernel) (by decide),
        goR 7 1 1 9 (by decide) (by omega) (by decide +kernel) (by decide)]
      refine Eq.trans ?_ (ih (64*l+9) z)
      exact congrArg _ (cfg rfl (by omega) (by omega))
theorem right0 (w : W) : ∀ l z, iter (2*w.length) ⟨0,l,code w + 64^w.length*z⟩ = ⟨0,push w l,z⟩ := by
  induction w with
  | nil => intro l z; simp [iter,code,push]
  | cons b w ih =>
    intro l z
    have e : 64^(w.length+1)*z = 64*(64^w.length*z) := by rw [Nat.pow_succ,Nat.mul_comm _ 64,Nat.mul_assoc]
    cases b with
    | true =>
      rw [List.length_cons,show 2*(w.length+1) = 2*w.length+1+1 by omega,iter,iter,code,e,
        goR 0 1 1 60 (by decide) (by omega) (by decide +kernel) (by decide),
        goR 60 0 0 0 (by decide) (by omega) (by decide +kernel) (by decide)]
      refine Eq.trans ?_ (ih (64*l+8) z)
      exact congrArg _ (cfg rfl (by omega) (by omega))
    | false =>
      rw [List.length_cons,show 2*(w.length+1) = 2*w.length+1+1 by omega,iter,iter,code,e,
        goR 0 1 1 60 (by decide) (by omega) (by decide +kernel) (by decide),
        goR 60 1 1 0 (by decide) (by omega) (by decide +kernel) (by decide)]
      refine Eq.trans ?_ (ih (64*l+9) z)
      exact congrArg _ (cfg rfl (by omega) (by omega))
theorem left1 (w : W) : ∀ l r, iter (2*w.length) (lft 1 (push w l) r) = lft 1 l (code w + 64^w.length*r) := by
  induction w with
  | nil => intro l r; simp [iter,code,push]
  | cons b w ih =>
    intro l r
    have e : 64^(w.length+1)*r = 64*(64^w.length*r) := by rw [Nat.pow_succ,Nat.mul_comm _ 64,Nat.mul_assoc]
    rw [List.length_cons,show 2*(w.length+1) = 2*w.length+2 by omega,iter_add]
    cases b with
    | true =>
      rw [push,ih,code,e]
      simp only [lft,iter]
      rw [goL 1 0 0 59 (by decide) (by omega) (by decide +kernel) (by decide),
        goL 59 1 1 1 (by decide) (by omega) (by decide +kernel) (by decide)]
      exact cfg rfl (by omega) (by omega)
    | false =>
      rw [push,ih,code,e]
      simp only [lft,iter]
      rw [goL 1 1 1 28 (by decide) (by omega) (by decide +kernel) (by decide),
        goL 28 1 1 1 (by decide) (by omega) (by decide +kernel) (by decide)]
      exact cfg rfl (by omega) (by omega)

theorem code_snoc (w : W) (b : Bool) : code (w ++ [b]) = code w + 64^w.length*code [b] := by
  induction w with
  | nil => simp [code]
  | cons a w ih =>
    have e (z : Nat) : 64^(w.length+1)*z = 64*(64^w.length*z) := by rw [Nat.pow_succ,Nat.mul_comm _ 64,Nat.mul_assoc]
    cases a <;> simp only [List.cons_append,code,ih,List.length_cons,e] <;> omega

/-- Entering the output in state 9 appends the letter 1, in state 0 the letter 0. -/
theorem emit1 (w : W) (l : Nat) :
    iter (4*w.length+3) ⟨9,l,code w⟩ = lft 1 l (code (w ++ [true])) := by
  have a := right9 w l 0
  rw [Nat.mul_zero,Nat.add_zero] at a
  rw [show 4*w.length+3 = 2*w.length+(3+2*w.length) by omega,iter_add,a,iter_add]
  have b : ∀ p, iter 3 ⟨9,p,0⟩ = lft 1 p 1 := by
    intro p
    have h1 : step ⟨9,p,0⟩ = ⟨54,8*p+1,0⟩ :=
      toR 9 0 1 54 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h2 : step ⟨54,8*p+1,0⟩ = ⟨28,p,1⟩ :=
      toL 54 0 0 28 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h3 : step ⟨28,p,1⟩ = ⟨1,p/8,p%8+8*1⟩ :=
      toL 28 1 1 1 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    rw [iter,h1,iter,h2,iter,h3]; rfl
  rw [b,left1,code_snoc]; rfl
theorem emit0 (w : W) (l : Nat) :
    iter (4*w.length+9) ⟨0,l,code w⟩ = lft 1 l (code (w ++ [false])) := by
  have a := right0 w l 0
  rw [Nat.mul_zero,Nat.add_zero] at a
  rw [show 4*w.length+9 = 2*w.length+(9+2*w.length) by omega,iter_add,a,iter_add]
  have b : ∀ p, iter 9 ⟨0,p,0⟩ = lft 1 p 9 := by
    intro p
    have h1 : step ⟨0,p,0⟩ = ⟨16,8*p,0⟩ :=
      toR 0 0 0 16 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h2 : step ⟨16,8*p,0⟩ = ⟨45,64*p,0⟩ :=
      toR 16 0 0 45 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h3 : step ⟨45,64*p,0⟩ = ⟨13,8*p,0⟩ :=
      toL 45 0 0 13 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h4 : step ⟨13,8*p,0⟩ = ⟨12,64*p+1,0⟩ :=
      toR 13 0 1 12 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h5 : step ⟨12,64*p+1,0⟩ = ⟨46,8*p,1⟩ :=
      toL 12 0 0 46 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h6 : step ⟨46,8*p,1⟩ = ⟨48,p,0⟩ :=
      toL 46 1 0 48 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h7 : step ⟨48,p,0⟩ = ⟨11,8*p+1,0⟩ :=
      toR 48 0 1 11 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h8 : step ⟨11,8*p+1,0⟩ = ⟨28,p,9⟩ :=
      toL 11 0 1 28 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h9 : step ⟨28,p,9⟩ = ⟨1,p/8,p%8+8*9⟩ :=
      toL 28 1 1 1 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    rw [iter,h1,iter,h2,iter,h3,iter,h4,iter,h5,iter,h6,iter,h7,iter,h8,iter,h9]; rfl
  rw [b,left1,code_snoc]; rfl

/-! ### Local computation in a window of k cells to the right -/
/-- Run until the head leaves the window on the right. Returns state, left half, rest, steps. -/
def loc : Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | 0,q,l,r,_,n => (q,l,r+1,n)
  | f+1,q,l,r,k,n =>
    bif Nat.beq k 0 then (q,l,r,n) else
    bif Nat.beq q stop then (q,l,r+1,n) else
    let a := act q (r%8)
    bif Nat.beq (a/8%2) 1 then loc f (a/16) (8*l+a%8) (r/8) (k-1) (n+1)
    else loc f (a/16) (l/8) (8*(8*(r/8)+a%8)+l%8) (k+1) (n+1)

/-- A window that ends with rest 0 is a real computation, whatever stands to its right. -/
theorem loc_run (f : Nat) : ∀ {q l r k n q' l' n' : Nat} (w : Nat), loc f q l r k n = (q',l',0,n') →
    ∃ j, n' = n+j ∧ iter j ⟨q,l,r+8^k*w⟩ = ⟨q',l',w⟩ := by
  induction f with
  | zero => intro q l r k n q' l' n' w h; simp [loc] at h
  | succ f ih =>
    intro q l r k n q' l' n' w h
    rw [loc] at h
    by_cases hk : k = 0
    · subst hk
      simp only [Nat.beq_refl,Bool.cond_true,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact ⟨0,rfl,by simp [iter]⟩
    · have hk' : Nat.beq k 0 = false := nb hk
      rw [hk',Bool.cond_false] at h
      by_cases hq : q = stop
      · subst hq; simp at h
      · have hq' : Nat.beq q stop = false := nb hq
        rw [hq',Bool.cond_false] at h
        obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
        have p : 8^(k+1)*w = 8*(8^k*w) := by rw [Nat.pow_succ,Nat.mul_comm _ 8,Nat.mul_assoc]
        have p' : 8^(k+1+1)*w = 8*(8^(k+1)*w) := by rw [Nat.pow_succ _ (k+1),Nat.mul_comm _ 8,Nat.mul_assoc]
        have hr : (r+8^(k+1)*w)%8 = r%8 := by omega
        by_cases hd : act q (r%8)/8%2 = 1
        · have hd' : Nat.beq (act q (r%8)/8%2) 1 = true := by simpa using hd
          simp only [hd',Bool.cond_true,Nat.add_sub_cancel] at h
          obtain ⟨j,e,g⟩ := ih w h
          refine ⟨j+1,by omega,?_⟩
          rw [iter,← g]
          simp only [step,hq,hr,hd,ite_true,ite_false]
          exact congrArg _ (cfg rfl rfl (by omega))
        · have hd' : Nat.beq (act q (r%8)/8%2) 1 = false := nb hd
          simp only [hd',Bool.cond_false] at h
          obtain ⟨j,e,g⟩ := ih w h
          refine ⟨j+1,by omega,?_⟩
          rw [iter,← g]
          simp only [step,hq,hr,hd,ite_false]
          exact congrArg _ (cfg rfl rfl (by omega))

def last (l n : Nat) (acc : W) : Option (W × Nat) :=
  if l = 0 then some (acc,n) else none

theorem last_run {l n : Nat} {acc out : W} {N : Nat} (h : last l n acc = some (out,N)) :
    ∃ j, N = n+j ∧ iter j ⟨18,l,code acc.reverse⟩ = ⟨18,0,code out.reverse⟩ := by
  by_cases hl : l = 0
  · subst l
    simp only [last, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨0,rfl,rfl⟩
  · simp [last,hl] at h

/-- After m letters the head enters the cell before the output from the right in state 1.
    Returns the letters still to come and the number of steps to the entry D0 = 18. -/
def rounds : Nat → Nat → Nat → Nat → W → Option (W × Nat)
  | 0,_,_,_,_ => none
  | f+1,m,l,n,acc =>
    match loc 73 1 (l/8) (l%8) 1 n with
    | (q,l',r,n') =>
      bif Nat.beq r 0 then
        bif Nat.beq q 9 then rounds f (m+1) l' (n'+(4*m+3)) (true::acc) else
        bif Nat.beq q 0 then rounds f (m+1) l' (n'+(4*m+9)) (false::acc) else
        bif Nat.beq q 18 then last l' n' acc else none
      else none

theorem rounds_run (f : Nat) : ∀ {l n : Nat} {acc out : W} {N : Nat},
    rounds f acc.length l n acc = some (out,N) →
    ∃ j, N = n+j ∧ iter j (lft 1 l (code acc.reverse)) = ⟨18,0,code out.reverse⟩ := by
  induction f with
  | zero => intro l n acc out N h; cases h
  | succ f ih =>
    intro l n acc out N h
    rw [rounds] at h
    generalize hx : loc 73 1 (l/8) (l%8) 1 n = x at h
    obtain ⟨q,l',r,n'⟩ := x
    simp only at h
    by_cases hr : r = 0
    · subst hr
      simp only [Nat.beq_refl,Bool.cond_true] at h
      obtain ⟨j,e,g⟩ := loc_run 73 (code acc.reverse) hx
      rw [Nat.pow_one] at g
      by_cases h1 : q = 9
      · subst h1
        simp only [Nat.beq_refl,Bool.cond_true] at h
        obtain ⟨i,e',g'⟩ := ih (acc:=true::acc) h
        have em := emit1 acc.reverse l'
        rw [List.length_reverse] at em
        refine ⟨j+(4*acc.length+3)+i,by omega,?_⟩
        rw [iter_add,iter_add,lft,g,em,← List.reverse_cons]; exact g'
      · have h1' : Nat.beq q 9 = false := nb h1
        rw [h1',Bool.cond_false] at h
        by_cases h2 : q = 0
        · subst h2
          simp only [Nat.beq_refl,Bool.cond_true] at h
          obtain ⟨i,e',g'⟩ := ih (acc:=false::acc) h
          have em := emit0 acc.reverse l'
          rw [List.length_reverse] at em
          refine ⟨j+(4*acc.length+9)+i,by omega,?_⟩
          rw [iter_add,iter_add,lft,g,em,← List.reverse_cons]; exact g'
        · have h2' : Nat.beq q 0 = false := nb h2
          rw [h2',Bool.cond_false] at h
          by_cases h3 : q = 18
          · subst h3
            simp only [Nat.beq_refl,Bool.cond_true] at h
            obtain ⟨i,e',g'⟩ := last_run h
            exact ⟨j+i,by omega,by rw [iter_add,lft,g]; exact g'⟩
          · have h3' : Nat.beq q 18 = false := nb h3
            simp [h3'] at h
    · have hr' : Nat.beq r 0 = false := nb hr
      simp [hr'] at h

def first : Option (W × Nat) := rounds 799 1 306783378 63 [true]

theorem first_run {out : W} {N : Nat} (h : first = some (out,N)) :
    iter N blank = ⟨18,0,code out.reverse⟩ := by
  have start : iter 63 blank = lft 1 306783378 (code [true].reverse) := by decide +kernel
  obtain ⟨j,e,g⟩ := rounds_run 799 (acc:=[true]) (l:=306783378) (n:=63) h
  rw [e,iter_add,start]
  exact g

/-! ### The computation, cut into short kernel checks -/
/-- At most g rounds without the closing one. Letters are collected in p, newest first. -/
def go : Nat → Nat → Nat → Nat → W → Option (Nat × Nat × Nat × W)
  | 0,m,l,n,p => some (m,l,n,p)
  | g+1,m,l,n,p =>
    match loc 73 1 (l/8) (l%8) 1 n with
    | (q,l',r,n') =>
      bif Nat.beq r 0 then
        bif Nat.beq q 9 then go g (m+1) l' (n'+(4*m+3)) (true::p) else
        bif Nat.beq q 0 then go g (m+1) l' (n'+(4*m+9)) (false::p) else none
      else none

theorem go_app (g : Nat) : ∀ {m l n m' l' n' : Nat} {p p' : W} (f : Nat) (acc : W),
    go g m l n p = some (m',l',n',p') → rounds (g+f) m l n (p++acc) = rounds f m' l' n' (p'++acc) := by
  induction g with
  | zero =>
    intro m l n m' l' n' p p' f acc h
    simp only [go,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    rw [Nat.zero_add]
  | succ g ih =>
    intro m l n m' l' n' p p' f acc h
    rw [go] at h
    rw [Nat.succ_add,rounds]
    generalize loc 73 1 (l/8) (l%8) 1 n = x at h ⊢
    obtain ⟨q,a,r,b⟩ := x
    simp only at h ⊢
    cases hr : Nat.beq r 0 with
    | false => simp [hr] at h
    | true =>
      simp only [hr,Bool.cond_true] at h ⊢
      cases h1 : Nat.beq q 9 with
      | true => simp only [h1,Bool.cond_true] at h ⊢; exact ih f acc h
      | false =>
        simp only [h1,Bool.cond_false] at h ⊢
        cases h2 : Nat.beq q 0 with
        | true => simp only [h2,Bool.cond_true] at h ⊢; exact ih f acc h
        | false => simp [h2] at h

theorem go_rounds {g m l n m' l' n' : Nat} {p : W} (F f : Nat) (acc : W) (e : F = g+f)
    (h : go g m l n [] = some (m',l',n',p)) : rounds F m l n acc = rounds f m' l' n' (p++acc) := by
  subst e; exact go_app g f acc h
theorem tail_eq {f m l n N : Nat} {acc : W}
    (h1 : loc 73 1 (l/8) (l%8) 1 n = (18,0,0,N)) : rounds (f+1) m l n acc = some (acc,N) := by
  have a : Nat.beq 18 9 = false := by decide
  have b : Nat.beq 18 0 = false := by decide
  rw [rounds,h1]
  simp only [a,b,Nat.beq_refl,Bool.cond_true,Bool.cond_false,last,ite_true]

theorem part0 : go 25 1 306783378 63 [] =
    some (26,306784410,1843,[true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true]) := by decide +kernel
theorem part1 : go 25 26 306784410 1843 [] =
    some (51,340871322,6185,[false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true]) := by decide +kernel
theorem part2 : go 25 51 340871322 6185 [] =
    some (76,306792154,12983,[true,false,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false]) := by decide +kernel
theorem part3 : go 25 76 306792154 12983 [] =
    some (101,306784026,22259,[false,true,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true]) := by decide +kernel
theorem part4 : go 25 101 306784026 22259 [] =
    some (126,307312802,34023,[false,true,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true]) := by decide +kernel
theorem part5 : go 25 126 307312802 34023 [] =
    some (151,306820322,48339,[true,false,false,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false]) := by decide +kernel
theorem part6 : go 25 151 306820322 48339 [] =
    some (176,309405922,65155,[false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false]) := by decide +kernel
theorem part7 : go 25 176 309405922 65155 [] =
    some (201,311273250,84439,[false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,true]) := by decide +kernel
theorem part8 : go 25 201 311273250 84439 [] =
    some (226,306820243,106233,[false,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,false,true,false,true]) := by decide +kernel
theorem part9 : go 25 226 306820243 106233 [] =
    some (251,306787987,130575,[false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true]) := by decide +kernel
theorem part10 : go 25 251 306787987 130575 [] =
    some (276,579414163,157403,[false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true]) := by decide +kernel
theorem part11 : go 25 276 579414163 157403 [] =
    some (301,308880595,186715,[false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,false]) := by decide +kernel
theorem part12 : go 25 301 308880595 186715 [] =
    some (326,441075923,218487,[true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true,true,true,false,false,true,true,true]) := by decide +kernel
theorem part13 : go 25 326 441075923 218487 [] =
    some (351,307053723,252803,[true,true,false,false,true,false,false,true,true,true,false,false,true,false,false,true,true,true,false,false,true,true,true,false,false]) := by decide +kernel
theorem part14 : go 25 351 307053723 252803 [] =
    some (376,307349659,289585,[false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,false]) := by decide +kernel
theorem part15 : go 25 376 307349659 289585 [] =
    some (401,306783963,328907,[true,false,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true]) := by decide +kernel
theorem part16 : go 25 401 306783963 328907 [] =
    some (426,311310043,370743,[false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,true]) := by decide +kernel
theorem part17 : go 25 426 311310043 370743 [] =
    some (451,307119835,415099,[true,false,false,true,true,true,false,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true]) := by decide +kernel
theorem part18 : go 25 451 307119835 415099 [] =
    some (476,445200603,461957,[true,true,true,false,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,false]) := by decide +kernel
theorem part19 : go 25 476 445200603 461957 [] =
    some (501,306824475,511265,[true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true,false,false]) := by decide +kernel
theorem part20 : go 25 501 306824475 511265 [] =
    some (526,310977699,563081,[false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,false]) := by decide +kernel
theorem part21 : go 25 526 310977699 563081 [] =
    some (551,306848995,617369,[true,false,false,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,true,true,false]) := by decide +kernel
theorem part22 : go 25 551 306848995 617369 [] =
    some (576,311248099,674205,[true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true]) := by decide +kernel
theorem part23 : go 25 576 311248099 674205 [] =
    some (601,342443747,733549,[false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,false,false,true,false,true,false,true,false]) := by decide +kernel
theorem part24 : go 25 601 342443747 733549 [] =
    some (626,307079395,795401,[true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true]) := by decide +kernel
theorem part25 : go 25 626 307079395 795401 [] =
    some (651,307054819,859741,[true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false]) := by decide +kernel
theorem part26 : go 25 651 307054819 859741 [] =
    some (676,579417379,926581,[false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,true,false,false,true,false]) := by decide +kernel
theorem part27 : go 25 676 579417379 926581 [] =
    some (701,307078947,995929,[false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,true,true,false,false,true,false]) := by decide +kernel
theorem part28 : go 25 701 307078947 995929 [] =
    some (726,445232931,1067785,[true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,true,false,false,true,true,false,false,true]) := by decide +kernel
theorem part29 : go 25 726 445232931 1067785 [] =
    some (751,325691683,1142127,[true,true,false,false,true,true,false,false,true,false,true,false,false,true,true,false,false,true,false,true,false,false,true,false,false]) := by decide +kernel
theorem part30 : go 25 751 325691683 1142127 [] =
    some (776,307112227,1219033,[true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false]) := by decide +kernel
theorem part31 : go 18 776 307112227 1219033 [] =
    some (794,306783380,1275913,[false,false,false,true,false,false,true,false,true,false,false,true,true,true,false,false,true,false]) := by decide +kernel
theorem turn : loc 73 1 (306783380/8) (306783380%8) 1 1275913 = (18,0,0,1275936) := by decide +kernel
open BBZ.DOne.T397 in
theorem word : [false,false,false,true,false,false,true,false,true,false,false,true,true,true,false,false,true,false] ++
      ([true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false] ++
      ([true,true,false,false,true,true,false,false,true,false,true,false,false,true,true,false,false,true,false,true,false,false,true,false,false] ++
      ([true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,true,false,false,true,true,false,false,true] ++
      ([false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,true,true,false,false,true,false] ++
      ([false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,true,false,false,true,false] ++
      ([true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false] ++
      ([true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true] ++
      ([false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,false,false,true,false,true,false,true,false] ++
      ([true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true] ++
      ([true,false,false,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,true,true,false] ++
      ([false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,false] ++
      ([true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true,false,false] ++
      ([true,true,true,false,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,false] ++
      ([true,false,false,true,true,true,false,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true] ++
      ([false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,true] ++
      ([true,false,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true] ++
      ([false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,false] ++
      ([true,true,false,false,true,false,false,true,true,true,false,false,true,false,false,true,true,true,false,false,true,true,true,false,false] ++
      ([true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true,true,true,false,false,true,true,true] ++
      ([false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,false] ++
      ([false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true] ++
      ([false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true] ++
      ([false,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,false,true,false,true] ++
      ([false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,true] ++
      ([false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false] ++
      ([true,false,false,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false] ++
      ([false,true,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true] ++
      ([false,true,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true] ++
      ([true,false,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false] ++
      ([false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true] ++
      ([true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true] ++
      ([true])))))))))))))))))))))))))))))))) =
    (term program ++ [false]).reverse := by decide +kernel

open BBZ.DOne.T397 in
theorem computed : first = some ((term program ++ [false]).reverse,1275936) := by
  have s : first = rounds 799 1 306783378 63 [true] := rfl
  rw [s,go_rounds 799 774 _ rfl part0,
    go_rounds 774 749 _ rfl part1,
    go_rounds 749 724 _ rfl part2,
    go_rounds 724 699 _ rfl part3,
    go_rounds 699 674 _ rfl part4,
    go_rounds 674 649 _ rfl part5,
    go_rounds 649 624 _ rfl part6,
    go_rounds 624 599 _ rfl part7,
    go_rounds 599 574 _ rfl part8,
    go_rounds 574 549 _ rfl part9,
    go_rounds 549 524 _ rfl part10,
    go_rounds 524 499 _ rfl part11,
    go_rounds 499 474 _ rfl part12,
    go_rounds 474 449 _ rfl part13,
    go_rounds 449 424 _ rfl part14,
    go_rounds 424 399 _ rfl part15,
    go_rounds 399 374 _ rfl part16,
    go_rounds 374 349 _ rfl part17,
    go_rounds 349 324 _ rfl part18,
    go_rounds 324 299 _ rfl part19,
    go_rounds 299 274 _ rfl part20,
    go_rounds 274 249 _ rfl part21,
    go_rounds 249 224 _ rfl part22,
    go_rounds 224 199 _ rfl part23,
    go_rounds 199 174 _ rfl part24,
    go_rounds 174 149 _ rfl part25,
    go_rounds 149 124 _ rfl part26,
    go_rounds 124 99 _ rfl part27,
    go_rounds 99 74 _ rfl part28,
    go_rounds 74 49 _ rfl part29,
    go_rounds 49 24 _ rfl part30,
    go_rounds 24 6 _ rfl part31,
    tail_eq turn,word]

open BBZ.DOne.T397 in
/-- After 1275936 steps from the blank tape the 64x5 machine stands in state 18 on the
    program and the empty environment. All other cells contain zero. -/
theorem boot : iter 1275936 blank = ⟨18,0,code (term program ++ [false])⟩ := by
  have h := first_run computed
  rwa [List.reverse_reverse] at h

end Writer

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
open Writer
open BBZ.DOne.T397 (program chain)
open BBZ.DOne.Rev (V)

def image (q : Nat) := (0x403d3c3b3a3900380037363534333231302f2e2d2c2b2a2900282726252423222100201f1e1d1c1b1a19181716151400130000121110000f0e0d0c0b0a0900080706000500040003020001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (8*q)) % 256

theorem bounded : Multi.Bounded 64 5 act := by
  have h : (List.range 64).all (fun q => (List.range 5).all fun b =>
      decide (act q b % 8 < 5 ∧ act q b / 16 ≤ 64)) = true := by decide +kernel
  intro q b
  rw [List.all_eq_true] at h
  have g := h q.val (List.mem_range.mpr q.isLt)
  rw [List.all_eq_true] at g
  exact of_decide_eq_true (g b.val (List.mem_range.mpr b.isLt))

theorem matches_table : Link.Fits act 64 image :=
  Link.test_sound (by decide +kernel)

def castPack (c : Cfg) : Multi.Pack := ⟨c.q,c.l,c.r⟩
theorem cast_step (c : Cfg) :
    castPack (step c) = Multi.next act stop (castPack c) := by
  by_cases h : c.q = stop
  · simp [step,Multi.next,castPack,h]
  · by_cases e : act c.q (c.r % 8) / 8 % 2 = 1 <;> simp [step,Multi.next,castPack,h,e]

theorem cast_iter (m : Nat) (c : Cfg) :
    castPack (iter m c) = Multi.iter act stop m (castPack c) := by
  induction m generalizing c with
  | zero => rfl
  | succ i ih => rw [iter,Multi.iter,ih,cast_step]

theorem code_ok (w : List Bool) : code w = Link.pack w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [code,Link.pack,ih]

theorem startup : Multi.iter act 64 1275936 ⟨0,0,0⟩ =
    ⟨image 104, 0, Link.pack (BitTape.start program)⟩ := by
  have h := congrArg castPack boot
  rw [cast_iter] at h
  rw [show BitTape.start program = term program ++ [false] by decide +kernel,← code_ok]
  exact h

def machine : TM.Physical 64 5 := Multi.table 64 5 act bounded

theorem result : ∃ t, machine.Halts t ∧ (∀ s, machine.Halts s → s = t) ∧
    Loader.number + 1275939 ≤ t ∧ t ≤ LaverStacks.BB 64 5 := by
  obtain ⟨s,hs,endrun⟩ := Link.transfer matches_table
  have go : machine.Halts (1275936+s) :=
    Multi.startup bounded (by decide) (by decide) startup (by decide) endrun
  have h := BBZ.DOne.T397.exceeds
  have margin (x y z : Nat) (i : x < y) (j : y+2 ≤ z) : x+1275939 ≤ 1275936+z := by omega
  exact ⟨_,go,fun _ r => r.unique go, margin _ _ _ h hs, (LaverStacks.bb_spec 64 5).2 _ _ go⟩

theorem bound : Loader.number + 1275939 ≤ LaverStacks.BB 64 5 := by
  obtain ⟨_,_,_,h,g⟩ := result
  exact Nat.le_trans h g

#guard String.ofList (Multi.compact 64 5 machine) == transitions

end BB64x5

#print axioms BB64x5.result
#print axioms BB64x5.bound
