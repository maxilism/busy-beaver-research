-- maxilism | CC BY 4.0 for original contributions
-- Free Return by hzyhhzy.
import Binary
import Contest

set_option autoImplicit false

namespace BB84x4

def transitions : String :=
  "0RK0RA2RA3RA_3R[82]0RA3R[82]2RB_3RA0RA3RA3LB_0L[64]1Li2Ra3LC_0RV0R[57]2Rl3Rx_3RA0RA3RA3LC_0LY1LT3L[81]3Lg_0R[63]1Rm2Rv3Ra_1Ln1LY2LC3LF_0L[54]0R[52]2Ra3RV_0RN1RN2LJ3RQ_1L[56]0L[58]2LK3LU_0RU1LS2LD3LF_1R[59]1RK3RA3LT_0LU0RJ2LI3Rh_1Li0Ru2LO3RW_0L[51]1Rd2LP3LM_1RQ1Rk2L[81]3L[81]_0L[83]1Lv2RJ3R[58]_0LG1LG2R[73]3LG_0RV1R[65]2R[61]3LO_0Rz1RR2LU3Lt_1LS1Ll2LE3L[52]_1RZ0Rb2LW3L[71]_0LI0LW2LH3LX_1Lu1Lc2LR3L[52]_0RJ0Rg2LT3La_1Rx1Ls2Lb3LY_1Lr0R[55]2LC3Lc_0LQ1RO2Ld3LP_0L[56]0L[62]2Le3RS_0RX0Rg2R[56]3Rh_1R[66]1Rt2LS3LK_0Ll1LD2Rz3R[74]_0L[54]1R[52]2Li3Lf_0RR1RR2LC3LI_1LI1LW2LM3L[71]_0RH1RH2La3LN_0Ly0Lp2Lm3Ll_2LF0RA2LF3Rn_1R[54]0Rt2Lo3Ln_1L[56]0Le2Lp3Li_1L[62]1R[52]2Lg3Lq_0RO0Lu2LH3Lr_0Rh1Rh2R[73]3LD_0Rt1RP2LG3LS_0Rk1LS2Lu3L[60]_1RN0R[60]2LS3LC_0Rd0Rj2Lw3Lv_0Rm1Rk2Lh3Lx_0LR0Rq2Ly3Ls_0RR0L[53]2LE3Lz_0Rw0Rx2Rb3LJ_1RP1LW2L[52]3L[51]_1RH1Rz2L[53]3Lj_1Rd1L[61]2LD3L[54]_0La1Lf2L[55]3LV_1RE1RE2L[56]3LU_1LT0RP2Lo3LH_0Li0LW2L[58]3L[57]_1Rw1Lp2R[72]3LI_0Lf0LL2L[60]3Lt_1RJ1RL2L[61]3L[52]_1RE1Re2R[53]3Rw_0L[80]1LD2L[63]3LO_0RU1RU2L[64]3L[62]_0Lp0L[61]2L[65]3Lo_0RA0RA2LJ3L[66]_0RA0RA2L[67]3L[59]_0RA0RA2L[68]3LQ_0RA0RA2Lt3L[71]_0RA0RA2Rc3Rj_0RA0RA2L[71]3L[70]_0RA0RA2Lw3Lk_0RA0RA2LG3L[73]_0RA0RA2L[74]3L[72]_0RA0RA2L[75]3L[69]_0RA0RA2L[76]3LL_2Lo0RA2Lo3L[77]_2L[78]0RA2L[78]3L[71]_2L[79]0RA2L[79]3L[63]_0RA0RA3RA2RB_0RM0RA2R[82]3R[82]_0Rg1LS1L[83]1L[83]"

/- Each round computes to the left of the output and shuttles over the output.
   The shuttle lemmas hold for every output length. Cells are digits in base 8. -/
namespace Writer

/-- Number of rows, used as the halting state. -/
def stop : Nat := 84

/-- Action of state q on symbol b, twelve bits: write + 8*(1 = right) + 16*target. Target stop is halt.
    Symbols the machine does not have carry the padding action 0,R,stop. -/
def codeM : Nat := 0x5485485485485315311211f854854854854852b52a0080c854854854854801a00b0080085485485485483f34f20084f25485485485484734e20084e25485485485484d32720082725485485485480b34c20080085485485485484534b20080085485485485484834a20080085485485485484930620080085485485485482332f200800854854854854846347200800854854854854822b1ba0080085485485485484732c20080085485485485481034420080085485485485483b34320080085485485485484230920080085485485485482734123d02805485485485483e34021491485485485485480e33f20315005485485485482fb35a1d90495485485485483433d20b90995485485485482c33c20b01e054854854854808348a2812f95485485485483933a21602105485485485480732720f81315485485485481433820490495485485485481533721e11905485485485483630323d11c95485485485482233523290795485485485483333421610f95485485485480931aa3082f85485485485483230423501185485485485482b33122981105485485485483032022392585485485485482e32f22281c85485485485480231223c80d95485485485483c32d21212385485485485481230620f92c854854854854803349a2092085485485485482a30722d00e85485485485482931f23493e15485485485482132821d03815485485485482632722c836954854854854826b0520080525485485485482432522803105485485485480d31920790785485485485484730c21610815485485485480830221191185485485485481e32123493605485485485484ab32a0312405485485485480a31222c942954854854854820b38a1f817854854854854812b1d23e03805485485485480f31c20e91005485485485481b30223782a15485485485481831a22b13095485485485481931321f80985485485485483431121b12d15485485485481730721600805485485485484731621a85495485485485483430422411215485485485482c31421193285485485485480e33da41915854854854854806349a0610605485485485483ab09a2e15305485485485485135122391095485485485480c30f21c933054854854854816b0e22d821154854854854820b08209814054854854854813300b0a93b95485485485480530321211485485485485481430a23a038154854854854810b0920d90d854854854854815b19a34836054854854854805302218126154854854854819b2ea2593f85485485485481f351313118054854854854802300b00800b54854854854830b24a39815854854854854802319a21140054854854854801300b00800b54854854854801a52b00852b54854854854800b00a0080a8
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
theorem right13 (w : W) : ∀ l z, iter (2*w.length) ⟨13,l,code w + 64^w.length*z⟩ = ⟨13,push w l,z⟩ := by
  induction w with
  | nil => intro l z; simp [iter,code,push]
  | cons b w ih =>
    intro l z
    have e : 64^(w.length+1)*z = 64*(64^w.length*z) := by rw [Nat.pow_succ,Nat.mul_comm _ 64,Nat.mul_assoc]
    cases b with
    | true =>
      rw [List.length_cons,show 2*(w.length+1) = 2*w.length+1+1 by omega,iter,iter,code,e,
        goR 13 1 1 10 (by decide) (by omega) (by decide +kernel) (by decide),
        goR 10 0 0 13 (by decide) (by omega) (by decide +kernel) (by decide)]
      refine Eq.trans ?_ (ih (64*l+8) z)
      exact congrArg _ (cfg rfl (by omega) (by omega))
    | false =>
      rw [List.length_cons,show 2*(w.length+1) = 2*w.length+1+1 by omega,iter,iter,code,e,
        goR 13 1 1 10 (by decide) (by omega) (by decide +kernel) (by decide),
        goR 10 1 1 13 (by decide) (by omega) (by decide +kernel) (by decide)]
      refine Eq.trans ?_ (ih (64*l+9) z)
      exact congrArg _ (cfg rfl (by omega) (by omega))
theorem right20 (w : W) : ∀ l z, iter (2*w.length) ⟨20,l,code w + 64^w.length*z⟩ = ⟨20,push w l,z⟩ := by
  induction w with
  | nil => intro l z; simp [iter,code,push]
  | cons b w ih =>
    intro l z
    have e : 64^(w.length+1)*z = 64*(64^w.length*z) := by rw [Nat.pow_succ,Nat.mul_comm _ 64,Nat.mul_assoc]
    cases b with
    | true =>
      rw [List.length_cons,show 2*(w.length+1) = 2*w.length+1+1 by omega,iter,iter,code,e,
        goR 20 1 1 65 (by decide) (by omega) (by decide +kernel) (by decide),
        goR 65 0 0 20 (by decide) (by omega) (by decide +kernel) (by decide)]
      refine Eq.trans ?_ (ih (64*l+8) z)
      exact congrArg _ (cfg rfl (by omega) (by omega))
    | false =>
      rw [List.length_cons,show 2*(w.length+1) = 2*w.length+1+1 by omega,iter,iter,code,e,
        goR 20 1 1 65 (by decide) (by omega) (by decide +kernel) (by decide),
        goR 65 1 1 20 (by decide) (by omega) (by decide +kernel) (by decide)]
      refine Eq.trans ?_ (ih (64*l+9) z)
      exact congrArg _ (cfg rfl (by omega) (by omega))
theorem left3 (w : W) : ∀ l r, iter (2*w.length) (lft 3 (push w l) r) = lft 3 l (code w + 64^w.length*r) := by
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
      rw [goL 3 0 0 64 (by decide) (by omega) (by decide +kernel) (by decide),
        goL 64 1 1 3 (by decide) (by omega) (by decide +kernel) (by decide)]
      exact cfg rfl (by omega) (by omega)
    | false =>
      rw [push,ih,code,e]
      simp only [lft,iter]
      rw [goL 3 1 1 33 (by decide) (by omega) (by decide +kernel) (by decide),
        goL 33 1 1 3 (by decide) (by omega) (by decide +kernel) (by decide)]
      exact cfg rfl (by omega) (by omega)

theorem code_snoc (w : W) (b : Bool) : code (w ++ [b]) = code w + 64^w.length*code [b] := by
  induction w with
  | nil => simp [code]
  | cons a w ih =>
    have e (z : Nat) : 64^(w.length+1)*z = 64*(64^w.length*z) := by rw [Nat.pow_succ,Nat.mul_comm _ 64,Nat.mul_assoc]
    cases a <;> simp only [List.cons_append,code,ih,List.length_cons,e] <;> omega

/-- Entering the output in state 13 appends the letter 1, in state 20 the letter 0. -/
theorem emit1 (w : W) (l : Nat) :
    iter (4*w.length+3) ⟨13,l,code w⟩ = lft 3 l (code (w ++ [true])) := by
  have a := right13 w l 0
  rw [Nat.mul_zero,Nat.add_zero] at a
  rw [show 4*w.length+3 = 2*w.length+(3+2*w.length) by omega,iter_add,a,iter_add]
  have b : ∀ p, iter 3 ⟨13,p,0⟩ = lft 3 p 1 := by
    intro p
    have h1 : step ⟨13,p,0⟩ = ⟨59,8*p+1,0⟩ :=
      toR 13 0 1 59 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h2 : step ⟨59,8*p+1,0⟩ = ⟨33,p,1⟩ :=
      toL 59 0 0 33 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h3 : step ⟨33,p,1⟩ = ⟨3,p/8,p%8+8*1⟩ :=
      toL 33 1 1 3 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    rw [iter,h1,iter,h2,iter,h3]; rfl
  rw [b,left3,code_snoc]; rfl
theorem emit0 (w : W) (l : Nat) :
    iter (4*w.length+9) ⟨20,l,code w⟩ = lft 3 l (code (w ++ [false])) := by
  have a := right20 w l 0
  rw [Nat.mul_zero,Nat.add_zero] at a
  rw [show 4*w.length+9 = 2*w.length+(9+2*w.length) by omega,iter_add,a,iter_add]
  have b : ∀ p, iter 9 ⟨20,p,0⟩ = lft 3 p 9 := by
    intro p
    have h1 : step ⟨20,p,0⟩ = ⟨21,8*p,0⟩ :=
      toR 20 0 0 21 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h2 : step ⟨21,8*p,0⟩ = ⟨50,64*p,0⟩ :=
      toR 21 0 0 50 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h3 : step ⟨50,64*p,0⟩ = ⟨17,8*p,0⟩ :=
      toL 50 0 0 17 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h4 : step ⟨17,8*p,0⟩ = ⟨16,64*p+1,0⟩ :=
      toR 17 0 1 16 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h5 : step ⟨16,64*p+1,0⟩ = ⟨51,8*p,1⟩ :=
      toL 16 0 0 51 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h6 : step ⟨51,8*p,1⟩ = ⟨53,p,0⟩ :=
      toL 51 1 0 53 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h7 : step ⟨53,p,0⟩ = ⟨15,8*p+1,0⟩ :=
      toR 53 0 1 15 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h8 : step ⟨15,8*p+1,0⟩ = ⟨33,p,9⟩ :=
      toL 15 0 1 33 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h9 : step ⟨33,p,9⟩ = ⟨3,p/8,p%8+8*9⟩ :=
      toL 33 1 1 3 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    rw [iter,h1,iter,h2,iter,h3,iter,h4,iter,h5,iter,h6,iter,h7,iter,h8,iter,h9]; rfl
  rw [b,left3,code_snoc]; rfl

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

/-- The closing round enters the output in state 12, turns at its first cell and ends in D0 = 23.
    Any cleanup of the left half is part of this local computation. -/
def last (l n : Nat) (acc : W) : Option (W × Nat) :=
  bif acc.isEmpty then none else
  match loc 83 18 (l/8) (l%8) 1 (n+1) with
  | (q,l',r,n') => bif Nat.beq r 0 && (Nat.beq q 23 && Nat.beq l' 0) then some (acc,n') else none

theorem last_run {l n : Nat} {acc out : W} {N : Nat} (h : last l n acc = some (out,N)) :
    ∃ j, N = n+j ∧ iter j ⟨12,l,code acc.reverse⟩ = ⟨23,0,code out.reverse⟩ := by
  unfold last at h
  cases acc with
  | nil => simp at h
  | cons b acc =>
    simp only [List.isEmpty_cons,Bool.cond_false] at h
    generalize hx : loc 83 18 (l/8) (l%8) 1 (n+1) = x at h
    obtain ⟨q,l',r,n'⟩ := x
    simp only at h
    cases hc : (Nat.beq r 0 && (Nat.beq q 23 && Nat.beq l' 0)) with
    | false => simp [hc] at h
    | true =>
      rw [hc] at h
      simp only [Bool.cond_true,Option.some.injEq,Prod.mk.injEq] at h
      simp only [Bool.and_eq_true] at hc
      have h1 := Nat.eq_of_beq_eq_true hc.1
      have h2 := Nat.eq_of_beq_eq_true hc.2.1
      have h3 := Nat.eq_of_beq_eq_true hc.2.2
      subst h1 h2 h3
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨j,e,g⟩ := loc_run 83 (code (b::acc).reverse) hx
      have odd : code (b::acc).reverse % 8 = 1 := by
        cases hw : (b::acc).reverse with
        | nil => simp at hw
        | cons a w => cases a <;> simp only [code] <;> omega
      refine ⟨1+j,by omega,?_⟩
      rw [iter_add,iter,iter,toL 12 1 1 18 (by decide) odd (by decide +kernel) (by decide) rfl rfl,← g]
      exact congrArg _ (cfg rfl rfl (by omega))

/-- After m letters the head enters the cell before the output from the right in state 3.
    Returns the letters still to come and the number of steps to the entry D0 = 23. -/
def rounds : Nat → Nat → Nat → Nat → W → Option (W × Nat)
  | 0,_,_,_,_ => none
  | f+1,m,l,n,acc =>
    match loc 83 3 (l/8) (l%8) 1 n with
    | (q,l',r,n') =>
      bif Nat.beq r 0 then
        bif Nat.beq q 13 then rounds f (m+1) l' (n'+(4*m+3)) (true::acc) else
        bif Nat.beq q 20 then rounds f (m+1) l' (n'+(4*m+9)) (false::acc) else
        bif Nat.beq q 12 then last l' n' acc else none
      else none

theorem rounds_run (f : Nat) : ∀ {l n : Nat} {acc out : W} {N : Nat},
    rounds f acc.length l n acc = some (out,N) →
    ∃ j, N = n+j ∧ iter j (lft 3 l (code acc.reverse)) = ⟨23,0,code out.reverse⟩ := by
  induction f with
  | zero => intro l n acc out N h; cases h
  | succ f ih =>
    intro l n acc out N h
    rw [rounds] at h
    generalize hx : loc 83 3 (l/8) (l%8) 1 n = x at h
    obtain ⟨q,l',r,n'⟩ := x
    simp only at h
    by_cases hr : r = 0
    · subst hr
      simp only [Nat.beq_refl,Bool.cond_true] at h
      obtain ⟨j,e,g⟩ := loc_run 83 (code acc.reverse) hx
      rw [Nat.pow_one] at g
      by_cases h1 : q = 13
      · subst h1
        simp only [Nat.beq_refl,Bool.cond_true] at h
        obtain ⟨i,e',g'⟩ := ih (acc:=true::acc) h
        have em := emit1 acc.reverse l'
        rw [List.length_reverse] at em
        refine ⟨j+(4*acc.length+3)+i,by omega,?_⟩
        rw [iter_add,iter_add,lft,g,em,← List.reverse_cons]; exact g'
      · have h1' : Nat.beq q 13 = false := nb h1
        rw [h1',Bool.cond_false] at h
        by_cases h2 : q = 20
        · subst h2
          simp only [Nat.beq_refl,Bool.cond_true] at h
          obtain ⟨i,e',g'⟩ := ih (acc:=false::acc) h
          have em := emit0 acc.reverse l'
          rw [List.length_reverse] at em
          refine ⟨j+(4*acc.length+9)+i,by omega,?_⟩
          rw [iter_add,iter_add,lft,g,em,← List.reverse_cons]; exact g'
        · have h2' : Nat.beq q 20 = false := nb h2
          rw [h2',Bool.cond_false] at h
          by_cases h3 : q = 12
          · subst h3
            simp only [Nat.beq_refl,Bool.cond_true] at h
            obtain ⟨i,e',g'⟩ := last_run h
            exact ⟨j+i,by omega,by rw [iter_add,lft,g]; exact g'⟩
          · have h3' : Nat.beq q 12 = false := nb h3
            simp [h3'] at h
    · have hr' : Nat.beq r 0 = false := nb hr
      simp [hr'] at h

/-- The first round moves the head from cell 0 to cell 2. -/
def first : Option (W × Nat) :=
  match loc 83 0 0 0 2 0 with
  | (q,l,r,n) => bif Nat.beq r 0 && Nat.beq q 13 then rounds 799 1 l (n+3) [true] else none

theorem first_run {out : W} {N : Nat} (h : first = some (out,N)) :
    iter N blank = ⟨23,0,code out.reverse⟩ := by
  unfold first at h
  generalize hx : loc 83 0 0 0 2 0 = x at h
  obtain ⟨q,l,r,n⟩ := x
  simp only at h
  by_cases hr : r = 0
  · by_cases hq : q = 13
    · subst hr hq
      simp only [Nat.beq_refl,Bool.and_self,Bool.cond_true] at h
      obtain ⟨j,e,g⟩ := loc_run 83 0 hx
      obtain ⟨i,e',g'⟩ := rounds_run 799 (acc:=[true]) h
      have em := emit1 [] l
      simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add] at g em e
      rw [show N = j+(4*([]:W).length+3)+i by simp only [List.length_nil]; omega,iter_add,iter_add,blank,g]
      exact em ▸ g'
    · have : Nat.beq q 13 = false := nb hq
      simp [this] at h
  · have : Nat.beq r 0 = false := nb hr
    simp [this] at h

/-! ### The computation, cut into short kernel checks -/
/-- At most g rounds without the closing one. Letters are collected in p, newest first. -/
def go : Nat → Nat → Nat → Nat → W → Option (Nat × Nat × Nat × W)
  | 0,m,l,n,p => some (m,l,n,p)
  | g+1,m,l,n,p =>
    match loc 83 3 (l/8) (l%8) 1 n with
    | (q,l',r,n') =>
      bif Nat.beq r 0 then
        bif Nat.beq q 13 then go g (m+1) l' (n'+(4*m+3)) (true::p) else
        bif Nat.beq q 20 then go g (m+1) l' (n'+(4*m+9)) (false::p) else none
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
    generalize loc 83 3 (l/8) (l%8) 1 n = x at h ⊢
    obtain ⟨q,a,r,b⟩ := x
    simp only at h ⊢
    cases hr : Nat.beq r 0 with
    | false => simp [hr] at h
    | true =>
      simp only [hr,Bool.cond_true] at h ⊢
      cases h1 : Nat.beq q 13 with
      | true => simp only [h1,Bool.cond_true] at h ⊢; exact ih f acc h
      | false =>
        simp only [h1,Bool.cond_false] at h ⊢
        cases h2 : Nat.beq q 20 with
        | true => simp only [h2,Bool.cond_true] at h ⊢; exact ih f acc h
        | false => simp [h2] at h

theorem go_rounds {g m l n m' l' n' : Nat} {p : W} (F f : Nat) (acc : W) (e : F = g+f)
    (h : go g m l n [] = some (m',l',n',p)) : rounds F m l n acc = rounds f m' l' n' (p++acc) := by
  subst e; exact go_app g f acc h
theorem first_eq {l n : Nat} (h : loc 83 0 0 0 2 0 = (13,l,0,n)) :
    first = rounds 799 1 l (n+3) [true] := by
  unfold first
  rw [h]
  simp only [Nat.beq_refl,Bool.and_self,Bool.cond_true]
theorem tail_eq {f m l n l' n' N : Nat} {acc : W} (ha : acc.isEmpty = false)
    (h1 : loc 83 3 (l/8) (l%8) 1 n = (12,l',0,n'))
    (h2 : loc 83 18 (l'/8) (l'%8) 1 (n'+1) = (23,0,0,N)) : rounds (f+1) m l n acc = some (acc,N) := by
  have a : Nat.beq 12 13 = false := by decide
  have b : Nat.beq 12 20 = false := by decide
  rw [rounds,h1]
  simp only [a,b,Nat.beq_refl,Bool.cond_true,Bool.cond_false]
  unfold last
  rw [ha,h2]
  simp only [Nat.beq_refl,Bool.and_self,Bool.cond_true,Bool.cond_false]

theorem start : loc 83 0 0 0 2 0 = (13,0,0,2) := by decide +kernel
theorem part0 : go 25 1 0 5 [] =
    some (26,965055852655744,2103,[true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true]) := by decide +kernel
theorem part1 : go 25 26 965055852655744 2103 [] =
    some (51,61763650807477376,6889,[false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true]) := by decide +kernel
theorem part2 : go 25 51 61763650807477376 6889 [] =
    some (76,2635254109915657344,14485,[true,false,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false]) := by decide +kernel
theorem part3 : go 25 76 2635254109915657344 14485 [] =
    some (101,2635249163069633664,24357,[false,true,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true]) := by decide +kernel
theorem part4 : go 25 101 2635249163069633664 24357 [] =
    some (126,2635289355354977408,36643,[false,true,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true]) := by decide +kernel
theorem part5 : go 25 126 2635289355354977408 36643 [] =
    some (151,21082028480322679936,51677,[true,false,false,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false]) := by decide +kernel
theorem part6 : go 25 151 21082028480322679936 51677 [] =
    some (176,1349247570940955276416,69229,[false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false]) := by decide +kernel
theorem part7 : go 25 176 1349247570940955276416 69229 [] =
    some (201,1349247571559430567040,89075,[false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,true]) := by decide +kernel
theorem part8 : go 25 201 1349247571559430567040 89075 [] =
    some (226,1349247566534201390208,111515,[false,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,false,true,false,true]) := by decide +kernel
theorem part9 : go 25 226 1349247566534201390208 111515 [] =
    some (251,1349247571002041119872,136447,[false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true]) := by decide +kernel
theorem part10 : go 25 251 1349247571002041119872 136447 [] =
    some (276,1350547136570528183424,163817,[false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true]) := by decide +kernel
theorem part11 : go 25 276 1350547136570528183424 163817 [] =
    some (301,1349247606185473684608,193889,[false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,false]) := by decide +kernel
theorem part12 : go 25 301 1349247606185473684608 193889 [] =
    some (326,690825292528281721844864,226613,[true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true,true,true,false,false,true,true,true]) := by decide +kernel
theorem part13 : go 25 326 690825292528281721844864 226613 [] =
    some (351,5531905655020896492795008,261855,[true,true,false,false,true,false,false,true,true,true,false,false,true,false,false,true,true,true,false,false,true,true,true,false,false]) := by decide +kernel
theorem part14 : go 25 351 5531905655020896492795008 261855 [] =
    some (376,353697753765140654648538240,299803,[false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,false]) := by decide +kernel
theorem part15 : go 25 376 353697753765140654648538240 299803 [] =
    some (401,353697155381146840162186368,339957,[true,false,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true]) := by decide +kernel
theorem part16 : go 25 401 353697155381146840162186368 339957 [] =
    some (426,353697745550856409301464192,382769,[false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,true]) := by decide +kernel
theorem part17 : go 25 426 353697745550856409301464192 382769 [] =
    some (451,353734943410281044612297856,428161,[true,false,false,true,true,true,false,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true]) := by decide +kernel
theorem part18 : go 25 451 353734943410281044612297856 428161 [] =
    some (476,353740319627372214415602816,476075,[true,true,true,false,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,false]) := by decide +kernel
theorem part19 : go 25 476 353740319627372214415602816 476075 [] =
    some (501,353697154225934503078868096,526307,[true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true,false,false]) := by decide +kernel
theorem part20 : go 25 501 353697154225934503078868096 526307 [] =
    some (526,354042561438017891580327040,579101,[false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,false]) := by decide +kernel
theorem part21 : go 25 526 354042561438017891580327040 579101 [] =
    some (551,353697163307166074741273728,634281,[true,false,false,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,true,true,false]) := by decide +kernel
theorem part22 : go 25 551 353697163307166074741273728 634281 [] =
    some (576,353702477266495995774841984,692061,[true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true]) := by decide +kernel
theorem part23 : go 25 576 353702477266495995774841984 692061 [] =
    some (601,353697753765106020032263296,752333,[false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,false,false,true,false,true,false,true,false]) := by decide +kernel
theorem part24 : go 25 601 353697753765106020032263296 752333 [] =
    some (626,353697828705003819477316736,815211,[true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true]) := by decide +kernel
theorem part25 : go 25 626 353697828705003819477316736 815211 [] =
    some (651,353697164478383452834313344,880415,[true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false]) := by decide +kernel
theorem part26 : go 25 651 353697164478383452834313344 880415 [] =
    some (676,353697154246239673935279232,948095,[false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,true,false,false,true,false]) := by decide +kernel
theorem part27 : go 25 676 353697154246239673935279232 948095 [] =
    some (701,353697154081537231214687360,1017937,[false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,true,true,false,false,true,false]) := by decide +kernel
theorem part28 : go 25 701 353697154081537231214687360 1017937 [] =
    some (726,353697154081858906936390784,1090181,[true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,true,false,false,true,true,false,false,true]) := by decide +kernel
theorem part29 : go 25 726 353697154081858906936390784 1090181 [] =
    some (751,353697154081537231214457984,1164813,[true,true,false,false,true,true,false,false,true,false,true,false,false,true,true,false,false,true,false,true,false,false,true,false,false]) := by decide +kernel
theorem part30 : go 25 751 353697154081537231214457984 1164813 [] =
    some (776,353697154081537221400045184,1241883,[true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false]) := by decide +kernel
theorem part31 : go 18 776 353697154081537221400045184 1241883 [] =
    some (794,353697154081537221399754432,1298879,[false,false,false,true,false,false,true,false,true,false,false,true,true,true,false,false,true,false]) := by decide +kernel
theorem turn : loc 83 3 (353697154081537221399754432/8) (353697154081537221399754432%8) 1 1298879 = (12,353697154081537221399749784,0,1298890) := by decide +kernel
theorem closing : loc 83 18 (353697154081537221399749784/8) (353697154081537221399749784%8) 1 (1298890+1) = (23,0,0,1298952) := by decide +kernel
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
theorem computed : first = some ((term program ++ [false]).reverse,1298952) := by
  have s : first = rounds 799 1 0 5 [true] := first_eq start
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
    tail_eq rfl turn closing,word]

open BBZ.DOne.T397 in
/-- After 1298952 steps from the blank tape the 84x4 machine stands in state 23 on the
    program and the empty environment. All other cells contain zero. -/
theorem boot : iter 1298952 blank = ⟨23,0,code (term program ++ [false])⟩ := by
  have h := first_run computed
  rwa [List.reverse_reverse] at h

end Writer

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
open Writer
open BBZ.DOne.T397 (program chain)
open BBZ.DOne.Rev (V)

def image (q : Nat) := (0x544241403f3e003d003c3b3a393837363534333231302f2e002d2c2b532a292826002524232221201f1e1d1c1b1a190018000017161514131211100f0e0d0c0b0a09000852070006040003504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020151 >>> (8*q)) % 256

theorem bounded : Multi.Bounded 84 4 act := by
  have h : (List.range 84).all (fun q => (List.range 4).all fun b =>
      decide (act q b % 8 < 4 ∧ act q b / 16 ≤ 84)) = true := by decide +kernel
  intro q b
  rw [List.all_eq_true] at h
  have g := h q.val (List.mem_range.mpr q.isLt)
  rw [List.all_eq_true] at g
  exact of_decide_eq_true (g b.val (List.mem_range.mpr b.isLt))

theorem matches_table : Link.Fits act 84 image :=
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

theorem startup : Multi.iter act 84 1298952 ⟨0,0,0⟩ =
    ⟨image 104, 0, Link.pack (BitTape.start program)⟩ := by
  have h := congrArg castPack boot
  rw [cast_iter] at h
  rw [show BitTape.start program = term program ++ [false] by decide +kernel,← code_ok]
  exact h

def machine : TM.Physical 84 4 := Multi.table 84 4 act bounded

theorem result : ∃ t, machine.Halts t ∧ (∀ s, machine.Halts s → s = t) ∧
    Loader.number + 1298955 ≤ t ∧ t ≤ LaverStacks.BB 84 4 := by
  obtain ⟨s,hs,endrun⟩ := Link.transfer matches_table
  have go : machine.Halts (1298952+s) :=
    Multi.startup bounded (by decide) (by decide) startup (by decide) endrun
  have h := BBZ.DOne.T397.exceeds
  have margin (x y z : Nat) (i : x < y) (j : y+2 ≤ z) : x+1298955 ≤ 1298952+z := by omega
  exact ⟨_,go,fun _ r => r.unique go, margin _ _ _ h hs, (LaverStacks.bb_spec 84 4).2 _ _ go⟩

theorem bound : Loader.number + 1298955 ≤ LaverStacks.BB 84 4 := by
  obtain ⟨_,_,_,h,g⟩ := result
  exact Nat.le_trans h g

#guard String.ofList (Multi.compact 84 4 machine) == transitions

end BB84x4

#print axioms BB84x4.result
#print axioms BB84x4.bound
