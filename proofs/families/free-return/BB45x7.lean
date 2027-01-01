-- maxilism | CC BY 4.0 for original contributions
-- Free Return by hzyhhzy.
import Letters
import Contest
import Finish384

set_option autoImplicit false

namespace BB45x7

def transitions : String :=
  "4Rf2Rd3Rd4RA5Rd6Rd4RA_0LY1RB2RB1RO5Rd6Rd4Rf_1LC1LC2LC3LY4LR5La0LX_2LD1LD2LD3La5Rd6Re4RA_0RF1RE2RE3RB4LD4RA0RA_4Re0LC0LD3LC5Re6LB6LB_0RG0RH0RI0RA5Re6LF6LF_0RZ0RH0RG0RA4LB5LD4Rf_0RA0RJ0RL0RA4LD6LE6LE_0RA3RM2RK0RA4LD6Re6LD_0RA1RN0RA0RA4LF6LG6LG_2RM1RM3RL0RA4LJ6LF6LF_0RO0RO0RO3RM4LG5LB6LF_0RA0RM2RK0RA5Rd5LI6LG_0LL3LQ3RO0RA4LE5LG6LF_3RP1RP2RP2LY5Re5LG6LI_0LR1LQ2LQ2RB4LK6LG6LG_3RT1LS2RT1RW4LG5LK4Rf_0RV1LC0RA0RT4LK5LD6LF_0RT1RT2RT0LU4LH6LL6LL_3LV3LY0RA0RA4LF5LK6LJ_0RO0RP2RE1RM5Rd5LU4RA_3RW3RW3RW3RB4LQ6LO6LO_0RG1LX2LX3RB0LX0RA0RA_0RA1LY1La1LX4LQ5LM6LF_2Lb2LY2La2LX4Lh6Lb6Lb_0Rc0RT2RB1Rc4LM5LQ6Lc_0RA1Rc2Rc3RV4LM5LH6Li_1LC1Rd2Rd3Rd4Rd5Rd6Rd_2LC1Re2Re3Re4Re5Re6Re_4Rg2Re3Re4Rf5Re6Re4Rf_4Rp1LQ2LJ4Rf4LB6Re1LQ_4Ri1LY2LQ3LF4LQ5LN1Re_4Rj1LT2LF3Lj4Lg5LO1LT_4Rk1LV2LR3Lk4LK5LB1LV_4Rl1LQ2LB3Lm4Ll5LW1LQ_4Rm1LQ2LL3LE4LS5LL1Rd_4Rn1Lg2LJ3Lq4Ln5Lo1Lg_4Ro1LS2LB3LS4LM5LL1Re_4RF1LL2LK3Lp4LK5LU1Re_4Rq1LW2LY3LF4LV5LP1Re_4Rr1LG2LJ3Lr4LS5LT1LG_4Rs1LL2LD3Ls4LO5LG1LL_4Rt1LN2LO3Lt4LY5LH1LN_4Rh1LE2LP4RA4LN5LK1LE"

/- Startup of a 45-state table from the blank tape to the entry.
   Each round computes in the stack left of the cut and shuttles over the output right of it.
   The shuttle lemmas hold for every output length. -/
namespace Writer
open Multi (Pack)

def stop : Nat := 45
/-- Twelve bits per action, eight slots per state. Value write + 8*(1 = right) + 16*target. -/
def codeM : Nat := 0x410a50d400c0f204120c0000d10751842c30e20d12cc0000b10650e42b30320b12bc0000611351242a30920612ac0001d90f515405318216129c0001d91450a42830a20b105c0001d90b50c412301212127c0001f12752642930921f126c0001c90b51240430b210125c00010116524425301210124c0001510150a423311215123c0001310e51f422305213122c0001d90d510405310218121c0001011de0141ec09210128c0001ec1de1dd1ec1db1da1fc0001de1dd1dc1db1da1d90220001ce1cd1cc1cb1ca1c90210002160750c415b1ba1b90080001b61050c41b901a1381b80001a61a62041721921821a20000560c510417119118100800000800817001b1721710680000e60e610401b16b16b16b00000c1451cd0c904a0f80e80000960a50540080081831530000b60b607414013a1391380000560350a41380080211580001ec0a506416913a12113b0000660660a401a1021011100000860651dd1820fa0f90fb0000560650440080eb1030b00000660851cd0080aa0c80080000560150640cb0e80e80e80000560560940080bb0c90ca0000660660540080080d90080000361de0340080aa0cb0080000460460340080b80980080001ec0350140080680782d80000560561dd0080880780680000160161dd0230300201dc00000800c03401b04a04905800000c1de1cd1930320310320001701951141830220210210001ec1ce1cd0e901a01918000000c1ce1cd00c1cb1ca1ec
def act (q b : Nat) : Nat := (codeM >>> (12*(8*q+b))) % 4096
/-- The output, radix 8, nearest cell in the units. Letter 2 is true, letter 1 is false. -/
def word : Nat := 0x24a25144a48945129225225225128944a44a44a28948944a25145128948948944a48949129225145128a28a28949129129128945145129225145145145128945144a48945145145145144a48949129225129129129128949129225244a44a44a44a28949129225225128a25244a28a28949129128a25244a44a28a28a28a28a25244a44a44a48948945144a48948944a28a25244a48945145144a44a25244a25244a48948948948945129225244a25144a28a28a25244a48945128a28a28945144a48949129225225225145144a48948945128949129129128a28a28a28944a44a44a28a28a28949129225244a28a25129128949129225244a44a44a25244a44a48949129129129128949129225244a48948944a25129225244a489491291292

abbrev W := List Bool
def code : W → Nat
  | [] => 0
  | true::w => 2 + 8*code w
  | false::w => 1 + 8*code w
/-- The cells of w pushed on the left half. -/
def push : W → Nat → Nat
  | [],l => l
  | true::w,l => push w (8*l+2)
  | false::w,l => push w (8*l+1)
/-- The head enters the left half from the right, r is what it leaves behind. -/
def lft (q l r : Nat) : Pack := ⟨q, l/8, 8*r + l%8⟩

theorem pack {q l r q' l' r' : Nat} (a : q = q') (b : l = l') (c : r = r') :
    Pack.mk q l r = ⟨q',l',r'⟩ := by
  subst a b c; rfl

theorem goR {l r : Nat} (q b w p : Nat) (hq : q ≠ stop) (hb : r % 8 = b)
    (h : act q b = w + 8 + 16*p) (hw : w < 8) :
    Multi.next act stop ⟨q,l,r⟩ = ⟨p,8*l+w,r/8⟩ := by
  simp only [Multi.next,hq,hb,h,ite_false]
  rw [ite_eq_left (by omega)]
  exact pack (by omega) (by omega) rfl
theorem goL {l r : Nat} (q b w p : Nat) (hq : q ≠ stop) (hb : r % 8 = b)
    (h : act q b = w + 16*p) (hw : w < 8) :
    Multi.next act stop ⟨q,l,r⟩ = ⟨p,l/8,8*(8*(r/8)+w)+l%8⟩ := by
  simp only [Multi.next,hq,hb,h,ite_false]
  rw [ite_eq_right (by omega)]
  exact pack (by omega) rfl (by omega)
theorem toR {l r l' r' : Nat} (q b w p : Nat) (hq : q ≠ stop) (hb : r % 8 = b)
    (h : act q b = w + 8 + 16*p) (hw : w < 8) (hl : 8*l+w = l') (hr : r/8 = r') :
    Multi.next act stop ⟨q,l,r⟩ = ⟨p,l',r'⟩ := by
  rw [goR q b w p hq hb h hw,hl,hr]
theorem toL {l r l' r' : Nat} (q b w p : Nat) (hq : q ≠ stop) (hb : r % 8 = b)
    (h : act q b = w + 16*p) (hw : w < 8) (hl : l/8 = l') (hr : 8*(8*(r/8)+w)+l%8 = r') :
    Multi.next act stop ⟨q,l,r⟩ = ⟨p,l',r'⟩ := by
  rw [goL q b w p hq hb h hw,hl,hr]
theorem nb {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

/-! ### The shuttle -/
theorem pow8 (n z : Nat) : 8^(n+1)*z = 8*(8^n*z) := by
  rw [Nat.pow_succ,Nat.mul_comm _ 8,Nat.mul_assoc]

theorem right (q : Nat) (hq : q ≠ stop) (h1 : act q 1 = 1+8+16*q) (h2 : act q 2 = 2+8+16*q)
    (w : W) : ∀ l z, Multi.iter act stop w.length ⟨q,l,code w + 8^w.length*z⟩ = ⟨q,push w l,z⟩ := by
  induction w with
  | nil => intro l z; simp [Multi.iter,code,push]
  | cons b w ih =>
    intro l z
    have e := pow8 w.length z
    cases b with
    | true =>
      rw [List.length_cons,Multi.iter,code,e,goR q 2 2 q hq (by omega) h2 (by decide)]
      refine Eq.trans ?_ (ih (8*l+2) z)
      exact congrArg _ (pack rfl rfl (by omega))
    | false =>
      rw [List.length_cons,Multi.iter,code,e,goR q 1 1 q hq (by omega) h1 (by decide)]
      refine Eq.trans ?_ (ih (8*l+1) z)
      exact congrArg _ (pack rfl rfl (by omega))

theorem left (q : Nat) (hq : q ≠ stop) (h1 : act q 1 = 1+16*q) (h2 : act q 2 = 2+16*q) (w : W) :
    ∀ l r, Multi.iter act stop w.length (lft q (push w l) r) = lft q l (code w + 8^w.length*r) := by
  induction w with
  | nil => intro l r; simp [Multi.iter,code,push]
  | cons b w ih =>
    intro l r
    have e := pow8 w.length r
    rw [List.length_cons,Multi.iter_add]
    cases b with
    | true =>
      rw [push,ih,code,e]
      simp only [lft,Multi.iter]
      rw [goL q 2 2 q hq (by omega) h2 (by decide)]
      exact pack rfl (by omega) (by omega)
    | false =>
      rw [push,ih,code,e]
      simp only [lft,Multi.iter]
      rw [goL q 1 1 q hq (by omega) h1 (by decide)]
      exact pack rfl (by omega) (by omega)

theorem code_snoc (w : W) (b : Bool) : code (w ++ [b]) = code w + 8^w.length*code [b] := by
  induction w with
  | nil => simp [code]
  | cons a w ih =>
    cases a <;> simp only [List.cons_append,code,ih,List.length_cons,pow8] <;> omega

/-! ### One letter appended, the head comes back to the cut -/
theorem tail1 (p : Nat) : Multi.iter act stop 1 ⟨29,p,0⟩ = lft 2 p 2 := by
  have h0 : Multi.next act stop ⟨29,p,0⟩ = ⟨2,p/8,8*2+p%8⟩ :=
    toL 29 0 2 2 (by decide) (by decide) (by decide +kernel) (by decide) (by omega) (by omega)
  rw [Multi.iter,h0]; rfl
theorem tail0 (p : Nat) : Multi.iter act stop 1 ⟨28,p,0⟩ = lft 2 p 1 := by
  have h0 : Multi.next act stop ⟨28,p,0⟩ = ⟨2,p/8,8*1+p%8⟩ :=
    toL 28 0 1 2 (by decide) (by decide) (by decide +kernel) (by decide) (by omega) (by omega)
  rw [Multi.iter,h0]; rfl
theorem emit1 (w : W) (l : Nat) :
    Multi.iter act stop (2*w.length+1) ⟨29,l,code w⟩ = lft 2 l (code (w ++ [true])) := by
  have a := right 29 (by decide) (by decide +kernel) (by decide +kernel) w l 0
  rw [Nat.mul_zero,Nat.add_zero] at a
  rw [show 2*w.length+1 = w.length+(1+w.length) by omega,Multi.iter_add,a,Multi.iter_add,tail1,
    left 2 (by decide) (by decide +kernel) (by decide +kernel),code_snoc]
  rfl
theorem emit0 (w : W) (l : Nat) :
    Multi.iter act stop (2*w.length+1) ⟨28,l,code w⟩ = lft 2 l (code (w ++ [false])) := by
  have a := right 28 (by decide) (by decide +kernel) (by decide +kernel) w l 0
  rw [Nat.mul_zero,Nat.add_zero] at a
  rw [show 2*w.length+1 = w.length+(1+w.length) by omega,Multi.iter_add,a,Multi.iter_add,tail0,
    left 2 (by decide) (by decide +kernel) (by decide +kernel),code_snoc]
  rfl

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
theorem loc_run (f : Nat) : ∀ {q l r k n q' l' n' : Nat} (w : Nat),
    loc f q l r k n = (q',l',0,n') →
    ∃ j, n' = n+j ∧ Multi.iter act stop j ⟨q,l,r+8^k*w⟩ = ⟨q',l',w⟩ := by
  induction f with
  | zero => intro q l r k n q' l' n' w h; simp [loc] at h
  | succ f ih =>
    intro q l r k n q' l' n' w h
    rw [loc] at h
    by_cases hk : k = 0
    · subst hk
      simp only [Nat.beq_refl,Bool.cond_true,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact ⟨0,rfl,by simp [Multi.iter]⟩
    · have hk' : Nat.beq k 0 = false := nb hk
      rw [hk',Bool.cond_false] at h
      by_cases hq : q = stop
      · subst hq; simp at h
      · have hq' : Nat.beq q stop = false := nb hq
        rw [hq',Bool.cond_false] at h
        obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
        have p := pow8 k w
        have p' := pow8 (k+1) w
        have hr : (r+8^(k+1)*w)%8 = r%8 := by omega
        by_cases hd : act q (r%8)/8%2 = 1
        · have hd' : Nat.beq (act q (r%8)/8%2) 1 = true := by simpa using hd
          simp only [hd',Bool.cond_true,Nat.add_sub_cancel] at h
          obtain ⟨j,e,g⟩ := ih w h
          refine ⟨j+1,by omega,?_⟩
          rw [Multi.iter,← g]
          simp only [Multi.next,hq,hr,hd,ite_true,ite_false]
          exact congrArg _ (pack rfl rfl (by omega))
        · have hd' : Nat.beq (act q (r%8)/8%2) 1 = false := nb hd
          simp only [hd',Bool.cond_false] at h
          obtain ⟨j,e,g⟩ := ih w h
          refine ⟨j+1,by omega,?_⟩
          rw [Multi.iter,← g]
          simp only [Multi.next,hq,hr,hd,ite_false]
          exact congrArg _ (pack rfl rfl (by omega))

/-- The head stands on the first output cell in state q, m letters are written, l is the stack.
    Returns the output, last letter first, and the number of steps to the entry. -/
def rounds : Nat → Nat → Nat → Nat → Nat → W → Option (W × Nat)
  | 0,_,_,_,_,_ => none
  | f+1,m,q,l,n,acc =>
    bif Nat.beq q 6 then (bif Nat.beq l 0 then some (acc,n) else none) else
    bif Nat.beq q 29 then
      match loc 37 2 (l/8) (l%8) 1 0 with
      | (q',l',r,j) => bif Nat.beq r 0 then rounds f (m+1) q' l' (n+(2*m+1)+j) (true::acc) else none
    else bif Nat.beq q 28 then
      match loc 37 2 (l/8) (l%8) 1 0 with
      | (q',l',r,j) => bif Nat.beq r 0 then rounds f (m+1) q' l' (n+(2*m+1)+j) (false::acc) else none
    else none

theorem back {l q' l' j : Nat} (w : Nat) (hx : loc 37 2 (l/8) (l%8) 1 0 = (q',l',0,j)) :
    Multi.iter act stop j (lft 2 l w) = ⟨q',l',w⟩ := by
  obtain ⟨i,e,g⟩ := loc_run 37 w hx
  rw [Nat.zero_add] at e
  subst e
  rw [← g]
  exact congrArg _ (pack rfl rfl (by omega))

theorem rounds_run (f : Nat) : ∀ {q l n : Nat} {acc out : W} {N : Nat},
    rounds f acc.length q l n acc = some (out,N) →
    ∃ j, N = n+j ∧ Multi.iter act stop j ⟨q,l,code acc.reverse⟩ = ⟨6,0,code out.reverse⟩ := by
  induction f with
  | zero => intro q l n acc out N h; cases h
  | succ f ih =>
    intro q l n acc out N h
    rw [rounds] at h
    by_cases h0 : q = 6
    · subst h0
      simp only [Nat.beq_refl,Bool.cond_true] at h
      by_cases hl : l = 0
      · subst hl
        simp only [Nat.beq_refl,Bool.cond_true,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨0,rfl,rfl⟩
      · rw [nb hl] at h; cases h
    · rw [nb h0,Bool.cond_false] at h
      generalize hx : loc 37 2 (l/8) (l%8) 1 0 = x at h
      obtain ⟨q',l',r,j⟩ := x
      simp only at h
      by_cases hr : r = 0
      · subst hr
        simp only [Nat.beq_refl,Bool.cond_true] at h
        by_cases h1 : q = 29
        · subst h1
          simp only [Nat.beq_refl,Bool.cond_true] at h
          obtain ⟨i,e,g⟩ := ih (acc:=true::acc) h
          have em := emit1 acc.reverse l
          rw [List.length_reverse] at em
          refine ⟨(2*acc.length+1)+(j+i),by omega,?_⟩
          rw [Multi.iter_add,em,Multi.iter_add,back _ hx,← List.reverse_cons]; exact g
        · rw [nb h1,Bool.cond_false] at h
          by_cases h2 : q = 28
          · subst h2
            simp only [Nat.beq_refl,Bool.cond_true] at h
            obtain ⟨i,e,g⟩ := ih (acc:=false::acc) h
            have em := emit0 acc.reverse l
            rw [List.length_reverse] at em
            refine ⟨(2*acc.length+1)+(j+i),by omega,?_⟩
            rw [Multi.iter_add,em,Multi.iter_add,back _ hx,← List.reverse_cons]; exact g
          · rw [nb h2] at h; cases h
      · simp [nb hr] at h

/-- The first 17 cells become the stack, then the rounds run to the entry. -/
def first : Option (W × Nat) :=
  match loc 37 0 0 0 17 0 with
  | (q,l,r,n) => bif Nat.beq r 0 then rounds 769 0 q l n [] else none

theorem first_run {out : W} {N : Nat} (h : first = some (out,N)) :
    Multi.iter act stop N ⟨0,0,0⟩ = ⟨6,0,code out.reverse⟩ := by
  unfold first at h
  generalize hx : loc 37 0 0 0 17 0 = x at h
  obtain ⟨q,l,r,n⟩ := x
  simp only at h
  by_cases hr : r = 0
  · subst hr
    simp only [Nat.beq_refl,Bool.cond_true] at h
    obtain ⟨j,e,g⟩ := loc_run 37 0 hx
    obtain ⟨i,e',g'⟩ := rounds_run 769 (acc:=[]) h
    rw [Nat.mul_zero,Nat.add_zero] at g
    rw [show N = j+i by omega,Multi.iter_add,g]
    exact g'
  · rw [nb hr] at h; cases h

def check : Option (W × Nat) → Bool
  | some (o,m) => Nat.beq m 606061 && Nat.beq (code o.reverse) word
  | none => false
theorem computed : check first = true := by decide +kernel

/-- After 606061 steps from the blank tape the head stands in state 6 on the first letter of
    the output, 768 cells. All other cells contain zero. -/
theorem boot : Multi.iter act stop 606061 ⟨0,0,0⟩ = ⟨6,0,word⟩ := by
  have c := computed
  cases h : first with
  | none => rw [h] at c; cases c
  | some x =>
    obtain ⟨o,m⟩ := x
    rw [h] at c
    simp only [check,Bool.and_eq_true] at c
    have hm := Nat.eq_of_beq_eq_true c.1
    have hw := Nat.eq_of_beq_eq_true c.2
    have g := first_run h
    rw [hm,hw] at g
    exact g

end Writer

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
open Writer

local instance layout : Letter.Machine where
  stop := 45
  rule := Writer.act
  port
    | .B => 1
    | .C0 => 2
    | .C1 => 3
    | .CF => 4
    | .D0 => 6
    | .D1 => 7
    | .E => 14
    | .ES => 15
    | .F => 16
    | .KY => 19
    | .KZ => 22
    | .RW => 23
    | .S0 => 24
    | .S1 => 25
    | .SR => 27
    | .VR => 13
  symbol
    | .d => 0
    | .o => 2
    | .z => 1
    | .h => 3

local instance verified : Letter.Checked := by
  constructor <;> decide +kernel

theorem bounded : Multi.Bounded 45 7 act := by
  have h : (List.range 45).all (fun q => (List.range 7).all fun b =>
      decide (act q b % 8 < 7 ∧ act q b / 16 ≤ 45)) = true := by decide +kernel
  intro q b
  rw [List.all_eq_true] at h
  have g := h q.val (List.mem_range.mpr q.isLt)
  rw [List.all_eq_true] at g
  exact of_decide_eq_true (g b.val (List.mem_range.mpr b.isLt))

open BBZ.DOne.ColdReader (program)
open BBZ.DOne.ColdReader.Sparse (chain_num larger)
open BBZ.DOne.Port384.Auxiliary (needed)

theorem input : word = Letter.pack (Letter.start program) := by decide +kernel

def machine : TM.Physical 45 7 := Multi.table 45 7 act bounded

theorem result : ∃ t, machine.Halts t ∧ (∀ s, machine.Halts s → s = t) ∧
    Loader.number + 606064 ≤ t ∧ t ≤ LaverStacks.BB 45 7 := by
  obtain ⟨s,hs,endrun⟩ := Letter.from_num (by decide) (by intro b; cases b <;> decide) (chain_num needed)
  erw [← input] at endrun
  have go : machine.Halts (606061+s) :=
    Multi.startup bounded (by decide) (by decide) boot (by decide) endrun
  have h := larger needed
  have margin (x y z : Nat) (i : x < y) (j : y+2 ≤ z) : x+606064 ≤ 606061+z := by omega
  exact ⟨_,go,fun _ r => r.unique go, margin _ _ _ h hs, (LaverStacks.bb_spec 45 7).2 _ _ go⟩

theorem bound : Loader.number + 606064 ≤ LaverStacks.BB 45 7 := by
  obtain ⟨_,_,_,h,g⟩ := result
  exact Nat.le_trans h g

#guard String.ofList (Multi.compact 45 7 machine) == transitions

end BB45x7

#print axioms BB45x7.result
#print axioms BB45x7.bound
