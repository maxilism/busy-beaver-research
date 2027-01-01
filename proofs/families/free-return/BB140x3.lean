-- maxilism | CC BY 4.0 for original contributions
-- Free Return by hzyhhzy.
import Binary
import Contest

set_option autoImplicit false

namespace BB140x3

def transitions : String :=
  "2RB0RA0R[138]_0RC1RB2RB_0RD1RB2RB_0R[129]0RA2RB_0RF1RE2RE_0RG1RE2RE_0R[131]0RA2RE_1RB1LJ2L[73]_0Lj1L[64]2LH_0L[64]1L[74]2LM_0LW1L[69]2LI_0L[64]1L[64]2LK_1RB2RE2LA_0LW1L[69]2LL_0L[65]1L[74]2L[62]_0L[67]1LM2LN_0L[64]2RB2LP_1RB1Le2LQ_0LA2RE2LA_0L[51]2RE2LR_0Le1L[74]2LT_0L[65]1L[51]2LU_0LA1LM2LM_0L[64]1L[64]2LO_0L[69]2RE2LV_1RB2RB2L[64]_0LA1LJ2LY_0Lj1L[74]2Lb_0LJ1LW2Lc_0L[64]2RB2L[65]_0L[74]2RB2Ld_0LJ1L[64]2Lf_0L[51]1Lj2Lg_0LW2RE2Lh_1RB2RE2L[64]_0La1L[65]2Li_0L[67]1L[64]2Lk_0L[64]2RE0R[138]_0L[51]1Le2Ll_0Lj1L[64]2Ln_0LM1Lj2Lo_0Lj1L[51]2Lp_0LW2RE2Lq_0L[51]1Lj2Lr_0L[65]1L[74]2Ls_0LJ1LA2Lt_0LS1LW2Lu_0LA1Le2LX_0L[64]1LM2Lv_0La1L[65]2Lx_0L[65]1L[67]2Ly_1RB1L[74]2LA_0L[67]1L[74]2Lz_0LS1L[65]2L[52]_0L[69]1LA2L[53]_0L[67]1LA2L[54]_0La1Le2L[55]_1RB1L[67]2L[56]_0L[64]1L[67]2L[57]_1RE1L[64]2L[58]_0L[67]1L[51]2L[59]_1RB1L[64]2L[60]_0L[69]2RE2Lm_0LS1L[65]2Lw_1RB2RE0R[138]_0L[64]2RB2L[64]_0L[65]1L[74]2L[63]_0L[74]2La2La_0L[64]1Le2L[66]_0Lj1La2LM_0LS1Lj2L[68]_0L[67]1Le2L[70]_0Lj2RB2L[71]_0LM1LS2L[72]_1RB1L[64]2La_0L[125]1L[125]0RA_0R[77]1R[121]0RA_0R[106]1R[136]0RA_1L[137]1L[92]0RA_1RZ0R[82]0RA_0L[127]0L[78]0RA_1L[101]1L[83]0RA_0R[128]0R[87]0RA_1R[104]1L[99]0RA_1L[97]0R[111]0RA_0L[135]1R[133]0RA_0L[112]0L[118]0RA_0R[79]0R[87]0RA_1R[122]1R[100]0RA_0L[92]1L[123]0RA_0L[110]1R[108]0RA_0R[136]1R[136]0RA_1L[127]1L[78]0RA_0R[126]1R[126]0RA_0L[105]0L[95]0RA_1R[110]0R[100]0RA_1L[112]0L[85]0RA_1L[118]1R[108]0RA_0R[87]1L[137]0RA_0R[133]0L[101]0RA_0R[88]1R[88]0RA_0R[100]1R[134]0RA_0R[91]1L[137]0RA_1R[132]0R[116]0RA_0R[84]0R[90]0RA_0R[93]1R[91]0RA_0L[136]0R[96]0RA_0R[136]0L[109]0RA_0R[103]0R[104]0RA_1R[134]1L[78]0RA_1R[126]1R[106]0RA_1R[84]1L[117]0RA_0L[81]1L[86]0RA_1R[124]1R[124]0RA_1L[75]0R[134]0RA_0L[89]0L[78]0RA_1R[103]1L[95]0RA_0L[86]0L[130]0RA_1R[128]1R[130]0RA_1R[124]1R[85]0RA_0L[120]1L[123]2L[61]_0R[76]1R[76]0RA_0L[95]0L[117]0RA_0L[120]1L[89]0RA_0R[77]0R[113]0RA_0L[80]1L[75]0RA_0R[119]1R[93]0RA_1L[94]1L[80]0RA_0L[110]0R[108]0RA_0R[132]1R[132]0RA_1L[112]0L[114]0RA_0R[76]1L[139]0RA_1R[115]1R[129]0RA_0L[76]0R[128]0RA_1L[89]0R[101]0RA_0L[107]1R[84]0RA_1R[135]1R[91]0RA_0L[98]1L[102]0RA_1RE2RE0R[138]_0L[139]0L[90]0RA"

/- Each round computes to the left of the output and shuttles over the output.
   The shuttle lemmas hold for every output length. Cells are digits in base 8. -/
namespace Writer

/-- Number of rows, used as the halting state. -/
def stop : Nat := 140

/-- Action of state q on symbol b, twelve bits: write + 8*(1 = right) + 16*target. Target stop is halt.
    Symbols the machine does not have carry the padding action 0,R,stop. -/
def codeM : Nat := 0x8c88c88c88c88c80085a08b08c88c88c88c88c88a804a0498c88c88c88c88c80086616208c88c88c88c88c80085b98798c88c88c88c88c80085496b08c88c88c88c88c80086585918c88c88c88c88c80088084c08c88c88c88c88c80088197398c88c88c88c88c80088b14c88c88c88c88c88c80087207018c88c88c88c88c80088498488c88c88c88c88c80086c86e08c88c88c88c88c80085015e18c88c88c88c88c80085d97788c88c88c88c88c80084b15008c88c88c88c88c80087184d88c88c88c88c88c80085917808c88c88c88c88c80087505f08c88c88c88c88c80084c94c88c88c88c88c88c83d27b17808c88c88c88c88c80085597c98c88c88c88c88c80088298098c88c88c88c88c80088205608c88c88c88c88c80085f16798c88c88c88c88c80084e05908c88c88c88c88c80088684b18c88c88c88c88c80087c97c98c88c88c88c88c80085615108c88c88c88c88c80087515498c88c88c88c88c80086a97e98c88c88c88c88c80084e18698c88c88c88c88c80086886788c88c88c88c88c80086d08888c88c88c88c88c80086088808c88c88c88c88c80085b95d88c88c88c88c88c80085a85488c88c88c88c88c80087488498c88c88c88c88c80088915b88c88c88c88c88c80088696488c88c88c88c88c80085895888c88c88c88c88c80086508588c88c88c88c88c80088915788c88c88c88c88c80086c97618c88c88c88c88c80085507018c88c88c88c88c80086486e98c88c88c88c88c80085f06908c88c88c88c88c80087e97e88c88c88c88c88c80084e17f18c88c88c88c88c80088898888c88c88c88c88c80086c96e08c88c88c88c88c80087b15c08c88c88c88c88c80086497a98c88c88c88c88c80085784f88c88c88c88c88c80087607008c88c88c88c88c80088598708c88c88c88c88c80086f86118c88c88c88c88c80086316898c88c88c88c88c80085788088c88c88c88c88c80085316518c88c88c88c88c80084e07f08c88c88c88c88c80085288c98c88c88c88c88c80085c18918c88c88c88c88c80088896a88c88c88c88c88c80087994d88c88c88c88c88c80087d17d08c88c88c88c88c81924010198c88c88c88c88c84821210c08c88c88c88c88c847201a2208c88c88c88c88c84621d14308c88c88c88c88c84422211208c88c88c88c88c80c21912208c88c88c88c88c84221d14008c88c88c88c88c81921924a08c88c88c88c88c83f24a14108c88c88c88c88c840201a4008c88c88c88c88c88a804a0198c88c88c88c88c82f24111208c88c88c88c88c825204a4508c88c88c88c88c83c24010198c88c88c88c88c83b23314308c88c88c88c88c83a24010498c88c88c88c88c83924314008c88c88c88c88c83824310198c88c88c88c88c83721d11908c88c88c88c88c83620014308c88c88c88c88c83520014508c88c88c88c88c83424111208c88c88c88c88c83224a14308c88c88c88c88c80024a10198c88c88c88c88c83124314108c88c88c88c88c83024111908c88c88c88c88c82e20c14008c88c88c88c88c81721d10008c88c88c88c88c82d21611208c88c88c88c88c82c20010908c88c88c88c88c82b24a14108c88c88c88c88c82a22213308c88c88c88c88c829204a1608c88c88c88c88c82823312208c88c88c88c88c82722210c08c88c88c88c88c82624012208c88c88c88c88c82421d13308c88c88c88c88c88a804a4008c88c88c88c88c82324014308c88c88c88c88c82124111908c88c88c88c88c840204a0198c88c88c88c88c820204a1608c88c88c88c88c81f22213308c88c88c88c88c81e24010908c88c88c88c88c81c201a4a08c88c88c88c88c841201a4008c88c88c88c88c81b21610908c88c88c88c88c81a24a12208c88c88c88c88c81820910008c88c88c88c88c840201a0198c88c88c88c88c815204a4508c88c88c88c88c80e24014008c88c88c88c88c80c20c10008c88c88c88c88c81423314108c88c88c88c88c81324a11d08c88c88c88c88c811204a3308c88c88c88c88c800204a0008c88c88c88c88c81021d10198c88c88c88c88c80f201a4008c88c88c88c88c80d20c14308c88c88c88c88c83e24a14108c88c88c88c88c80b24511608c88c88c88c88c800204a0198c88c88c88c88c80a24014008c88c88c88c88c80824511608c88c88c88c88c80c24a14008c88c88c88c88c80724012208c88c88c88c88c84920910198c88c88c88c88c804a0088388c88c88c88c88c804a0490688c88c88c88c88c804a0490588c88c88c88c88c801a0088188c88c88c88c88c801a0190388c88c88c88c88c801a0190288c88c88c88c88c88a800801a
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
theorem right132 (w : W) : ∀ l z, iter (2*w.length) ⟨132,l,code w + 64^w.length*z⟩ = ⟨132,push w l,z⟩ := by
  induction w with
  | nil => intro l z; simp [iter,code,push]
  | cons b w ih =>
    intro l z
    have e : 64^(w.length+1)*z = 64*(64^w.length*z) := by rw [Nat.pow_succ,Nat.mul_comm _ 64,Nat.mul_assoc]
    cases b with
    | true =>
      rw [List.length_cons,show 2*(w.length+1) = 2*w.length+1+1 by omega,iter,iter,code,e,
        goR 132 1 1 129 (by decide) (by omega) (by decide +kernel) (by decide),
        goR 129 0 0 132 (by decide) (by omega) (by decide +kernel) (by decide)]
      refine Eq.trans ?_ (ih (64*l+8) z)
      exact congrArg _ (cfg rfl (by omega) (by omega))
    | false =>
      rw [List.length_cons,show 2*(w.length+1) = 2*w.length+1+1 by omega,iter,iter,code,e,
        goR 132 1 1 129 (by decide) (by omega) (by decide +kernel) (by decide),
        goR 129 1 1 132 (by decide) (by omega) (by decide +kernel) (by decide)]
      refine Eq.trans ?_ (ih (64*l+9) z)
      exact congrArg _ (cfg rfl (by omega) (by omega))
theorem right76 (w : W) : ∀ l z, iter (2*w.length) ⟨76,l,code w + 64^w.length*z⟩ = ⟨76,push w l,z⟩ := by
  induction w with
  | nil => intro l z; simp [iter,code,push]
  | cons b w ih =>
    intro l z
    have e : 64^(w.length+1)*z = 64*(64^w.length*z) := by rw [Nat.pow_succ,Nat.mul_comm _ 64,Nat.mul_assoc]
    cases b with
    | true =>
      rw [List.length_cons,show 2*(w.length+1) = 2*w.length+1+1 by omega,iter,iter,code,e,
        goR 76 1 1 121 (by decide) (by omega) (by decide +kernel) (by decide),
        goR 121 0 0 76 (by decide) (by omega) (by decide +kernel) (by decide)]
      refine Eq.trans ?_ (ih (64*l+8) z)
      exact congrArg _ (cfg rfl (by omega) (by omega))
    | false =>
      rw [List.length_cons,show 2*(w.length+1) = 2*w.length+1+1 by omega,iter,iter,code,e,
        goR 76 1 1 121 (by decide) (by omega) (by decide +kernel) (by decide),
        goR 121 1 1 76 (by decide) (by omega) (by decide +kernel) (by decide)]
      refine Eq.trans ?_ (ih (64*l+9) z)
      exact congrArg _ (cfg rfl (by omega) (by omega))
theorem left123 (w : W) : ∀ l r, iter (2*w.length) (lft 123 (push w l) r) = lft 123 l (code w + 64^w.length*r) := by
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
      rw [goL 123 0 0 120 (by decide) (by omega) (by decide +kernel) (by decide),
        goL 120 1 1 123 (by decide) (by omega) (by decide +kernel) (by decide)]
      exact cfg rfl (by omega) (by omega)
    | false =>
      rw [push,ih,code,e]
      simp only [lft,iter]
      rw [goL 123 1 1 89 (by decide) (by omega) (by decide +kernel) (by decide),
        goL 89 1 1 123 (by decide) (by omega) (by decide +kernel) (by decide)]
      exact cfg rfl (by omega) (by omega)

theorem code_snoc (w : W) (b : Bool) : code (w ++ [b]) = code w + 64^w.length*code [b] := by
  induction w with
  | nil => simp [code]
  | cons a w ih =>
    have e (z : Nat) : 64^(w.length+1)*z = 64*(64^w.length*z) := by rw [Nat.pow_succ,Nat.mul_comm _ 64,Nat.mul_assoc]
    cases a <;> simp only [List.cons_append,code,ih,List.length_cons,e] <;> omega

/-- Entering the output in state 132 appends the letter 1, in state 76 the letter 0. -/
theorem emit1 (w : W) (l : Nat) :
    iter (4*w.length+3) ⟨132,l,code w⟩ = lft 123 l (code (w ++ [true])) := by
  have a := right132 w l 0
  rw [Nat.mul_zero,Nat.add_zero] at a
  rw [show 4*w.length+3 = 2*w.length+(3+2*w.length) by omega,iter_add,a,iter_add]
  have b : ∀ p, iter 3 ⟨132,p,0⟩ = lft 123 p 1 := by
    intro p
    have h1 : step ⟨132,p,0⟩ = ⟨115,8*p+1,0⟩ :=
      toR 132 0 1 115 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h2 : step ⟨115,8*p+1,0⟩ = ⟨89,p,1⟩ :=
      toL 115 0 0 89 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h3 : step ⟨89,p,1⟩ = ⟨123,p/8,p%8+8*1⟩ :=
      toL 89 1 1 123 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    rw [iter,h1,iter,h2,iter,h3]; rfl
  rw [b,left123,code_snoc]; rfl
theorem emit0 (w : W) (l : Nat) :
    iter (4*w.length+9) ⟨76,l,code w⟩ = lft 123 l (code (w ++ [false])) := by
  have a := right76 w l 0
  rw [Nat.mul_zero,Nat.add_zero] at a
  rw [show 4*w.length+9 = 2*w.length+(9+2*w.length) by omega,iter_add,a,iter_add]
  have b : ∀ p, iter 9 ⟨76,p,0⟩ = lft 123 p 9 := by
    intro p
    have h1 : step ⟨76,p,0⟩ = ⟨77,8*p,0⟩ :=
      toR 76 0 0 77 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h2 : step ⟨77,8*p,0⟩ = ⟨106,64*p,0⟩ :=
      toR 77 0 0 106 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h3 : step ⟨106,64*p,0⟩ = ⟨136,8*p,0⟩ :=
      toL 106 0 0 136 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h4 : step ⟨136,8*p,0⟩ = ⟨135,64*p+1,0⟩ :=
      toR 136 0 1 135 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h5 : step ⟨135,64*p+1,0⟩ = ⟨107,8*p,1⟩ :=
      toL 135 0 0 107 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h6 : step ⟨107,8*p,1⟩ = ⟨109,p,0⟩ :=
      toL 107 1 0 109 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h7 : step ⟨109,p,0⟩ = ⟨134,8*p+1,0⟩ :=
      toR 109 0 1 134 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h8 : step ⟨134,8*p+1,0⟩ = ⟨89,p,9⟩ :=
      toL 134 0 1 89 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    have h9 : step ⟨89,p,9⟩ = ⟨123,p/8,p%8+8*9⟩ :=
      toL 89 1 1 123 (by decide) (by omega) (by decide +kernel) (by decide) (by omega) (by omega)
    rw [iter,h1,iter,h2,iter,h3,iter,h4,iter,h5,iter,h6,iter,h7,iter,h8,iter,h9]; rfl
  rw [b,left123,code_snoc]; rfl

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

/-- The closing round enters the output in state 131, turns at its first cell and ends in D0 = 79.
    Any cleanup of the left half is part of this local computation. -/
def last (l n : Nat) (acc : W) : Option (W × Nat) :=
  bif acc.isEmpty then none else
  match loc 133 139 (l/8) (l%8) 1 (n+1) with
  | (q,l',r,n') => bif Nat.beq r 0 && (Nat.beq q 79 && Nat.beq l' 0) then some (acc,n') else none

theorem last_run {l n : Nat} {acc out : W} {N : Nat} (h : last l n acc = some (out,N)) :
    ∃ j, N = n+j ∧ iter j ⟨131,l,code acc.reverse⟩ = ⟨79,0,code out.reverse⟩ := by
  unfold last at h
  cases acc with
  | nil => simp at h
  | cons b acc =>
    simp only [List.isEmpty_cons,Bool.cond_false] at h
    generalize hx : loc 133 139 (l/8) (l%8) 1 (n+1) = x at h
    obtain ⟨q,l',r,n'⟩ := x
    simp only at h
    cases hc : (Nat.beq r 0 && (Nat.beq q 79 && Nat.beq l' 0)) with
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
      obtain ⟨j,e,g⟩ := loc_run 133 (code (b::acc).reverse) hx
      have odd : code (b::acc).reverse % 8 = 1 := by
        cases hw : (b::acc).reverse with
        | nil => simp at hw
        | cons a w => cases a <;> simp only [code] <;> omega
      refine ⟨1+j,by omega,?_⟩
      rw [iter_add,iter,iter,toL 131 1 1 139 (by decide) odd (by decide +kernel) (by decide) rfl rfl,← g]
      exact congrArg _ (cfg rfl rfl (by omega))

/-- After m letters the head enters the cell before the output from the right in state 123.
    Returns the letters still to come and the number of steps to the entry D0 = 79. -/
def rounds : Nat → Nat → Nat → Nat → W → Option (W × Nat)
  | 0,_,_,_,_ => none
  | f+1,m,l,n,acc =>
    match loc 133 123 (l/8) (l%8) 1 n with
    | (q,l',r,n') =>
      bif Nat.beq r 0 then
        bif Nat.beq q 132 then rounds f (m+1) l' (n'+(4*m+3)) (true::acc) else
        bif Nat.beq q 76 then rounds f (m+1) l' (n'+(4*m+9)) (false::acc) else
        bif Nat.beq q 131 then last l' n' acc else none
      else none

theorem rounds_run (f : Nat) : ∀ {l n : Nat} {acc out : W} {N : Nat},
    rounds f acc.length l n acc = some (out,N) →
    ∃ j, N = n+j ∧ iter j (lft 123 l (code acc.reverse)) = ⟨79,0,code out.reverse⟩ := by
  induction f with
  | zero => intro l n acc out N h; cases h
  | succ f ih =>
    intro l n acc out N h
    rw [rounds] at h
    generalize hx : loc 133 123 (l/8) (l%8) 1 n = x at h
    obtain ⟨q,l',r,n'⟩ := x
    simp only at h
    by_cases hr : r = 0
    · subst hr
      simp only [Nat.beq_refl,Bool.cond_true] at h
      obtain ⟨j,e,g⟩ := loc_run 133 (code acc.reverse) hx
      rw [Nat.pow_one] at g
      by_cases h1 : q = 132
      · subst h1
        simp only [Nat.beq_refl,Bool.cond_true] at h
        obtain ⟨i,e',g'⟩ := ih (acc:=true::acc) h
        have em := emit1 acc.reverse l'
        rw [List.length_reverse] at em
        refine ⟨j+(4*acc.length+3)+i,by omega,?_⟩
        rw [iter_add,iter_add,lft,g,em,← List.reverse_cons]; exact g'
      · have h1' : Nat.beq q 132 = false := nb h1
        rw [h1',Bool.cond_false] at h
        by_cases h2 : q = 76
        · subst h2
          simp only [Nat.beq_refl,Bool.cond_true] at h
          obtain ⟨i,e',g'⟩ := ih (acc:=false::acc) h
          have em := emit0 acc.reverse l'
          rw [List.length_reverse] at em
          refine ⟨j+(4*acc.length+9)+i,by omega,?_⟩
          rw [iter_add,iter_add,lft,g,em,← List.reverse_cons]; exact g'
        · have h2' : Nat.beq q 76 = false := nb h2
          rw [h2',Bool.cond_false] at h
          by_cases h3 : q = 131
          · subst h3
            simp only [Nat.beq_refl,Bool.cond_true] at h
            obtain ⟨i,e',g'⟩ := last_run h
            exact ⟨j+i,by omega,by rw [iter_add,lft,g]; exact g'⟩
          · have h3' : Nat.beq q 131 = false := nb h3
            simp [h3'] at h
    · have hr' : Nat.beq r 0 = false := nb hr
      simp [hr'] at h

/-- The first round moves the head from cell 0 to cell 5. -/
def first : Option (W × Nat) :=
  match loc 133 0 0 0 5 0 with
  | (q,l,r,n) => bif Nat.beq r 0 && Nat.beq q 132 then rounds 799 1 l (n+3) [true] else none

theorem first_run {out : W} {N : Nat} (h : first = some (out,N)) :
    iter N blank = ⟨79,0,code out.reverse⟩ := by
  unfold first at h
  generalize hx : loc 133 0 0 0 5 0 = x at h
  obtain ⟨q,l,r,n⟩ := x
  simp only at h
  by_cases hr : r = 0
  · by_cases hq : q = 132
    · subst hr hq
      simp only [Nat.beq_refl,Bool.and_self,Bool.cond_true] at h
      obtain ⟨j,e,g⟩ := loc_run 133 0 hx
      obtain ⟨i,e',g'⟩ := rounds_run 799 (acc:=[true]) h
      have em := emit1 [] l
      simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add] at g em e
      rw [show N = j+(4*([]:W).length+3)+i by simp only [List.length_nil]; omega,iter_add,iter_add,blank,g]
      exact em ▸ g'
    · have : Nat.beq q 132 = false := nb hq
      simp [this] at h
  · have : Nat.beq r 0 = false := nb hr
    simp [this] at h

/-! ### The computation, cut into short kernel checks -/
/-- At most g rounds without the closing one. Letters are collected in p, newest first. -/
def go : Nat → Nat → Nat → Nat → W → Option (Nat × Nat × Nat × W)
  | 0,m,l,n,p => some (m,l,n,p)
  | g+1,m,l,n,p =>
    match loc 133 123 (l/8) (l%8) 1 n with
    | (q,l',r,n') =>
      bif Nat.beq r 0 then
        bif Nat.beq q 132 then go g (m+1) l' (n'+(4*m+3)) (true::p) else
        bif Nat.beq q 76 then go g (m+1) l' (n'+(4*m+9)) (false::p) else none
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
    generalize loc 133 123 (l/8) (l%8) 1 n = x at h ⊢
    obtain ⟨q,a,r,b⟩ := x
    simp only at h ⊢
    cases hr : Nat.beq r 0 with
    | false => simp [hr] at h
    | true =>
      simp only [hr,Bool.cond_true] at h ⊢
      cases h1 : Nat.beq q 132 with
      | true => simp only [h1,Bool.cond_true] at h ⊢; exact ih f acc h
      | false =>
        simp only [h1,Bool.cond_false] at h ⊢
        cases h2 : Nat.beq q 76 with
        | true => simp only [h2,Bool.cond_true] at h ⊢; exact ih f acc h
        | false => simp [h2] at h

theorem go_rounds {g m l n m' l' n' : Nat} {p : W} (F f : Nat) (acc : W) (e : F = g+f)
    (h : go g m l n [] = some (m',l',n',p)) : rounds F m l n acc = rounds f m' l' n' (p++acc) := by
  subst e; exact go_app g f acc h
theorem first_eq {l n : Nat} (h : loc 133 0 0 0 5 0 = (132,l,0,n)) :
    first = rounds 799 1 l (n+3) [true] := by
  unfold first
  rw [h]
  simp only [Nat.beq_refl,Bool.and_self,Bool.cond_true]
theorem tail_eq {f m l n l' n' N : Nat} {acc : W} (ha : acc.isEmpty = false)
    (h1 : loc 133 123 (l/8) (l%8) 1 n = (131,l',0,n'))
    (h2 : loc 133 139 (l'/8) (l'%8) 1 (n'+1) = (79,0,0,N)) : rounds (f+1) m l n acc = some (acc,N) := by
  have a : Nat.beq 131 132 = false := by decide
  have b : Nat.beq 131 76 = false := by decide
  rw [rounds,h1]
  simp only [a,b,Nat.beq_refl,Bool.cond_true,Bool.cond_false]
  unfold last
  rw [ha,h2]
  simp only [Nat.beq_refl,Bool.and_self,Bool.cond_true,Bool.cond_false]

theorem start : loc 133 0 0 0 5 0 = (132,8192,0,5) := by decide +kernel
theorem part0 : go 25 1 8192 8 [] =
    some (26,304422912,1886,[true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true]) := by decide +kernel
theorem part1 : go 25 26 304422912 1886 [] =
    some (51,19617357824,6358,[false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true]) := by decide +kernel
theorem part2 : go 25 51 19617357824 6358 [] =
    some (76,18560393216,13410,[true,false,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false]) := by decide +kernel
theorem part3 : go 25 76 18560393216 13410 [] =
    some (101,8815727157248,23058,[false,true,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true]) := by decide +kernel
theorem part4 : go 25 101 8815727157248 23058 [] =
    some (126,79871666102272,35266,[false,true,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true]) := by decide +kernel
theorem part5 : go 25 126 79871666102272 35266 [] =
    some (151,2261852491423744,50064,[true,false,false,true,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false]) := by decide +kernel
theorem part6 : go 25 151 2261852491423744 50064 [] =
    some (176,361896398626816,67418,[false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false]) := by decide +kernel
theorem part7 : go 25 176 361896398626816 67418 [] =
    some (201,311391745663901696,87350,[false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,true]) := by decide +kernel
theorem part8 : go 25 201 311391745663901696 87350 [] =
    some (226,9552778181028159488,109902,[false,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,false,true,false,true]) := by decide +kernel
theorem part9 : go 25 226 9552778181028159488 109902 [] =
    some (251,11858621190241853440,135014,[false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true]) := by decide +kernel
theorem part10 : go 25 251 11858621190241853440 135014 [] =
    some (276,647723159909316872970240,162698,[false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true]) := by decide +kernel
theorem part11 : go 25 276 647723159909316872970240 162698 [] =
    some (301,86351844258187798192128,192982,[false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,false]) := by decide +kernel
theorem part12 : go 25 301 86351844258187798192128 192982 [] =
    some (326,1393373358950118311647059968,225884,[true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true,true,true,false,false,true,true,true]) := by decide +kernel
theorem part13 : go 25 326 1393373358950118311647059968 225884 [] =
    some (351,1572294380253083429503574016,261340,[true,true,false,false,true,false,false,true,true,true,false,false,true,false,false,true,true,true,false,false,true,true,true,false,false]) := by decide +kernel
theorem part14 : go 25 351 1572294380253083429503574016 261340 [] =
    some (376,1591637193366917496298872832,299412,[false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,false]) := by decide +kernel
theorem part15 : go 25 376 1591637193366917496298872832 299412 [] =
    some (401,656461917975333082917935587328,340046,[true,false,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true]) := by decide +kernel
theorem part16 : go 25 401 656461917975333082917935587328 340046 [] =
    some (426,814918243003861758105023488000,383278,[false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,true]) := by decide +kernel
theorem part17 : go 25 426 814918243003861758105023488000 383278 [] =
    some (451,660627055661797265237139041886208,429038,[true,false,false,true,true,true,false,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true]) := by decide +kernel
theorem part18 : go 25 451 660627055661797265237139041886208 429038 [] =
    some (476,210380742357420069448851717339291648,477408,[true,true,true,false,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,false]) := by decide +kernel
theorem part19 : go 25 476 210380742357420069448851717339291648 477408 [] =
    some (501,377183278937851407015393911915487232,528344,[true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true,false,false]) := by decide +kernel
theorem part20 : go 25 501 377183278937851407015393911915487232 528344 [] =
    some (526,182151707850954364440425274653417218048,581838,[false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,false]) := by decide +kernel
theorem part21 : go 25 526 182151707850954364440425274653417218048 581838 [] =
    some (551,24305883351495604533098186245126299648,637916,[true,false,false,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,true,true,false]) := by decide +kernel
theorem part22 : go 25 551 24305883351495604533098186245126299648 637916 [] =
    some (576,54639625774162118990404722679043924238336,696624,[true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true]) := by decide +kernel
theorem part23 : go 25 576 54639625774162118990404722679043924238336 696624 [] =
    some (601,360893756003006736107441869367635314548736,757886,[false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,false,false,true,false,true,false,true,false]) := by decide +kernel
theorem part24 : go 25 601 360893756003006736107441869367635314548736 757886 [] =
    some (626,27975488396371004923087218011670489210626048,821734,[true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true]) := by decide +kernel
theorem part25 : go 25 626 27975488396371004923087218011670489210626048 821734 [] =
    some (651,3217678950073704196135867922196406445862887424,888170,[true,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false]) := by decide +kernel
theorem part26 : go 25 651 3217678950073704196135867922196406445862887424 888170 [] =
    some (676,1667433090135619986756380379736853032191157411840,957222,[false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,true,false,false,true,false]) := by decide +kernel
theorem part27 : go 25 676 1667433090135619986756380379736853032191157411840 957222 [] =
    some (701,117442095856947555927081816914701314079494578176,1028844,[false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,true,true,false,false,true,false]) := by decide +kernel
theorem part28 : go 25 701 117442095856947555927081816914701314079494578176 1028844 [] =
    some (726,480312073811391737618225279666258440959781830729728,1103052,[true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,true,false,false,true,true,false,false,true]) := by decide +kernel
theorem part29 : go 25 726 480312073811391737618225279666258440959781830729728 1103052 [] =
    some (751,30739972723929071207566417898640540221426037166776320,1179856,[true,true,false,false,true,true,false,false,true,false,true,false,false,true,true,false,false,true,false,true,false,false,true,false,false]) := by decide +kernel
theorem part30 : go 25 751 30739972723929071207566417898640540221426037166776320 1179856 [] =
    some (776,1539337038816183005047446790664373063902751350407634944,1259266,[true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false]) := by decide +kernel
theorem part31 : go 18 776 1539337038816183005047446790664373063902751350407634944 1259266 [] =
    some (794,437855868818825388102384864900088338176782606338170880,1318058,[false,false,false,true,false,false,true,false,true,false,false,true,true,true,false,false,true,false]) := by decide +kernel
theorem turn : loc 133 123 (437855868818825388102384864900088338176782606338170880/8) (437855868818825388102384864900088338176782606338170880%8) 1 1318058 = (131,512,0,1318177) := by decide +kernel
theorem closing : loc 133 139 (512/8) (512%8) 1 (1318177+1) = (79,0,0,1318209) := by decide +kernel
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
theorem computed : first = some ((term program ++ [false]).reverse,1318209) := by
  have s : first = rounds 799 1 8192 8 [true] := first_eq start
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
/-- After 1318209 steps from the blank tape the 140x3 machine stands in state 79 on the
    program and the empty environment. All other cells contain zero. -/
theorem boot : iter 1318209 blank = ⟨79,0,code (term program ++ [false])⟩ := by
  have h := first_run computed
  rwa [List.reverse_reverse] at h

end Writer

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
open Writer
open BBZ.DOne.T397 (program chain)
open BBZ.DOne.Rev (V)

def image (q : Nat) := (0x8c7a7978777600750074737271706f6e6d6c6b6a69686766006564636261605f5e005d5c5b5a595857565554535251005000004f4e4d4c4b89888786858483828180007f007e007d7c007b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (8*q)) % 256

theorem bounded : Multi.Bounded 140 3 act := by
  have h : (List.range 140).all (fun q => (List.range 3).all fun b =>
      decide (act q b % 8 < 3 ∧ act q b / 16 ≤ 140)) = true := by decide +kernel
  intro q b
  rw [List.all_eq_true] at h
  have g := h q.val (List.mem_range.mpr q.isLt)
  rw [List.all_eq_true] at g
  exact of_decide_eq_true (g b.val (List.mem_range.mpr b.isLt))

theorem matches_table : Link.Fits act 140 image :=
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

theorem startup : Multi.iter act 140 1318209 ⟨0,0,0⟩ =
    ⟨image 104, 0, Link.pack (BitTape.start program)⟩ := by
  have h := congrArg castPack boot
  rw [cast_iter] at h
  rw [show BitTape.start program = term program ++ [false] by decide +kernel,← code_ok]
  exact h

def machine : TM.Physical 140 3 := Multi.table 140 3 act bounded

theorem result : ∃ t, machine.Halts t ∧ (∀ s, machine.Halts s → s = t) ∧
    Loader.number + 1318212 ≤ t ∧ t ≤ LaverStacks.BB 140 3 := by
  obtain ⟨s,hs,endrun⟩ := Link.transfer matches_table
  have go : machine.Halts (1318209+s) :=
    Multi.startup bounded (by decide) (by decide) startup (by decide) endrun
  have h := BBZ.DOne.T397.exceeds
  have margin (x y z : Nat) (i : x < y) (j : y+2 ≤ z) : x+1318212 ≤ 1318209+z := by omega
  exact ⟨_,go,fun _ r => r.unique go, margin _ _ _ h hs, (LaverStacks.bb_spec 140 3).2 _ _ go⟩

theorem bound : Loader.number + 1318212 ≤ LaverStacks.BB 140 3 := by
  obtain ⟨_,_,_,h,g⟩ := result
  exact Nat.le_trans h g

#guard String.ofList (Multi.compact 140 3 machine) == transitions

end BB140x3

#print axioms BB140x3.result
#print axioms BB140x3.bound
