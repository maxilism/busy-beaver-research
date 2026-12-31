-- maxilism | CC BY 4.0 for original contributions
import Result397
/- Each round computes to the left of cell 7 and shuttles over the output.
   The shuttle lemmas hold for every output length. -/
set_option autoImplicit false
namespace Writer155

/-- Action of state q on symbol b, ten bits: write + 2*(1 = right) + 4*target. Target 155 is halt. -/
def code155 : Nat := 0x941f065d965165471d4f5cd6b506545c1c86960e7c617671d46099153d4f725b4945c388d5b6758386a168b18a7d98877de6769c29297b635de52d6e60e0674dd28217e635ce8ae597123981a337c21c6c5b256d5a6756162d8a8ae30515e081e6b739a2962385fd848d9f98061b7396a6f60957daa6716057d6652d566ea6f7858d62e2299d9a54550845fc77d8770e24829d55a9945be4764596902395ed7a8aa3057d766b5ed57dea79e5e52e4e645ac8f99a52da6756603f53c475384d49c0b5304552c4852849418234bc4651c22c6e474b0105103b50c42424275043e5000e4fc2fcd6344f42c4f008522394e80749c144e0154dc3640c224d4334d00946a324102b4c4304802e4bc024483c4b412418035262a41c2947c214a02649c26c14244940d46447430084081e4844acca0a44820ce212c740f4701b408184681944c344441741c47458344102c4500e4f6065263ac26004000c43c16c3820c201354b0540c1442810c2415c660540819cba1f4010254b30c92024660154b0195f0194b
def act (q b : Nat) : Nat := (code155 >>> (10*(2*q+b))) % 1024

/-- State, cells left of the head and cells from the head on, as binary numbers with the nearest cell
    in the units place. Finite numbers have zeros beyond, so this is exactly a two-way tape with
    finitely many ones, and the blank tape is ⟨q,0,0⟩. -/
structure Cfg where
  q : Nat
  l : Nat
  r : Nat
deriving DecidableEq

def step (c : Cfg) : Cfg :=
  if c.q = 155 then c else
  let a := act c.q (c.r % 2)
  if a/2%2 = 1 then ⟨a/4, 2*c.l + a%2, c.r/2⟩
  else ⟨a/4, c.l/2, 2*(2*(c.r/2) + a%2) + c.l%2⟩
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
  | true::w => 1 + 4*code w
  | false::w => 3 + 4*code w
/-- The cells of w pushed on the left half. -/
def push : W → Nat → Nat
  | [],l => l
  | true::w,l => push w (4*l+2)
  | false::w,l => push w (4*l+3)
/-- The head enters the left half from the right, r is what it leaves behind. -/
def lft (q l r : Nat) : Cfg := ⟨q, l/2, l%2 + 2*r⟩

theorem cfg {q l r q' l' r' : Nat} (a : q = q') (b : l = l') (c : r = r') : Cfg.mk q l r = ⟨q',l',r'⟩ := by
  subst a b c; rfl

/-- One step to the right or to the left, from the value of the action. -/
theorem goR {l r : Nat} (q b w p : Nat) (hq : q ≠ 155) (hb : r % 2 = b)
    (h : act q b = w + 2 + 4*p) (hw : w < 2) : step ⟨q,l,r⟩ = ⟨p,2*l+w,r/2⟩ := by
  simp only [step,hq,hb,h,ite_false]
  rw [ite_eq_left (by omega)]
  exact cfg (by omega) (by omega) rfl
theorem goL {l r : Nat} (q b w p : Nat) (hq : q ≠ 155) (hb : r % 2 = b)
    (h : act q b = w + 4*p) (hw : w < 2) : step ⟨q,l,r⟩ = ⟨p,l/2,2*(2*(r/2)+w)+l%2⟩ := by
  simp only [step,hq,hb,h,ite_false]
  rw [ite_eq_right (by omega)]
  exact cfg (by omega) rfl (by omega)

/-- Expand one transition with explicit write, direction and target. -/
theorem toR {l r l' r' : Nat} (q b w p : Nat) (hq : q ≠ 155) (hb : r % 2 = b) (h : act q b = w + 2 + 4*p)
    (hw : w < 2) (hl : 2*l+w = l') (hr : r/2 = r') : step ⟨q,l,r⟩ = ⟨p,l',r'⟩ := by
  rw [goR q b w p hq hb h hw,hl,hr]
theorem toL {l r l' r' : Nat} (q b w p : Nat) (hq : q ≠ 155) (hb : r % 2 = b) (h : act q b = w + 4*p)
    (hw : w < 2) (hl : l/2 = l') (hr : 2*(2*(r/2)+w)+l%2 = r') : step ⟨q,l,r⟩ = ⟨p,l',r'⟩ := by
  rw [goL q b w p hq hb h hw,hl,hr]
theorem nb {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

/-! ### The shuttle -/
theorem right94 (w : W) : ∀ l z, iter (2*w.length) ⟨94,l,code w + 4^w.length*z⟩ = ⟨94,push w l,z⟩ := by
  induction w with
  | nil => intro l z; simp [iter,code,push]
  | cons b w ih =>
    intro l z
    have e : 4^(w.length+1)*z = 4*(4^w.length*z) := by rw [Nat.pow_succ,Nat.mul_comm _ 4,Nat.mul_assoc]
    cases b with
    | true =>
      rw [List.length_cons,show 2*(w.length+1) = 2*w.length+1+1 by omega,iter,iter,code,e,
        goR 94 1 1 91 (by decide) (by omega) (by decide +kernel) (by decide),
        goR 91 0 0 94 (by decide) (by omega) (by decide +kernel) (by decide)]
      refine Eq.trans ?_ (ih (4*l+2) z)
      exact congrArg _ (cfg rfl (by omega) (by omega))
    | false =>
      rw [List.length_cons,show 2*(w.length+1) = 2*w.length+1+1 by omega,iter,iter,code,e,
        goR 94 1 1 91 (by decide) (by omega) (by decide +kernel) (by decide),
        goR 91 1 1 94 (by decide) (by omega) (by decide +kernel) (by decide)]
      refine Eq.trans ?_ (ih (4*l+3) z)
      exact congrArg _ (cfg rfl (by omega) (by omega))
theorem right101 (w : W) : ∀ l z, iter (2*w.length) ⟨101,l,code w + 4^w.length*z⟩ = ⟨101,push w l,z⟩ := by
  induction w with
  | nil => intro l z; simp [iter,code,push]
  | cons b w ih =>
    intro l z
    have e : 4^(w.length+1)*z = 4*(4^w.length*z) := by rw [Nat.pow_succ,Nat.mul_comm _ 4,Nat.mul_assoc]
    cases b with
    | true =>
      rw [List.length_cons,show 2*(w.length+1) = 2*w.length+1+1 by omega,iter,iter,code,e,
        goR 101 1 1 153 (by decide) (by omega) (by decide +kernel) (by decide),
        goR 153 0 0 101 (by decide) (by omega) (by decide +kernel) (by decide)]
      refine Eq.trans ?_ (ih (4*l+2) z)
      exact congrArg _ (cfg rfl (by omega) (by omega))
    | false =>
      rw [List.length_cons,show 2*(w.length+1) = 2*w.length+1+1 by omega,iter,iter,code,e,
        goR 101 1 1 153 (by decide) (by omega) (by decide +kernel) (by decide),
        goR 153 1 1 101 (by decide) (by omega) (by decide +kernel) (by decide)]
      refine Eq.trans ?_ (ih (4*l+3) z)
      exact congrArg _ (cfg rfl (by omega) (by omega))
theorem left81 (w : W) : ∀ l r, iter (2*w.length) (lft 81 (push w l) r) = lft 81 l (code w + 4^w.length*r) := by
  induction w with
  | nil => intro l r; simp [iter,code,push]
  | cons b w ih =>
    intro l r
    have e : 4^(w.length+1)*r = 4*(4^w.length*r) := by rw [Nat.pow_succ,Nat.mul_comm _ 4,Nat.mul_assoc]
    rw [List.length_cons,show 2*(w.length+1) = 2*w.length+2 by omega,iter_add]
    cases b with
    | true =>
      rw [push,ih,code,e]
      simp only [lft,iter]
      rw [goL 81 0 0 152 (by decide) (by omega) (by decide +kernel) (by decide),
        goL 152 1 1 81 (by decide) (by omega) (by decide +kernel) (by decide)]
      exact cfg rfl (by omega) (by omega)
    | false =>
      rw [push,ih,code,e]
      simp only [lft,iter]
      rw [goL 81 1 1 117 (by decide) (by omega) (by decide +kernel) (by decide),
        goL 117 1 1 81 (by decide) (by omega) (by decide +kernel) (by decide)]
      exact cfg rfl (by omega) (by omega)

theorem code_snoc (w : W) (b : Bool) : code (w ++ [b]) = code w + 4^w.length*code [b] := by
  induction w with
  | nil => simp [code]
  | cons a w ih =>
    have e (z : Nat) : 4^(w.length+1)*z = 4*(4^w.length*z) := by rw [Nat.pow_succ,Nat.mul_comm _ 4,Nat.mul_assoc]
    cases a <;> simp only [List.cons_append,code,ih,List.length_cons,e] <;> omega

/-- Entering the output in state 94 appends the letter 1, in state 101 the letter 0. -/
theorem emit1 (w : W) (l : Nat) :
    iter (4*w.length+3) ⟨94,l,code w⟩ = lft 81 l (code (w ++ [true])) := by
  have a := right94 w l 0
  rw [Nat.mul_zero,Nat.add_zero] at a
  rw [show 4*w.length+3 = 2*w.length+(3+2*w.length) by omega,iter_add,a,iter_add]
  have b : ∀ p, iter 3 ⟨94,p,0⟩ = lft 81 p 1 := by
    intro p
    have h1 : step ⟨94,p,0⟩ = ⟨145,2*p+1,0⟩ := toR 94 0 1 145 (by decide) rfl (by decide +kernel) (by decide) rfl rfl
    have h2 : step ⟨145,2*p+1,0⟩ = ⟨117,p,1⟩ :=
      toL 145 0 0 117 (by decide) rfl (by decide +kernel) (by decide) (by omega) (by omega)
    have h3 : step ⟨117,p,1⟩ = ⟨81,p/2,p%2+2*1⟩ :=
      toL 117 1 1 81 (by decide) rfl (by decide +kernel) (by decide) rfl (by omega)
    rw [iter,h1,iter,h2,iter,h3]; rfl
  rw [b,left81,code_snoc]; rfl
theorem emit0 (w : W) (l : Nat) :
    iter (4*w.length+9) ⟨101,l,code w⟩ = lft 81 l (code (w ++ [false])) := by
  have a := right101 w l 0
  rw [Nat.mul_zero,Nat.add_zero] at a
  rw [show 4*w.length+9 = 2*w.length+(9+2*w.length) by omega,iter_add,a,iter_add]
  have b : ∀ p, iter 9 ⟨101,p,0⟩ = lft 81 p 3 := by
    intro p
    have h1 : step ⟨101,p,0⟩ = ⟨102,2*p,0⟩ :=
      toR 101 0 0 102 (by decide) rfl (by decide +kernel) (by decide) (by omega) (by omega)
    have h2 : step ⟨102,2*p,0⟩ = ⟨136,2*(2*p),0⟩ :=
      toR 102 0 0 136 (by decide) rfl (by decide +kernel) (by decide) (by omega) (by omega)
    have h3 : step ⟨136,2*(2*p),0⟩ = ⟨98,2*p,0⟩ :=
      toL 136 0 0 98 (by decide) rfl (by decide +kernel) (by decide) (by omega) (by omega)
    have h4 : step ⟨98,2*p,0⟩ = ⟨97,2*(2*p)+1,0⟩ :=
      toR 98 0 1 97 (by decide) rfl (by decide +kernel) (by decide) (by omega) (by omega)
    have h5 : step ⟨97,2*(2*p)+1,0⟩ = ⟨137,2*p,1⟩ :=
      toL 97 0 0 137 (by decide) rfl (by decide +kernel) (by decide) (by omega) (by omega)
    have h6 : step ⟨137,2*p,1⟩ = ⟨139,p,0⟩ :=
      toL 137 1 0 139 (by decide) rfl (by decide +kernel) (by decide) (by omega) (by omega)
    have h7 : step ⟨139,p,0⟩ = ⟨96,2*p+1,0⟩ :=
      toR 139 0 1 96 (by decide) rfl (by decide +kernel) (by decide) (by omega) (by omega)
    have h8 : step ⟨96,2*p+1,0⟩ = ⟨117,p,3⟩ :=
      toL 96 0 1 117 (by decide) rfl (by decide +kernel) (by decide) (by omega) (by omega)
    have h9 : step ⟨117,p,3⟩ = ⟨81,p/2,p%2+2*3⟩ :=
      toL 117 1 1 81 (by decide) rfl (by decide +kernel) (by decide) (by omega) (by omega)
    rw [iter,h1,iter,h2,iter,h3,iter,h4,iter,h5,iter,h6,iter,h7,iter,h8,iter,h9]; rfl
  rw [b,left81,code_snoc]; rfl

/-! ### Local computation in a window of k cells to the right -/
/-- Run until the head leaves the window on the right. Returns state, left half, rest, steps. -/
def loc : Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | 0,q,l,r,_,n => (q,l,r+1,n)
  | f+1,q,l,r,k,n =>
    bif Nat.beq k 0 then (q,l,r,n) else
    bif Nat.beq q 155 then (q,l,r+1,n) else
    let a := act q (r%2)
    bif Nat.beq (a/2%2) 1 then loc f (a/4) (2*l+a%2) (r/2) (k-1) (n+1)
    else loc f (a/4) (l/2) (2*(2*(r/2)+a%2)+l%2) (k+1) (n+1)

/-- A window that ends with rest 0 is a real computation, whatever stands to its right. -/
theorem loc_run (f : Nat) : ∀ {q l r k n q' l' n' : Nat} (w : Nat), loc f q l r k n = (q',l',0,n') →
    ∃ j, n' = n+j ∧ iter j ⟨q,l,r+2^k*w⟩ = ⟨q',l',w⟩ := by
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
      by_cases hq : q = 155
      · subst hq; simp at h
      · have hq' : Nat.beq q 155 = false := nb hq
        rw [hq',Bool.cond_false] at h
        obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
        have p : 2^(k+1)*w = 2*(2^k*w) := by rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
        have p' : 2^(k+1+1)*w = 2*(2^(k+1)*w) := by rw [Nat.pow_succ _ (k+1),Nat.mul_comm _ 2,Nat.mul_assoc]
        have hr : (r+2^(k+1)*w)%2 = r%2 := by omega
        by_cases hd : act q (r%2)/2%2 = 1
        · have hd' : Nat.beq (act q (r%2)/2%2) 1 = true := by simpa using hd
          simp only [hd',Bool.cond_true,Nat.add_sub_cancel] at h
          obtain ⟨j,e,g⟩ := ih w h
          refine ⟨j+1,by omega,?_⟩
          rw [iter,← g]
          simp only [step,hq,hr,hd,ite_true,ite_false]
          exact congrArg _ (cfg rfl rfl (by omega))
        · have hd' : Nat.beq (act q (r%2)/2%2) 1 = false := nb hd
          simp only [hd',Bool.cond_false] at h
          obtain ⟨j,e,g⟩ := ih w h
          refine ⟨j+1,by omega,?_⟩
          rw [iter,← g]
          simp only [step,hq,hr,hd,ite_false]
          exact congrArg _ (cfg rfl rfl (by omega))

/-- The closing round enters the output in state 93, turns at its first cell and ends in D0 = 104. -/
def last (l n : Nat) (acc : W) : Option (W × Nat) :=
  bif acc.isEmpty then none else
  match loc 200 100 (l/2) (l%2) 1 (n+1) with
  | (q,l',r,n') => bif Nat.beq r 0 && (Nat.beq q 104 && Nat.beq l' 0) then some (acc,n') else none

theorem last_run {l n : Nat} {acc out : W} {N : Nat} (h : last l n acc = some (out,N)) :
    ∃ j, N = n+j ∧ iter j ⟨93,l,code acc.reverse⟩ = ⟨104,0,code out.reverse⟩ := by
  unfold last at h
  cases acc with
  | nil => simp at h
  | cons b acc =>
    simp only [List.isEmpty_cons,Bool.cond_false] at h
    generalize hx : loc 200 100 (l/2) (l%2) 1 (n+1) = x at h
    obtain ⟨q,l',r,n'⟩ := x
    simp only at h
    cases hc : (Nat.beq r 0 && (Nat.beq q 104 && Nat.beq l' 0)) with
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
      obtain ⟨j,e,g⟩ := loc_run 200 (code (b::acc).reverse) hx
      have odd : code (b::acc).reverse % 2 = 1 := by
        cases hw : (b::acc).reverse with
        | nil => simp at hw
        | cons a w => cases a <;> simp only [code] <;> omega
      refine ⟨1+j,by omega,?_⟩
      rw [iter_add,iter,iter,toL 93 1 1 100 (by decide) odd (by decide +kernel) (by decide) rfl rfl,← g]
      exact congrArg _ (cfg rfl rfl (by omega))

/-- After m letters the head enters cell 6 from the right in state 81.
    Returns the letters still to come and the number of steps to the entry D0 = 104 at cell 7. -/
def rounds : Nat → Nat → Nat → Nat → W → Option (W × Nat)
  | 0,_,_,_,_ => none
  | f+1,m,l,n,acc =>
    match loc 200 81 (l/2) (l%2) 1 n with
    | (q,l',r,n') =>
      bif Nat.beq r 0 then
        bif Nat.beq q 94 then rounds f (m+1) l' (n'+(4*m+3)) (true::acc) else
        bif Nat.beq q 101 then rounds f (m+1) l' (n'+(4*m+9)) (false::acc) else
        bif Nat.beq q 93 then last l' n' acc else none
      else none

theorem rounds_run (f : Nat) : ∀ {l n : Nat} {acc out : W} {N : Nat},
    rounds f acc.length l n acc = some (out,N) →
    ∃ j, N = n+j ∧ iter j (lft 81 l (code acc.reverse)) = ⟨104,0,code out.reverse⟩ := by
  induction f with
  | zero => intro l n acc out N h; cases h
  | succ f ih =>
    intro l n acc out N h
    rw [rounds] at h
    generalize hx : loc 200 81 (l/2) (l%2) 1 n = x at h
    obtain ⟨q,l',r,n'⟩ := x
    simp only at h
    by_cases hr : r = 0
    · subst hr
      simp only [Nat.beq_refl,Bool.cond_true] at h
      obtain ⟨j,e,g⟩ := loc_run 200 (code acc.reverse) hx
      rw [Nat.pow_one] at g
      by_cases h1 : q = 94
      · subst h1
        simp only [Nat.beq_refl,Bool.cond_true] at h
        obtain ⟨i,e',g'⟩ := ih (acc:=true::acc) h
        have em := emit1 acc.reverse l'
        rw [List.length_reverse] at em
        refine ⟨j+(4*acc.length+3)+i,by omega,?_⟩
        rw [iter_add,iter_add,lft,g,em,← List.reverse_cons]; exact g'
      · have h1' : Nat.beq q 94 = false := nb h1
        rw [h1',Bool.cond_false] at h
        by_cases h2 : q = 101
        · subst h2
          simp only [Nat.beq_refl,Bool.cond_true] at h
          obtain ⟨i,e',g'⟩ := ih (acc:=false::acc) h
          have em := emit0 acc.reverse l'
          rw [List.length_reverse] at em
          refine ⟨j+(4*acc.length+9)+i,by omega,?_⟩
          rw [iter_add,iter_add,lft,g,em,← List.reverse_cons]; exact g'
        · have h2' : Nat.beq q 101 = false := nb h2
          rw [h2',Bool.cond_false] at h
          by_cases h3 : q = 93
          · subst h3
            simp only [Nat.beq_refl,Bool.cond_true] at h
            obtain ⟨i,e',g'⟩ := last_run h
            exact ⟨j+i,by omega,by rw [iter_add,lft,g]; exact g'⟩
          · have h3' : Nat.beq q 93 = false := nb h3
            simp [h3'] at h
    · have hr' : Nat.beq r 0 = false := nb hr
      simp [hr'] at h

/-- The first round moves the head from cell 0 to cell 7. -/
def first : Option (W × Nat) :=
  match loc 200 0 0 0 7 0 with
  | (q,l,r,n) => bif Nat.beq r 0 && Nat.beq q 94 then rounds 900 1 l (n+3) [true] else none

theorem first_run {out : W} {N : Nat} (h : first = some (out,N)) :
    iter N blank = ⟨104,0,code out.reverse⟩ := by
  unfold first at h
  generalize hx : loc 200 0 0 0 7 0 = x at h
  obtain ⟨q,l,r,n⟩ := x
  simp only at h
  by_cases hr : r = 0
  · by_cases hq : q = 94
    · subst hr hq
      simp only [Nat.beq_refl,Bool.and_self,Bool.cond_true] at h
      obtain ⟨j,e,g⟩ := loc_run 200 0 hx
      obtain ⟨i,e',g'⟩ := rounds_run 900 (acc:=[true]) h
      have em := emit1 [] l
      simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add] at g em e
      rw [show N = j+(4*([]:W).length+3)+i by simp only [List.length_nil]; omega,iter_add,iter_add,blank,g]
      exact em ▸ g'
    · have : Nat.beq q 94 = false := nb hq
      simp [this] at h
  · have : Nat.beq r 0 = false := nb hr
    simp [this] at h

open BBZ.DOne.T397 in
theorem computed : first = some ((term program ++ [false]).reverse,1309085) := by decide +kernel

open BBZ.DOne.T397 in
/-- After 1,309,085 steps from the blank tape the literal machine stands in state 104 on the
    397-bit program and the empty environment. All other cells contain zero. -/
theorem boot : iter 1309085 blank = ⟨104,0,code (term program ++ [false])⟩ := by
  have h := first_run computed
  rwa [List.reverse_reverse] at h

#print axioms boot
end Writer155
