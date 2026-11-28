-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Std

namespace Eight

inductive Q where | A | B | C | D | E | F | G | H | Z
  deriving DecidableEq, Repr
open Q

structure Action where
  bit : Bool
  right : Bool
  dest : Q
  deriving DecidableEq

abbrev Table := Q → Bool → Option Action

def m3 : Table
  | A,false => some ⟨true,true,B⟩  | A,true => some ⟨false,false,C⟩
  | B,false => some ⟨true,false,C⟩ | B,true => some ⟨true,true,A⟩
  | C,false => some ⟨true,true,E⟩  | C,true => some ⟨false,false,D⟩
  | D,false => some ⟨false,true,B⟩ | D,true => some ⟨false,false,G⟩
  | E,false => some ⟨true,true,F⟩  | E,true => some ⟨false,true,C⟩
  | F,false => some ⟨true,true,A⟩  | F,true => some ⟨true,true,Z⟩
  | G,false => some ⟨false,false,C⟩ | G,true => some ⟨true,true,B⟩
  | _,_ => none

def eight : Table
  | A,false => some ⟨true,false,H⟩
  | H,false => some ⟨false,false,B⟩ | H,true => some ⟨true,true,G⟩
  | q,s => m3 q s

def qchar : Q → Char
  | A => 'A' | B => 'B' | C => 'C' | D => 'D' | E => 'E'
  | F => 'F' | G => 'G' | H => 'H' | Z => 'Z'
def encode (act : Option Action) := match act with
  | none => "---"
  | some a => String.ofList [if a.bit then '1' else '0',
      if a.right then 'R' else 'L', qchar a.dest]
def code (t : Table) (qs : List Q) :=
  String.intercalate "_" (qs.map fun q => encode (t q false) ++ encode (t q true))

theorem reference_table : code m3 [A,B,C,D,E,F,G] =
    "1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1RA1RZ_0LC1RB" := by decide
theorem witness_table : code eight [A,B,C,D,E,F,G,H] =
    "1LH0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1RA1RZ_0LC1RB_0LB1RG" := by decide

-- Each stack runs from the head outward. All cells beyond its end are zero.
structure Cfg where
  q : Q
  pos : Int
  left : List Bool
  read : Bool
  right : List Bool
  deriving DecidableEq, Repr

def pushCell (b : Bool) (xs : List Bool) :=
  match b,xs with | false,[] => [] | b,xs => b::xs

def exec (a : Action) (c : Cfg) : Cfg :=
  if a.right then
    ⟨a.dest,c.pos+1,pushCell a.bit c.left,c.right.headD false,c.right.drop 1⟩
  else
    ⟨a.dest,c.pos-1,c.left.drop 1,c.left.headD false,pushCell a.bit c.right⟩

def step (t : Table) (c : Cfg) := match t c.q c.read with
  | none => c
  | some a => exec a c

def run (t : Table) : Nat → Cfg → Cfg
  | 0,c => c
  | n+1,c => run t n (step t c)

theorem run_add (t : Table) (n m : Nat) (c : Cfg) :
    run t (n+m) c = run t m (run t n c) := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add]; exact ih (step t c)

def blank : Cfg := ⟨A,0,[],false,[]⟩
def singleton : Cfg := ⟨B,-2,[],false,[false,true]⟩
theorem bootstrap : run eight 2 blank = singleton := rfl

def Good (c : Cfg) := c.q ≠ H ∧ (c.q = A → c.left.headD false = true)
theorem singleton_good : Good singleton := by simp [Good, singleton]

theorem next_good (c : Cfg) (hc : Good c) : Good (step m3 c) := by
  rcases c with ⟨q,pos,left,read,right⟩
  cases q <;> cases read <;> simp_all [Good, step, m3, exec, pushCell]

def width (c : Cfg) := if c.q = A ∧ c.read = false then 3 else 1

theorem one_sim (c : Cfg) (hc : Good c) :
    run eight (width c) c = step m3 c := by
  rcases c with ⟨q,pos,left,read,right⟩
  cases q <;> cases read <;> try rfl
  all_goals simp_all [Good]
  cases left with
  | nil => simp_all
  | cons bit stack =>
    cases bit with
    | false => simp_all
    | true => simp [width,run,step,eight,m3,exec,pushCell]

def ticks : Nat → Cfg → Nat
  | 0,_ => 0
  | n+1,c => width c + ticks n (step m3 c)

theorem sync (n : Nat) (c : Cfg) (hc : Good c) :
    run eight (ticks n c) c = run m3 n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [ticks, run_add, one_sim c hc]
    exact ih _ (next_good c hc)

theorem from_blank (n : Nat) :
    run eight (2+ticks n singleton) blank = run m3 n singleton := by
  rw [run_add, bootstrap, sync _ _ singleton_good]

theorem ticks_ge (n : Nat) (c : Cfg) : n ≤ ticks n c := by
  induction n generalizing c with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := ih (step m3 c)
    have hw : 0 < width c := by unfold width; split <;> decide
    rw [ticks]; omega

theorem z_fixed (z : Cfg) (hz : z.q = Z) (n : Nat) : run eight n z = z := by
  have h : step eight z = z := by cases hr : z.read <;> simp [step,hz,hr,eight,m3]
  induction n with
  | zero => rfl
  | succ n ih => simpa only [run,h] using ih

-- In particular the extra steps cannot hit an extra terminal configuration.
theorem terminal_iff (z : Cfg) (hz : z.q = Z) :
    (∃ t, run eight t blank = z) ↔ ∃ n, run m3 n singleton = z := by
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t,?_⟩
    have h := ticks_ge t singleton
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show t ≤ 2+ticks t singleton by omega)
    rw [← from_blank, hk, run_add,ht,z_fixed _ hz]
  · rintro ⟨n,hn⟩
    exact ⟨2+ticks n singleton,(from_blank n).trans hn⟩

def pairU := [false,true]
def pairV := [true,true]
def wordD := List.flatten (List.replicate 4 pairU)
def wordT := pairV ++ pairV
def seedWord := pairV ++ pairU ++ wordD ++ List.flatten (List.replicate 6 wordT)
  ++ pairV ++ [false,true,true]
def seed : Cfg := ⟨F,24,seedWord.reverse,false,[]⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem prefix994 : run m3 994 singleton = seed := by decide
theorem clock994 : ticks 994 singleton = 1146 := by decide
theorem actual_seed : run eight 1148 blank = seed := by
  have h := from_blank 994
  rw [clock994,prefix994] at h
  exact h
theorem seed_size : seedWord.length = 41 ∧ seedWord.count true = 35 := by decide

#print axioms from_blank
#print axioms terminal_iff
#print axioms actual_seed
end Eight
