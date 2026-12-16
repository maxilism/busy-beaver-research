-- maxilism | CC BY 4.0
-- BM4-69-x14 (69 states, strict execution-order 1RB-TNF): BB(69) > F_{B_15}(14) = F_{lim(BMS)}(14)
-- Pure rfl kernel certificate (0 external imports): proves A0 = 1RB, totality,
-- unique halt, and exact literal blank-tape execution to the startup milestone.
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace BM4CertBase

inductive Dir where
  | L
  | R
  deriving DecidableEq, Repr

abbrev StepFn := Nat → Bool → Option (Bool × Dir × Option Nat)

def checkTotal (step : StepFn) : Nat → Bool
  | 0 => true
  | n + 1 =>
    match step n false, step n true with
    | some _, some _ => checkTotal step n
    | _, _ => false

def countHalts (step : StepFn) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let c0 := match step n false with | some (_, _, none) => 1 | _ => 0
    let c1 := match step n true  with | some (_, _, none) => 1 | _ => 0
    c0 + c1 + countHalts step n

def pushTrim (b : Bool) (xs : List Bool) : List Bool :=
  match b, xs with
  | false, [] => []
  | _, _ => b :: xs

def moveZip (l : List Bool) (w : Bool) (r : List Bool) (d : Dir) :
    List Bool × Bool × List Bool :=
  match d with
  | Dir.L =>
    match l with
    | [] => ([], false, pushTrim w r)
    | b :: tl => (tl, b, pushTrim w r)
  | Dir.R =>
    match r with
    | [] => (pushTrim w l, false, [])
    | b :: tl => (pushTrim w l, b, tl)

def runLoop (step : StepFn) :
    Nat → Nat → List Bool → Bool → List Bool → Option (Nat × List Bool × Bool × List Bool)
  | 0, q, l, c, r => some (q, l, c, r)
  | n + 1, q, l, c, r =>
    match step q c with
    | some (w, d, some nq) =>
      let (l', c', r') := moveZip l w r d
      runLoop step n nq l' c' r'
    | _ => none

def runBlank (step : StepFn) (nSteps : Nat) :
    Option (Nat × List Bool × Bool × List Bool) :=
  runLoop step nSteps 0 [] false []

end BM4CertBase

namespace BM4_69_x14_Cert
open BM4CertBase

def step : StepFn
  | 0, false => some (true, Dir.R, some 1)
  | 0, true => some (false, Dir.L, some 56)
  | 1, false => some (true, Dir.R, some 2)
  | 1, true => some (true, Dir.R, some 18)
  | 2, false => some (true, Dir.R, some 3)
  | 2, true => some (true, Dir.R, some 2)
  | 3, false => some (false, Dir.R, some 4)
  | 3, true => some (false, Dir.R, some 2)
  | 4, false => some (true, Dir.R, some 5)
  | 4, true => some (true, Dir.R, some 66)
  | 5, false => some (true, Dir.R, some 6)
  | 5, true => some (true, Dir.L, some 5)
  | 6, false => some (true, Dir.L, some 7)
  | 6, true => some (false, Dir.L, some 21)
  | 7, false => some (true, Dir.L, some 8)
  | 7, true => some (true, Dir.L, some 7)
  | 8, false => some (true, Dir.L, some 10)
  | 8, true => some (false, Dir.R, some 9)
  | 9, false => some (true, Dir.R, some 4)
  | 9, true => some (true, Dir.R, some 9)
  | 10, false => some (false, Dir.L, some 11)
  | 10, true => some (false, Dir.L, some 21)
  | 11, false => some (false, Dir.R, some 12)
  | 11, true => some (false, Dir.L, some 33)
  | 12, false => some (false, Dir.R, some 12)
  | 12, true => some (false, Dir.R, some 13)
  | 13, false => some (false, Dir.R, some 24)
  | 13, true => some (true, Dir.R, some 14)
  | 14, false => some (false, Dir.R, some 15)
  | 14, true => some (true, Dir.R, some 14)
  | 15, false => some (false, Dir.R, some 16)
  | 15, true => some (true, Dir.R, some 14)
  | 16, false => some (false, Dir.L, some 17)
  | 16, true => some (true, Dir.L, some 39)
  | 17, false => some (true, Dir.R, some 18)
  | 17, true => some (true, Dir.L, some 65)
  | 18, false => some (true, Dir.R, some 19)
  | 18, true => some (false, Dir.R, some 2)
  | 19, false => some (true, Dir.R, some 20)
  | 19, true => some (false, Dir.L, some 54)
  | 20, false => some (true, Dir.R, some 0)
  | 20, true => some (true, Dir.R, some 34)
  | 21, false => some (false, Dir.L, some 22)
  | 21, true => some (true, Dir.L, some 21)
  | 22, false => some (false, Dir.L, some 23)
  | 22, true => some (true, Dir.L, some 21)
  | 23, false => some (false, Dir.R, some 12)
  | 23, true => some (true, Dir.R, some 48)
  | 24, false => some (false, Dir.R, some 25)
  | 24, true => some (true, Dir.R, some 24)
  | 25, false => some (false, Dir.L, some 26)
  | 25, true => some (true, Dir.R, some 24)
  | 26, false => some (false, Dir.L, some 27)
  | 26, true => some (false, Dir.L, some 27)
  | 27, false => some (false, Dir.L, some 28)
  | 27, true => some (false, Dir.L, some 26)
  | 28, false => some (false, Dir.L, none)
  | 28, true => some (false, Dir.L, some 29)
  | 29, false => some (false, Dir.L, some 5)
  | 29, true => some (false, Dir.L, some 30)
  | 30, false => some (false, Dir.L, some 64)
  | 30, true => some (false, Dir.L, some 31)
  | 31, false => some (false, Dir.L, some 28)
  | 31, true => some (false, Dir.R, some 32)
  | 32, false => some (false, Dir.R, some 20)
  | 32, true => some (true, Dir.L, some 32)
  | 33, false => some (false, Dir.L, some 32)
  | 33, true => some (true, Dir.L, some 33)
  | 34, false => some (false, Dir.R, some 37)
  | 34, true => some (false, Dir.L, some 35)
  | 35, false => some (false, Dir.L, some 36)
  | 35, true => some (true, Dir.L, some 35)
  | 36, false => some (false, Dir.L, some 44)
  | 36, true => some (false, Dir.R, some 37)
  | 37, false => some (false, Dir.R, some 38)
  | 37, true => some (true, Dir.R, some 37)
  | 38, false => some (false, Dir.L, some 39)
  | 38, true => some (true, Dir.R, some 37)
  | 39, false => some (false, Dir.L, some 40)
  | 39, true => some (true, Dir.R, some 50)
  | 40, false => some (false, Dir.L, some 63)
  | 40, true => some (false, Dir.L, some 41)
  | 41, false => some (false, Dir.R, some 45)
  | 41, true => some (true, Dir.L, some 42)
  | 42, false => some (false, Dir.L, some 43)
  | 42, true => some (true, Dir.L, some 42)
  | 43, false => some (true, Dir.L, some 35)
  | 43, true => some (true, Dir.L, some 42)
  | 44, false => some (true, Dir.L, some 19)
  | 44, true => some (true, Dir.L, some 44)
  | 45, false => some (true, Dir.R, some 45)
  | 45, true => some (false, Dir.R, some 46)
  | 46, false => some (false, Dir.R, some 47)
  | 46, true => some (true, Dir.R, some 46)
  | 47, false => some (true, Dir.L, some 21)
  | 47, true => some (true, Dir.R, some 49)
  | 48, false => some (true, Dir.R, some 46)
  | 48, true => some (false, Dir.R, some 62)
  | 49, false => some (true, Dir.R, some 24)
  | 49, true => some (true, Dir.L, some 50)
  | 50, false => some (false, Dir.R, some 51)
  | 50, true => some (false, Dir.R, some 50)
  | 51, false => some (false, Dir.R, some 52)
  | 51, true => some (true, Dir.R, some 51)
  | 52, false => some (false, Dir.R, some 53)
  | 52, true => some (true, Dir.R, some 51)
  | 53, false => some (true, Dir.L, some 35)
  | 53, true => some (true, Dir.R, some 53)
  | 54, false => some (false, Dir.R, some 20)
  | 54, true => some (true, Dir.L, some 55)
  | 55, false => some (false, Dir.L, some 67)
  | 55, true => some (true, Dir.L, some 56)
  | 56, false => some (false, Dir.L, some 57)
  | 56, true => some (true, Dir.L, some 56)
  | 57, false => some (false, Dir.L, some 58)
  | 57, true => some (true, Dir.L, some 56)
  | 58, false => some (true, Dir.L, some 59)
  | 58, true => some (true, Dir.L, some 58)
  | 59, false => some (false, Dir.R, some 60)
  | 59, true => some (true, Dir.L, some 61)
  | 60, false => some (false, Dir.R, some 51)
  | 60, true => some (true, Dir.R, some 60)
  | 61, false => some (false, Dir.R, some 68)
  | 61, true => some (true, Dir.R, some 23)
  | 62, false => some (false, Dir.R, some 14)
  | 62, true => some (true, Dir.R, some 62)
  | 63, false => some (true, Dir.L, some 64)
  | 63, true => some (true, Dir.L, some 63)
  | 64, false => some (false, Dir.L, some 65)
  | 64, true => some (true, Dir.L, some 64)
  | 65, false => some (false, Dir.R, some 1)
  | 65, true => some (true, Dir.L, some 17)
  | 66, false => some (false, Dir.L, some 66)
  | 66, true => some (true, Dir.L, some 29)
  | 67, false => some (false, Dir.R, some 39)
  | 67, true => some (true, Dir.L, some 67)
  | 68, false => some (true, Dir.L, some 56)
  | 68, true => some (true, Dir.R, some 68)
  | _, _ => none

theorem canonical_1RB : step 0 false = some (true, Dir.R, some 1) := rfl
theorem total_ok : checkTotal step 69 = true := rfl
theorem halts_ok : countHalts step 69 = 1 := rfl
theorem blank_startup_to_next_field_ok : runBlank step 19833 = some (28, [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true], true, []) := rfl

end BM4_69_x14_Cert

#print axioms BM4_69_x14_Cert.canonical_1RB
#print axioms BM4_69_x14_Cert.total_ok
#print axioms BM4_69_x14_Cert.halts_ok
#print axioms BM4_69_x14_Cert.blank_startup_to_next_field_ok
