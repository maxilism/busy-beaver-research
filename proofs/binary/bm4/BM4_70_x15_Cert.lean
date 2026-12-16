-- maxilism | CC BY 4.0
-- BM4-70-x15 (70 states, strict execution-order 1RB-TNF): BB(70) > F_{B_16}(15) = F_{lim(BMS)}(15)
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

namespace BM4_70_x15_Cert
open BM4CertBase

def step : StepFn
  | 0, false => some (true, Dir.R, some 1)
  | 0, true => some (true, Dir.R, some 30)
  | 1, false => some (true, Dir.R, some 2)
  | 1, true => some (true, Dir.L, some 1)
  | 2, false => some (true, Dir.R, some 3)
  | 2, true => some (false, Dir.L, some 20)
  | 3, false => some (false, Dir.R, some 4)
  | 3, true => some (true, Dir.L, some 54)
  | 4, false => some (true, Dir.R, some 5)
  | 4, true => some (true, Dir.R, some 4)
  | 5, false => some (true, Dir.R, some 6)
  | 5, true => some (false, Dir.L, some 55)
  | 6, false => some (true, Dir.R, some 7)
  | 6, true => some (true, Dir.R, some 33)
  | 7, false => some (true, Dir.L, some 8)
  | 7, true => some (true, Dir.R, some 18)
  | 8, false => some (true, Dir.L, some 9)
  | 8, true => some (true, Dir.L, some 8)
  | 9, false => some (false, Dir.L, some 10)
  | 9, true => some (false, Dir.R, some 4)
  | 10, false => some (false, Dir.L, some 11)
  | 10, true => some (true, Dir.L, some 20)
  | 11, false => some (false, Dir.R, some 12)
  | 11, true => some (true, Dir.L, some 35)
  | 12, false => some (false, Dir.R, some 12)
  | 12, true => some (false, Dir.R, some 13)
  | 13, false => some (false, Dir.R, some 23)
  | 13, true => some (true, Dir.R, some 14)
  | 14, false => some (false, Dir.R, some 15)
  | 14, true => some (true, Dir.R, some 14)
  | 15, false => some (true, Dir.R, some 16)
  | 15, true => some (true, Dir.R, some 14)
  | 16, false => some (true, Dir.L, some 17)
  | 16, true => some (true, Dir.L, some 28)
  | 17, false => some (false, Dir.R, some 69)
  | 17, true => some (true, Dir.R, some 7)
  | 18, false => some (true, Dir.R, some 19)
  | 18, true => some (false, Dir.R, some 60)
  | 19, false => some (true, Dir.R, some 0)
  | 19, true => some (false, Dir.L, some 3)
  | 20, false => some (false, Dir.L, some 21)
  | 20, true => some (true, Dir.L, some 20)
  | 21, false => some (false, Dir.L, some 22)
  | 21, true => some (true, Dir.L, some 20)
  | 22, false => some (false, Dir.R, some 12)
  | 22, true => some (true, Dir.R, some 37)
  | 23, false => some (false, Dir.R, some 24)
  | 23, true => some (true, Dir.R, some 23)
  | 24, false => some (false, Dir.L, some 25)
  | 24, true => some (true, Dir.R, some 23)
  | 25, false => some (false, Dir.L, some 26)
  | 25, true => some (false, Dir.L, some 42)
  | 26, false => some (false, Dir.L, some 28)
  | 26, true => some (false, Dir.L, some 27)
  | 27, false => some (false, Dir.L, some 26)
  | 27, true => some (false, Dir.L, some 26)
  | 28, false => some (false, Dir.L, none)
  | 28, true => some (false, Dir.L, some 29)
  | 29, false => some (false, Dir.L, some 61)
  | 29, true => some (false, Dir.L, some 30)
  | 30, false => some (false, Dir.R, some 40)
  | 30, true => some (false, Dir.L, some 31)
  | 31, false => some (false, Dir.L, some 28)
  | 31, true => some (true, Dir.R, some 32)
  | 32, false => some (true, Dir.R, some 33)
  | 32, true => some (true, Dir.L, some 63)
  | 33, false => some (false, Dir.R, some 34)
  | 33, true => some (false, Dir.R, some 64)
  | 34, false => some (false, Dir.R, some 19)
  | 34, true => some (true, Dir.R, some 65)
  | 35, false => some (false, Dir.L, some 36)
  | 35, true => some (true, Dir.L, some 35)
  | 36, false => some (false, Dir.R, some 22)
  | 36, true => some (true, Dir.L, some 36)
  | 37, false => some (true, Dir.R, some 47)
  | 37, true => some (false, Dir.L, some 38)
  | 38, false => some (false, Dir.L, some 39)
  | 38, true => some (true, Dir.L, some 38)
  | 39, false => some (false, Dir.L, some 45)
  | 39, true => some (false, Dir.R, some 40)
  | 40, false => some (false, Dir.R, some 41)
  | 40, true => some (true, Dir.R, some 40)
  | 41, false => some (false, Dir.L, some 24)
  | 41, true => some (true, Dir.R, some 40)
  | 42, false => some (false, Dir.R, some 46)
  | 42, true => some (true, Dir.L, some 43)
  | 43, false => some (false, Dir.L, some 44)
  | 43, true => some (true, Dir.L, some 43)
  | 44, false => some (true, Dir.L, some 38)
  | 44, true => some (true, Dir.L, some 43)
  | 45, false => some (true, Dir.L, some 19)
  | 45, true => some (true, Dir.L, some 45)
  | 46, false => some (true, Dir.R, some 46)
  | 46, true => some (false, Dir.R, some 47)
  | 47, false => some (false, Dir.R, some 48)
  | 47, true => some (true, Dir.R, some 47)
  | 48, false => some (true, Dir.L, some 20)
  | 48, true => some (true, Dir.R, some 49)
  | 49, false => some (true, Dir.R, some 23)
  | 49, true => some (true, Dir.L, some 50)
  | 50, false => some (false, Dir.R, some 51)
  | 50, true => some (false, Dir.R, some 50)
  | 51, false => some (false, Dir.R, some 52)
  | 51, true => some (true, Dir.R, some 51)
  | 52, false => some (false, Dir.R, some 53)
  | 52, true => some (true, Dir.R, some 51)
  | 53, false => some (true, Dir.L, some 38)
  | 53, true => some (true, Dir.R, some 53)
  | 54, false => some (false, Dir.L, some 68)
  | 54, true => some (true, Dir.L, some 55)
  | 55, false => some (false, Dir.L, some 56)
  | 55, true => some (true, Dir.L, some 55)
  | 56, false => some (false, Dir.L, some 57)
  | 56, true => some (true, Dir.L, some 55)
  | 57, false => some (true, Dir.L, some 58)
  | 57, true => some (true, Dir.L, some 57)
  | 58, false => some (false, Dir.R, some 59)
  | 58, true => some (true, Dir.L, some 17)
  | 59, false => some (false, Dir.R, some 51)
  | 59, true => some (true, Dir.R, some 59)
  | 60, false => some (false, Dir.R, some 14)
  | 60, true => some (true, Dir.R, some 60)
  | 61, false => some (true, Dir.L, some 62)
  | 61, true => some (true, Dir.L, some 61)
  | 62, false => some (false, Dir.L, some 63)
  | 62, true => some (true, Dir.L, some 62)
  | 63, false => some (false, Dir.R, some 6)
  | 63, true => some (true, Dir.L, some 32)
  | 64, false => some (true, Dir.R, some 33)
  | 64, true => some (true, Dir.R, some 64)
  | 65, false => some (false, Dir.L, some 65)
  | 65, true => some (true, Dir.L, some 66)
  | 66, false => some (false, Dir.L, some 1)
  | 66, true => some (false, Dir.L, some 67)
  | 67, false => some (false, Dir.L, some 62)
  | 67, true => some (true, Dir.R, some 50)
  | 68, false => some (false, Dir.R, some 67)
  | 68, true => some (true, Dir.L, some 68)
  | 69, false => some (true, Dir.L, some 55)
  | 69, true => some (true, Dir.R, some 69)
  | _, _ => none

theorem canonical_1RB : step 0 false = some (true, Dir.R, some 1) := rfl
theorem total_ok : checkTotal step 70 = true := rfl
theorem halts_ok : countHalts step 70 = 1 := rfl
theorem blank_startup_to_next_field_ok : runBlank step 22341 = some (28, [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true], true, []) := rfl

end BM4_70_x15_Cert

#print axioms BM4_70_x15_Cert.canonical_1RB
#print axioms BM4_70_x15_Cert.total_ok
#print axioms BM4_70_x15_Cert.halts_ok
#print axioms BM4_70_x15_Cert.blank_startup_to_next_field_ok
