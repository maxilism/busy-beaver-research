-- maxilism | CC BY 4.0
-- BM4-67-x7 (67 states, strict execution-order 1RB-TNF): BB(67) > F_{B_8}(7) = F_{lim(BMS)}(7)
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

namespace BM4_67_x7_Cert
open BM4CertBase

def step : StepFn
  | 0, false => some (true, Dir.R, some 1)
  | 0, true => some (true, Dir.R, some 47)
  | 1, false => some (true, Dir.R, some 2)
  | 1, true => some (true, Dir.L, some 1)
  | 2, false => some (false, Dir.R, some 3)
  | 2, true => some (false, Dir.L, some 19)
  | 3, false => some (true, Dir.L, some 4)
  | 3, true => some (true, Dir.R, some 46)
  | 4, false => some (true, Dir.L, some 5)
  | 4, true => some (true, Dir.L, some 4)
  | 5, false => some (true, Dir.L, some 9)
  | 5, true => some (false, Dir.R, some 6)
  | 6, false => some (true, Dir.R, some 7)
  | 6, true => some (true, Dir.R, some 6)
  | 7, false => some (true, Dir.R, some 8)
  | 7, true => some (false, Dir.R, some 12)
  | 8, false => some (true, Dir.R, some 3)
  | 8, true => some (false, Dir.L, some 52)
  | 9, false => some (false, Dir.L, some 10)
  | 9, true => some (false, Dir.L, some 19)
  | 10, false => some (false, Dir.R, some 11)
  | 10, true => some (false, Dir.L, some 31)
  | 11, false => some (false, Dir.R, some 7)
  | 11, true => some (true, Dir.L, some 51)
  | 12, false => some (false, Dir.R, some 22)
  | 12, true => some (true, Dir.R, some 13)
  | 13, false => some (false, Dir.R, some 14)
  | 13, true => some (true, Dir.R, some 13)
  | 14, false => some (false, Dir.R, some 15)
  | 14, true => some (true, Dir.R, some 13)
  | 15, false => some (false, Dir.L, some 16)
  | 15, true => some (true, Dir.L, some 27)
  | 16, false => some (true, Dir.R, some 17)
  | 16, true => some (true, Dir.L, some 58)
  | 17, false => some (true, Dir.R, some 18)
  | 17, true => some (false, Dir.L, some 11)
  | 18, false => some (true, Dir.R, some 0)
  | 18, true => some (true, Dir.R, some 32)
  | 19, false => some (false, Dir.L, some 20)
  | 19, true => some (true, Dir.L, some 19)
  | 20, false => some (false, Dir.L, some 21)
  | 20, true => some (true, Dir.L, some 19)
  | 21, false => some (false, Dir.R, some 10)
  | 21, true => some (true, Dir.R, some 1)
  | 22, false => some (false, Dir.R, some 23)
  | 22, true => some (true, Dir.R, some 22)
  | 23, false => some (false, Dir.L, some 24)
  | 23, true => some (true, Dir.R, some 22)
  | 24, false => some (false, Dir.L, some 25)
  | 24, true => some (false, Dir.L, some 25)
  | 25, false => some (false, Dir.L, some 26)
  | 25, true => some (false, Dir.L, some 24)
  | 26, false => some (false, Dir.L, none)
  | 26, true => some (false, Dir.L, some 27)
  | 27, false => some (false, Dir.L, some 59)
  | 27, true => some (false, Dir.L, some 28)
  | 28, false => some (false, Dir.L, some 62)
  | 28, true => some (false, Dir.L, some 29)
  | 29, false => some (false, Dir.L, some 26)
  | 29, true => some (false, Dir.R, some 30)
  | 30, false => some (false, Dir.R, some 18)
  | 30, true => some (true, Dir.L, some 30)
  | 31, false => some (false, Dir.L, some 30)
  | 31, true => some (true, Dir.L, some 31)
  | 32, false => some (false, Dir.R, some 35)
  | 32, true => some (false, Dir.L, some 33)
  | 33, false => some (false, Dir.L, some 34)
  | 33, true => some (true, Dir.L, some 33)
  | 34, false => some (false, Dir.L, some 41)
  | 34, true => some (false, Dir.R, some 35)
  | 35, false => some (false, Dir.R, some 36)
  | 35, true => some (true, Dir.R, some 35)
  | 36, false => some (false, Dir.L, some 37)
  | 36, true => some (true, Dir.R, some 35)
  | 37, false => some (false, Dir.L, some 37)
  | 37, true => some (false, Dir.L, some 38)
  | 38, false => some (false, Dir.R, some 42)
  | 38, true => some (true, Dir.L, some 39)
  | 39, false => some (false, Dir.L, some 40)
  | 39, true => some (true, Dir.L, some 39)
  | 40, false => some (true, Dir.L, some 33)
  | 40, true => some (true, Dir.L, some 39)
  | 41, false => some (true, Dir.L, some 17)
  | 41, true => some (true, Dir.L, some 41)
  | 42, false => some (true, Dir.R, some 42)
  | 42, true => some (false, Dir.R, some 43)
  | 43, false => some (true, Dir.R, some 44)
  | 43, true => some (true, Dir.R, some 43)
  | 44, false => some (false, Dir.R, some 45)
  | 44, true => some (false, Dir.R, some 43)
  | 45, false => some (true, Dir.L, some 19)
  | 45, true => some (true, Dir.R, some 15)
  | 46, false => some (true, Dir.R, some 22)
  | 46, true => some (true, Dir.L, some 47)
  | 47, false => some (false, Dir.R, some 48)
  | 47, true => some (false, Dir.R, some 47)
  | 48, false => some (false, Dir.R, some 49)
  | 48, true => some (true, Dir.R, some 48)
  | 49, false => some (false, Dir.R, some 50)
  | 49, true => some (true, Dir.R, some 48)
  | 50, false => some (true, Dir.L, some 33)
  | 50, true => some (true, Dir.R, some 50)
  | 51, false => some (false, Dir.L, some 65)
  | 51, true => some (true, Dir.L, some 52)
  | 52, false => some (false, Dir.L, some 53)
  | 52, true => some (true, Dir.L, some 52)
  | 53, false => some (false, Dir.L, some 54)
  | 53, true => some (true, Dir.L, some 52)
  | 54, false => some (true, Dir.L, some 55)
  | 54, true => some (true, Dir.L, some 54)
  | 55, false => some (false, Dir.R, some 56)
  | 55, true => some (true, Dir.L, some 57)
  | 56, false => some (false, Dir.R, some 48)
  | 56, true => some (true, Dir.R, some 56)
  | 57, false => some (false, Dir.R, some 66)
  | 57, true => some (true, Dir.R, some 58)
  | 58, false => some (false, Dir.L, some 1)
  | 58, true => some (true, Dir.R, some 59)
  | 59, false => some (false, Dir.L, some 61)
  | 59, true => some (false, Dir.R, some 60)
  | 60, false => some (false, Dir.R, some 13)
  | 60, true => some (true, Dir.R, some 60)
  | 61, false => some (true, Dir.L, some 62)
  | 61, true => some (true, Dir.L, some 61)
  | 62, false => some (false, Dir.L, some 63)
  | 62, true => some (true, Dir.L, some 62)
  | 63, false => some (false, Dir.R, some 37)
  | 63, true => some (true, Dir.L, some 64)
  | 64, false => some (true, Dir.R, some 42)
  | 64, true => some (true, Dir.L, some 63)
  | 65, false => some (false, Dir.R, some 0)
  | 65, true => some (true, Dir.L, some 65)
  | 66, false => some (true, Dir.L, some 52)
  | 66, true => some (true, Dir.R, some 66)
  | _, _ => none

theorem canonical_1RB : step 0 false = some (true, Dir.R, some 1) := rfl
theorem total_ok : checkTotal step 67 = true := rfl
theorem halts_ok : countHalts step 67 = 1 := rfl
theorem blank_startup_to_next_field_ok : runBlank step 5634 = some (26, [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true], true, []) := rfl

end BM4_67_x7_Cert

#print axioms BM4_67_x7_Cert.canonical_1RB
#print axioms BM4_67_x7_Cert.total_ok
#print axioms BM4_67_x7_Cert.halts_ok
#print axioms BM4_67_x7_Cert.blank_startup_to_next_field_ok
