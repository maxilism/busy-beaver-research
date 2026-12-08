-- maxilism | CC BY 4.0
-- BM4-68-x13 (68 states, strict execution-order 1RB-TNF): BB(68) > F_{B_14}(13) = F_{lim(BMS)}(13)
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

namespace BM4_68_x13_Cert
open BM4CertBase

def step : StepFn
  | 0, false => some (true, Dir.R, some 1)
  | 0, true => some (false, Dir.L, some 53)
  | 1, false => some (true, Dir.R, some 2)
  | 1, true => some (true, Dir.R, some 1)
  | 2, false => some (false, Dir.R, some 3)
  | 2, true => some (false, Dir.R, some 1)
  | 3, false => some (true, Dir.R, some 4)
  | 3, true => some (true, Dir.R, some 64)
  | 4, false => some (true, Dir.R, some 5)
  | 4, true => some (true, Dir.R, some 48)
  | 5, false => some (true, Dir.L, some 6)
  | 5, true => some (true, Dir.R, some 18)
  | 6, false => some (true, Dir.L, some 7)
  | 6, true => some (true, Dir.L, some 6)
  | 7, false => some (true, Dir.L, some 11)
  | 7, true => some (false, Dir.R, some 8)
  | 8, false => some (true, Dir.R, some 9)
  | 8, true => some (true, Dir.R, some 8)
  | 9, false => some (true, Dir.R, some 10)
  | 9, true => some (false, Dir.L, some 30)
  | 10, false => some (true, Dir.R, some 3)
  | 10, true => some (true, Dir.R, some 33)
  | 11, false => some (false, Dir.L, some 12)
  | 11, true => some (false, Dir.L, some 19)
  | 12, false => some (false, Dir.R, some 13)
  | 12, true => some (false, Dir.L, some 31)
  | 13, false => some (false, Dir.R, some 13)
  | 13, true => some (false, Dir.R, some 14)
  | 14, false => some (false, Dir.R, some 22)
  | 14, true => some (true, Dir.R, some 15)
  | 15, false => some (false, Dir.R, some 16)
  | 15, true => some (true, Dir.R, some 15)
  | 16, false => some (false, Dir.R, some 17)
  | 16, true => some (true, Dir.R, some 15)
  | 17, false => some (true, Dir.L, some 4)
  | 17, true => some (true, Dir.L, some 38)
  | 18, false => some (true, Dir.R, some 0)
  | 18, true => some (true, Dir.R, some 47)
  | 19, false => some (false, Dir.L, some 20)
  | 19, true => some (true, Dir.L, some 19)
  | 20, false => some (false, Dir.L, some 21)
  | 20, true => some (true, Dir.L, some 19)
  | 21, false => some (false, Dir.R, some 13)
  | 21, true => some (true, Dir.R, some 46)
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
  | 27, false => some (false, Dir.L, some 65)
  | 27, true => some (false, Dir.L, some 28)
  | 28, false => some (false, Dir.L, some 61)
  | 28, true => some (false, Dir.L, some 29)
  | 29, false => some (false, Dir.L, some 26)
  | 29, true => some (false, Dir.R, some 30)
  | 30, false => some (false, Dir.R, some 18)
  | 30, true => some (true, Dir.L, some 52)
  | 31, false => some (false, Dir.L, some 32)
  | 31, true => some (true, Dir.L, some 31)
  | 32, false => some (false, Dir.R, some 10)
  | 32, true => some (true, Dir.L, some 32)
  | 33, false => some (false, Dir.R, some 36)
  | 33, true => some (false, Dir.L, some 34)
  | 34, false => some (false, Dir.L, some 35)
  | 34, true => some (true, Dir.L, some 34)
  | 35, false => some (false, Dir.L, some 43)
  | 35, true => some (false, Dir.R, some 36)
  | 36, false => some (false, Dir.R, some 37)
  | 36, true => some (true, Dir.R, some 36)
  | 37, false => some (false, Dir.L, some 38)
  | 37, true => some (true, Dir.R, some 36)
  | 38, false => some (false, Dir.L, some 39)
  | 38, true => some (true, Dir.R, some 2)
  | 39, false => some (false, Dir.L, some 60)
  | 39, true => some (false, Dir.L, some 40)
  | 40, false => some (false, Dir.R, some 44)
  | 40, true => some (true, Dir.L, some 41)
  | 41, false => some (false, Dir.L, some 42)
  | 41, true => some (true, Dir.L, some 41)
  | 42, false => some (true, Dir.L, some 34)
  | 42, true => some (true, Dir.L, some 41)
  | 43, false => some (true, Dir.L, some 9)
  | 43, true => some (true, Dir.L, some 43)
  | 44, false => some (true, Dir.R, some 44)
  | 44, true => some (false, Dir.R, some 45)
  | 45, false => some (true, Dir.L, some 11)
  | 45, true => some (true, Dir.R, some 45)
  | 46, false => some (true, Dir.R, some 30)
  | 46, true => some (false, Dir.R, some 59)
  | 47, false => some (true, Dir.R, some 22)
  | 47, true => some (true, Dir.L, some 48)
  | 48, false => some (false, Dir.R, some 49)
  | 48, true => some (false, Dir.R, some 48)
  | 49, false => some (false, Dir.R, some 50)
  | 49, true => some (true, Dir.R, some 49)
  | 50, false => some (false, Dir.R, some 51)
  | 50, true => some (true, Dir.R, some 49)
  | 51, false => some (true, Dir.L, some 34)
  | 51, true => some (true, Dir.R, some 51)
  | 52, false => some (false, Dir.L, some 66)
  | 52, true => some (true, Dir.L, some 53)
  | 53, false => some (false, Dir.L, some 54)
  | 53, true => some (true, Dir.L, some 53)
  | 54, false => some (false, Dir.L, some 55)
  | 54, true => some (true, Dir.L, some 53)
  | 55, false => some (true, Dir.L, some 56)
  | 55, true => some (true, Dir.L, some 55)
  | 56, false => some (false, Dir.R, some 57)
  | 56, true => some (true, Dir.L, some 58)
  | 57, false => some (false, Dir.R, some 49)
  | 57, true => some (true, Dir.R, some 57)
  | 58, false => some (false, Dir.R, some 67)
  | 58, true => some (true, Dir.R, some 21)
  | 59, false => some (false, Dir.R, some 15)
  | 59, true => some (true, Dir.R, some 59)
  | 60, false => some (true, Dir.L, some 61)
  | 60, true => some (true, Dir.L, some 60)
  | 61, false => some (false, Dir.L, some 62)
  | 61, true => some (true, Dir.L, some 61)
  | 62, false => some (false, Dir.R, some 38)
  | 62, true => some (true, Dir.L, some 63)
  | 63, false => some (true, Dir.R, some 2)
  | 63, true => some (true, Dir.L, some 62)
  | 64, false => some (false, Dir.L, some 64)
  | 64, true => some (true, Dir.L, some 27)
  | 65, false => some (true, Dir.R, some 11)
  | 65, true => some (true, Dir.L, some 65)
  | 66, false => some (false, Dir.R, some 4)
  | 66, true => some (true, Dir.L, some 66)
  | 67, false => some (true, Dir.L, some 53)
  | 67, true => some (true, Dir.R, some 67)
  | _, _ => none

theorem canonical_1RB : step 0 false = some (true, Dir.R, some 1) := rfl
theorem total_ok : checkTotal step 68 = true := rfl
theorem halts_ok : countHalts step 68 = 1 := rfl
theorem blank_startup_to_next_field_ok : runBlank step 16554 = some (26, [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true], true, []) := rfl

end BM4_68_x13_Cert

#print axioms BM4_68_x13_Cert.canonical_1RB
#print axioms BM4_68_x13_Cert.total_ok
#print axioms BM4_68_x13_Cert.halts_ok
#print axioms BM4_68_x13_Cert.blank_startup_to_next_field_ok
