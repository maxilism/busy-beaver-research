-- maxilism | CC BY 4.0
-- BM4-83-x1e15 (83 states, strict execution-order 1RB-TNF): BB(83) > F_{lim(BMS)}(10^15) [exact x = 5.559e15]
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

namespace BM4_83_x1e15_Cert
open BM4CertBase

def step : StepFn
  | 0, false => some (true, Dir.R, some 1)
  | 0, true => some (false, Dir.L, some 18)
  | 1, false => some (false, Dir.R, some 2)
  | 1, true => some (true, Dir.R, some 19)
  | 2, false => some (true, Dir.R, some 3)
  | 2, true => some (false, Dir.L, some 20)
  | 3, false => some (true, Dir.R, some 4)
  | 3, true => some (false, Dir.R, some 7)
  | 4, false => some (true, Dir.R, some 5)
  | 4, true => some (false, Dir.R, some 21)
  | 5, false => some (true, Dir.R, some 6)
  | 5, true => some (true, Dir.R, some 5)
  | 6, false => some (true, Dir.L, some 3)
  | 6, true => some (true, Dir.L, some 22)
  | 7, false => some (false, Dir.L, some 11)
  | 7, true => some (false, Dir.R, some 8)
  | 8, false => some (true, Dir.R, some 9)
  | 8, true => some (true, Dir.R, some 8)
  | 9, false => some (true, Dir.L, some 10)
  | 9, true => some (false, Dir.R, some 23)
  | 10, false => some (true, Dir.L, some 7)
  | 10, true => some (true, Dir.L, some 10)
  | 11, false => some (false, Dir.L, some 11)
  | 11, true => some (false, Dir.L, some 12)
  | 12, false => some (false, Dir.L, some 15)
  | 12, true => some (true, Dir.R, some 13)
  | 13, false => some (false, Dir.R, some 13)
  | 13, true => some (true, Dir.R, some 14)
  | 14, false => some (false, Dir.L, some 7)
  | 14, true => some (true, Dir.R, some 14)
  | 15, false => some (false, Dir.R, some 24)
  | 15, true => some (false, Dir.L, some 16)
  | 16, false => some (false, Dir.R, some 17)
  | 16, true => some (true, Dir.R, some 25)
  | 17, false => some (true, Dir.R, some 17)
  | 17, true => some (true, Dir.R, some 5)
  | 18, false => some (false, Dir.R, some 26)
  | 18, true => some (true, Dir.L, some 27)
  | 19, false => some (false, Dir.R, some 28)
  | 19, true => some (true, Dir.R, some 29)
  | 20, false => some (false, Dir.L, some 30)
  | 20, true => some (true, Dir.L, some 20)
  | 21, false => some (true, Dir.R, some 2)
  | 21, true => some (true, Dir.L, some 21)
  | 22, false => some (false, Dir.L, some 31)
  | 22, true => some (true, Dir.R, some 22)
  | 23, false => some (false, Dir.R, some 23)
  | 23, true => some (false, Dir.R, some 32)
  | 24, false => some (false, Dir.R, some 33)
  | 24, true => some (true, Dir.R, some 34)
  | 25, false => some (true, Dir.R, some 24)
  | 25, true => some (false, Dir.L, some 35)
  | 26, false => some (true, Dir.R, some 36)
  | 26, true => some (true, Dir.R, some 37)
  | 27, false => some (false, Dir.L, some 38)
  | 27, true => some (true, Dir.L, some 39)
  | 28, false => some (false, Dir.R, some 40)
  | 28, true => some (true, Dir.R, some 28)
  | 29, false => some (false, Dir.R, some 41)
  | 29, true => some (false, Dir.R, some 42)
  | 30, false => some (false, Dir.L, some 43)
  | 30, true => some (true, Dir.L, some 20)
  | 31, false => some (false, Dir.L, some 44)
  | 31, true => some (true, Dir.L, some 2)
  | 32, false => some (false, Dir.R, some 45)
  | 32, true => some (true, Dir.R, some 46)
  | 33, false => some (true, Dir.R, some 33)
  | 33, true => some (true, Dir.L, some 47)
  | 34, false => some (false, Dir.R, some 48)
  | 34, true => some (false, Dir.R, some 34)
  | 35, false => some (false, Dir.L, some 49)
  | 35, true => some (true, Dir.L, some 35)
  | 36, false => some (true, Dir.R, some 42)
  | 36, true => some (false, Dir.L, some 39)
  | 37, false => some (true, Dir.R, some 45)
  | 37, true => some (true, Dir.L, some 34)
  | 38, false => some (false, Dir.R, some 24)
  | 38, true => some (true, Dir.L, some 38)
  | 39, false => some (false, Dir.L, some 50)
  | 39, true => some (true, Dir.L, some 39)
  | 40, false => some (false, Dir.L, some 51)
  | 40, true => some (true, Dir.R, some 28)
  | 41, false => some (false, Dir.R, some 0)
  | 41, true => some (true, Dir.R, some 52)
  | 42, false => some (true, Dir.R, some 29)
  | 42, true => some (true, Dir.R, some 42)
  | 43, false => some (false, Dir.R, some 23)
  | 43, true => some (true, Dir.R, some 53)
  | 44, false => some (true, Dir.L, some 54)
  | 44, true => some (true, Dir.L, some 44)
  | 45, false => some (false, Dir.R, some 51)
  | 45, true => some (true, Dir.R, some 45)
  | 46, false => some (false, Dir.R, some 55)
  | 46, true => some (true, Dir.R, some 46)
  | 47, false => some (false, Dir.L, some 56)
  | 47, true => some (true, Dir.L, some 47)
  | 48, false => some (false, Dir.R, some 57)
  | 48, true => some (true, Dir.R, some 48)
  | 49, false => some (false, Dir.L, some 58)
  | 49, true => some (false, Dir.R, some 28)
  | 50, false => some (false, Dir.L, some 59)
  | 50, true => some (true, Dir.L, some 39)
  | 51, false => some (false, Dir.L, some 60)
  | 51, true => some (true, Dir.R, some 45)
  | 52, false => some (false, Dir.L, some 52)
  | 52, true => some (true, Dir.L, some 61)
  | 53, false => some (true, Dir.R, some 18)
  | 53, true => some (false, Dir.R, some 62)
  | 54, false => some (false, Dir.L, some 63)
  | 54, true => some (true, Dir.L, some 54)
  | 55, false => some (false, Dir.R, some 6)
  | 55, true => some (true, Dir.R, some 46)
  | 56, false => some (false, Dir.L, some 64)
  | 56, true => some (true, Dir.L, some 20)
  | 57, false => some (false, Dir.R, some 65)
  | 57, true => some (true, Dir.R, some 48)
  | 58, false => some (true, Dir.L, some 0)
  | 58, true => some (true, Dir.L, some 58)
  | 59, false => some (true, Dir.L, some 66)
  | 59, true => some (true, Dir.L, some 59)
  | 60, false => some (false, Dir.L, some 67)
  | 60, true => some (false, Dir.L, some 68)
  | 61, false => some (false, Dir.L, some 21)
  | 61, true => some (false, Dir.L, some 69)
  | 62, false => some (false, Dir.R, some 46)
  | 62, true => some (true, Dir.R, some 62)
  | 63, false => some (false, Dir.R, some 19)
  | 63, true => some (true, Dir.L, some 70)
  | 64, false => some (false, Dir.R, some 71)
  | 64, true => some (true, Dir.L, some 72)
  | 65, false => some (true, Dir.L, some 35)
  | 65, true => some (true, Dir.R, some 65)
  | 66, false => some (false, Dir.R, some 73)
  | 66, true => some (true, Dir.L, some 74)
  | 67, false => some (false, Dir.L, some 75)
  | 67, true => some (false, Dir.L, some 76)
  | 68, false => some (false, Dir.R, some 77)
  | 68, true => some (true, Dir.L, some 78)
  | 69, false => some (false, Dir.L, some 54)
  | 69, true => some (false, Dir.L, some 79)
  | 70, false => some (true, Dir.R, some 29)
  | 70, true => some (true, Dir.L, some 63)
  | 71, false => some (false, Dir.R, some 71)
  | 71, true => some (false, Dir.R, some 9)
  | 72, false => some (false, Dir.L, some 80)
  | 72, true => some (true, Dir.L, some 72)
  | 73, false => some (false, Dir.R, some 48)
  | 73, true => some (true, Dir.R, some 73)
  | 74, false => some (false, Dir.R, some 81)
  | 74, true => some (true, Dir.R, some 43)
  | 75, false => some (false, Dir.L, none)
  | 75, true => some (false, Dir.L, some 61)
  | 76, false => some (false, Dir.L, some 67)
  | 76, true => some (false, Dir.L, some 67)
  | 77, false => some (true, Dir.R, some 77)
  | 77, true => some (false, Dir.R, some 22)
  | 78, false => some (false, Dir.L, some 82)
  | 78, true => some (true, Dir.L, some 78)
  | 79, false => some (false, Dir.L, some 75)
  | 79, true => some (true, Dir.R, some 26)
  | 80, false => some (false, Dir.R, some 16)
  | 80, true => some (true, Dir.L, some 80)
  | 81, false => some (true, Dir.L, some 39)
  | 81, true => some (true, Dir.R, some 81)
  | 82, false => some (true, Dir.L, some 35)
  | 82, true => some (true, Dir.L, some 78)
  | _, _ => none

theorem canonical_1RB : step 0 false = some (true, Dir.R, some 1) := rfl
theorem total_ok : checkTotal step 83 = true := rfl
theorem halts_ok : countHalts step 83 = 1 := rfl
theorem blank_boot_prefix_4000_ok : runBlank step 4000 = some (8, [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true], true, [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]) := rfl

end BM4_83_x1e15_Cert

#print axioms BM4_83_x1e15_Cert.canonical_1RB
#print axioms BM4_83_x1e15_Cert.total_ok
#print axioms BM4_83_x1e15_Cert.halts_ok
#print axioms BM4_83_x1e15_Cert.blank_boot_prefix_4000_ok
