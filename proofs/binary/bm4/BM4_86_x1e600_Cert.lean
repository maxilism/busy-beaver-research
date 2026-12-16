-- maxilism | CC BY 4.0
-- BM4-86-x1e600 (86 states, strict execution-order 1RB-TNF): BB(86) > F_{lim(BMS)}(10^600) [exact x > 2.11e602]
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

namespace BM4_86_x1e600_Cert
open BM4CertBase

def step : StepFn
  | 0, false => some (true, Dir.R, some 1)
  | 0, true => some (true, Dir.R, some 22)
  | 1, false => some (false, Dir.R, some 2)
  | 1, true => some (true, Dir.L, some 23)
  | 2, false => some (true, Dir.R, some 3)
  | 2, true => some (true, Dir.R, some 24)
  | 3, false => some (true, Dir.R, some 4)
  | 3, true => some (false, Dir.L, some 25)
  | 4, false => some (true, Dir.R, some 5)
  | 4, true => some (true, Dir.L, some 26)
  | 5, false => some (true, Dir.R, some 6)
  | 5, true => some (false, Dir.R, some 27)
  | 6, false => some (true, Dir.R, some 7)
  | 6, true => some (true, Dir.R, some 28)
  | 7, false => some (false, Dir.R, some 8)
  | 7, true => some (true, Dir.R, some 7)
  | 8, false => some (true, Dir.L, some 9)
  | 8, true => some (false, Dir.R, some 29)
  | 9, false => some (false, Dir.R, some 10)
  | 9, true => some (false, Dir.L, some 30)
  | 10, false => some (false, Dir.L, some 15)
  | 10, true => some (false, Dir.R, some 11)
  | 11, false => some (true, Dir.R, some 12)
  | 11, true => some (true, Dir.R, some 11)
  | 12, false => some (true, Dir.R, some 13)
  | 12, true => some (true, Dir.L, some 12)
  | 13, false => some (true, Dir.L, some 14)
  | 13, true => some (false, Dir.L, some 31)
  | 14, false => some (true, Dir.L, some 10)
  | 14, true => some (true, Dir.L, some 14)
  | 15, false => some (false, Dir.L, some 15)
  | 15, true => some (false, Dir.L, some 16)
  | 16, false => some (false, Dir.L, some 19)
  | 16, true => some (true, Dir.R, some 17)
  | 17, false => some (false, Dir.R, some 17)
  | 17, true => some (true, Dir.R, some 18)
  | 18, false => some (false, Dir.L, some 10)
  | 18, true => some (true, Dir.R, some 18)
  | 19, false => some (false, Dir.R, some 32)
  | 19, true => some (false, Dir.L, some 20)
  | 20, false => some (false, Dir.R, some 21)
  | 20, true => some (true, Dir.R, some 33)
  | 21, false => some (true, Dir.R, some 21)
  | 21, true => some (true, Dir.R, some 7)
  | 22, false => some (true, Dir.L, some 34)
  | 22, true => some (false, Dir.L, some 35)
  | 23, false => some (false, Dir.L, some 36)
  | 23, true => some (true, Dir.L, some 25)
  | 24, false => some (true, Dir.R, some 37)
  | 24, true => some (true, Dir.L, some 38)
  | 25, false => some (false, Dir.L, some 39)
  | 25, true => some (true, Dir.L, some 25)
  | 26, false => some (true, Dir.L, some 12)
  | 26, true => some (false, Dir.L, some 40)
  | 27, false => some (false, Dir.R, some 27)
  | 27, true => some (false, Dir.R, some 41)
  | 28, false => some (true, Dir.R, some 42)
  | 28, true => some (false, Dir.L, some 9)
  | 29, false => some (false, Dir.R, some 43)
  | 29, true => some (true, Dir.R, some 29)
  | 30, false => some (false, Dir.L, some 44)
  | 30, true => some (true, Dir.R, some 28)
  | 31, false => some (false, Dir.L, some 45)
  | 31, true => some (true, Dir.L, some 31)
  | 32, false => some (false, Dir.R, some 46)
  | 32, true => some (true, Dir.R, some 47)
  | 33, false => some (true, Dir.R, some 32)
  | 33, true => some (false, Dir.L, some 1)
  | 34, false => some (false, Dir.L, some 4)
  | 34, true => some (true, Dir.L, some 48)
  | 35, false => some (false, Dir.L, some 49)
  | 35, true => some (true, Dir.L, some 35)
  | 36, false => some (false, Dir.R, some 50)
  | 36, true => some (true, Dir.L, some 36)
  | 37, false => some (false, Dir.R, some 51)
  | 37, true => some (true, Dir.R, some 37)
  | 38, false => some (false, Dir.R, some 52)
  | 38, true => some (false, Dir.R, some 38)
  | 39, false => some (false, Dir.L, some 53)
  | 39, true => some (true, Dir.L, some 25)
  | 40, false => some (true, Dir.L, some 54)
  | 40, true => some (true, Dir.L, some 40)
  | 41, false => some (false, Dir.R, some 37)
  | 41, true => some (true, Dir.R, some 55)
  | 42, false => some (false, Dir.R, some 56)
  | 42, true => some (false, Dir.L, some 48)
  | 43, false => some (false, Dir.L, some 57)
  | 43, true => some (true, Dir.R, some 29)
  | 44, false => some (false, Dir.L, none)
  | 44, true => some (false, Dir.L, some 28)
  | 45, false => some (false, Dir.R, some 58)
  | 45, true => some (true, Dir.R, some 45)
  | 46, false => some (true, Dir.R, some 46)
  | 46, true => some (true, Dir.L, some 59)
  | 47, false => some (false, Dir.R, some 60)
  | 47, true => some (false, Dir.R, some 61)
  | 48, false => some (false, Dir.L, some 6)
  | 48, true => some (true, Dir.L, some 48)
  | 49, false => some (false, Dir.L, some 62)
  | 49, true => some (false, Dir.R, some 60)
  | 50, false => some (true, Dir.R, some 2)
  | 50, true => some (true, Dir.R, some 38)
  | 51, false => some (false, Dir.L, some 63)
  | 51, true => some (true, Dir.R, some 37)
  | 52, false => some (false, Dir.R, some 64)
  | 52, true => some (true, Dir.R, some 52)
  | 53, false => some (true, Dir.L, some 65)
  | 53, true => some (true, Dir.L, some 53)
  | 54, false => some (false, Dir.L, some 31)
  | 54, true => some (true, Dir.L, some 54)
  | 55, false => some (false, Dir.R, some 66)
  | 55, true => some (true, Dir.R, some 55)
  | 56, false => some (false, Dir.R, some 0)
  | 56, true => some (true, Dir.L, some 56)
  | 57, false => some (false, Dir.L, some 67)
  | 57, true => some (true, Dir.L, some 22)
  | 58, false => some (true, Dir.L, some 68)
  | 58, true => some (false, Dir.R, some 8)
  | 59, false => some (false, Dir.L, some 69)
  | 59, true => some (true, Dir.L, some 59)
  | 60, false => some (false, Dir.R, some 70)
  | 60, true => some (true, Dir.R, some 60)
  | 61, false => some (false, Dir.R, some 55)
  | 61, true => some (true, Dir.R, some 61)
  | 62, false => some (true, Dir.L, some 33)
  | 62, true => some (true, Dir.L, some 62)
  | 63, false => some (false, Dir.L, some 71)
  | 63, true => some (false, Dir.L, some 71)
  | 64, false => some (false, Dir.R, some 72)
  | 64, true => some (true, Dir.R, some 52)
  | 65, false => some (false, Dir.R, some 73)
  | 65, true => some (true, Dir.L, some 74)
  | 66, false => some (false, Dir.R, some 57)
  | 66, true => some (true, Dir.R, some 55)
  | 67, false => some (true, Dir.R, some 36)
  | 67, true => some (true, Dir.L, some 34)
  | 68, false => some (false, Dir.L, some 75)
  | 68, true => some (true, Dir.L, some 68)
  | 69, false => some (false, Dir.L, some 76)
  | 69, true => some (true, Dir.L, some 68)
  | 70, false => some (false, Dir.L, some 77)
  | 70, true => some (true, Dir.R, some 60)
  | 71, false => some (false, Dir.L, some 44)
  | 71, true => some (false, Dir.L, some 63)
  | 72, false => some (true, Dir.L, some 35)
  | 72, true => some (true, Dir.R, some 72)
  | 73, false => some (false, Dir.R, some 52)
  | 73, true => some (true, Dir.R, some 73)
  | 74, false => some (false, Dir.R, some 78)
  | 74, true => some (true, Dir.R, some 32)
  | 75, false => some (false, Dir.L, some 79)
  | 75, true => some (true, Dir.L, some 68)
  | 76, false => some (false, Dir.R, some 80)
  | 76, true => some (true, Dir.L, some 81)
  | 77, false => some (false, Dir.L, some 77)
  | 77, true => some (false, Dir.L, some 82)
  | 78, false => some (true, Dir.L, some 25)
  | 78, true => some (true, Dir.R, some 78)
  | 79, false => some (false, Dir.R, some 27)
  | 79, true => some (true, Dir.R, some 0)
  | 80, false => some (false, Dir.R, some 80)
  | 80, true => some (false, Dir.R, some 5)
  | 81, false => some (false, Dir.L, some 56)
  | 81, true => some (true, Dir.L, some 81)
  | 82, false => some (false, Dir.R, some 83)
  | 82, true => some (true, Dir.L, some 84)
  | 83, false => some (true, Dir.R, some 83)
  | 83, true => some (false, Dir.R, some 45)
  | 84, false => some (false, Dir.L, some 85)
  | 84, true => some (true, Dir.L, some 84)
  | 85, false => some (true, Dir.L, some 35)
  | 85, true => some (true, Dir.L, some 84)
  | _, _ => none

theorem canonical_1RB : step 0 false = some (true, Dir.R, some 1) := rfl
theorem total_ok : checkTotal step 86 = true := rfl
theorem halts_ok : countHalts step 86 = 1 := rfl
theorem blank_boot_prefix_4000_ok : runBlank step 4000 = some (14, [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, true, true, false, true], true, [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]) := rfl

end BM4_86_x1e600_Cert

#print axioms BM4_86_x1e600_Cert.canonical_1RB
#print axioms BM4_86_x1e600_Cert.total_ok
#print axioms BM4_86_x1e600_Cert.halts_ok
#print axioms BM4_86_x1e600_Cert.blank_boot_prefix_4000_ok
