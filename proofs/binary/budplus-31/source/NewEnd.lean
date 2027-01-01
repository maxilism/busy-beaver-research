-- maxilism | CC BY 4.0
import FixedTail
namespace Bud
open SafeL SafeL.HotB Deep.Seed
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 20000000

private def tiles (a : Band) : Nat → Band
  | 0 => []
  | n+1 => a ++ tiles a n

private theorem tileLast (a : Band) (n : Nat) : tiles a (n+1) = tiles a n ++ a := by
  induction n with
  | zero => simp [tiles]
  | succ n ih =>
    change a ++ tiles a (n+1) = (a ++ tiles a n) ++ a
    rw [ih,List.append_assoc]

private theorem pairs (f : Band → Band → Cfg) (a b : Band)
    (step2 : ∀ l r, Reach physical 2 (f l (a ++ r)) (f (b ++ l) r))
    (n : Nat) (l r : Band) :
    Reach physical (2*n) (f l (tiles a n ++ r)) (f (tiles b n ++ l) r) := by
  induction n generalizing l with
  | zero => exact fun x => ⟨x,.refl _⟩
  | succ n ih =>
    rw [tiles, List.append_assoc, tileLast b, List.append_assoc,
        show 2*(n+1) = 2+2*n by omega]
    exact (step2 l _).join (ih (b ++ l))

private theorem oTiles (n : Nat) : enc (List.replicate n .o) = tiles [1,1] n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,enc,ih]; rfl

private theorem mTiles (n : Nat) : enc (List.replicate n .m) = tiles [1,0] n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,enc,ih]; rfl

private def packed : List Nat → Band
  | [] => []
  | a::u => packed u ++ (tiles [1,0] a ++ [0,1,1])

private def width (u : List Nat) := 3*u.length + 2*Score.sum u

private theorem fwd (u : List Nat) (l r : Band) :
    Reach physical (width u)
      (R 9 l (enc (fields u) ++ r))
      (R 9 (packed u ++ l) r) := by
  induction u generalizing l with
  | nil => exact fun x => ⟨x,.refl _⟩
  | cons a u ih =>
    have h : ∀ x y, Reach physical 3 (R 9 x (S ++ y)) (R 9 ([0,1,1] ++ x) y) :=
      fun _ _ => verified rfl
    have p := pairs (R 9) [1,1] [1,0] (fun _ _ => verified rfl) a
    have e : width (a::u) = 3+2*a+width u := by
      simp only [width, List.length_cons, Score.sum]; omega
    rw [e,fields,enc_append,field,enc,oTiles,packed]
    simp only [List.append_assoc,plain]
    exact ((h _ _).join (p _ _)).join (ih _)

private theorem back (u : List Nat) (l r : Band) :
    Reach physical (width u)
      (L 25 (packed u ++ l) r)
      (L 25 l (enc (fields u) ++ r)) := by
  induction u generalizing l with
  | nil => exact fun x => ⟨x,.refl _⟩
  | cons a u ih =>
    have h : ∀ x y, Reach physical 3 (L 25 ([0,1,1] ++ x) y) (L 25 x (S ++ y)) :=
      fun _ _ => verified rfl
    have p := pairs (fun x y => L 25 y x) [1,0] [1,1] (fun _ _ => verified rfl) a
    have e : width (a::u) = width u+2*a+3 := by
      simp only [width, List.length_cons, Score.sum]; omega
    rw [e,fields,enc_append,field,enc,oTiles,packed]
    simp only [List.append_assoc,plain]
    exact ((ih _).join (p _ _)).join (h _ _)

private theorem tileCount (n : Nat) : Score.nz (tiles [1,0] n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tiles,Score.nz_append,ih]; exact Nat.add_comm _ _

private theorem packedCount (u : List Nat) :
    Score.nz (packed u) = Score.sum u + 2*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [packed, Score.nz_append, Score.nz_append, tileCount, ih, Score.sum, List.length_cons,
       show Score.nz [0,1,1] = 2 by rfl]
    omega
-- Direct simulation covers the finite intervals.
-- The intervening sweeps use inductions over all fields and trailer pairs.
private theorem phases (v : List Nat) (n : Nat) (hn : 1 ≤ n) :
    ∃ l r, Reach physical (2908 + 3*width v + 18*n)
      (R 17 [] ([0,0,1,0,1,1,0,1,0,1,1] ++ (enc (fields v) ++ ([0,1,0,1,1,0,0,1,0,1,0,1,0,1,0] ++ (tiles [1,0] n ++ [1,0,1,0,1,0])))))
      (R 31 l r) ∧ Score.nz l + Score.nz r = 53 + Score.sum v + 2*v.length + n := by
  have pRN := pairs (R 13) [1,0] [0,0] (fun _ _ => verified rfl) n
  have pLU := pairs (fun x y => L 20 y x) [0,0] [1,0] (fun _ _ => verified rfl) n
  have pRH := pairs (R 7) [1,0] [1,1] (fun _ _ => verified rfl) n
  have pLW := pairs (fun x y => L 22 y x) [1,1] [1,1] (fun _ _ => verified rfl) n
  have pRY := pairs (R 24) [1,1] [1,0] (fun _ _ => verified rfl) n
  have pLa := pairs (fun x y => L 25 y x) [1,0] [1,1] (fun _ _ => verified rfl) n
  have pRJ := pairs (R 9) [1,1] [1,0] (fun _ _ => verified rfl) n
  have j0 : Reach physical 13
      (R 17 [] ([0,0,1,0,1,1,0,1,0,1,1] ++ (enc (fields v) ++ ([0,1,0,1,1,0,0,1,0,1,0,1,0,1,0] ++ (tiles [1,0] n ++ [1,0,1,0,1,0])))))
      (R 9 [1,0,0,1,1,1,1,1,1,0,1,0] (enc (fields v) ++ ([0,1,0,1,1,0,0,1,0,1,0,1,0,1,0] ++ (tiles [1,0] n ++ [1,0,1,0,1,0])))) :=
    verified rfl
  have j1 : Reach physical (width v)
      (R 9 [1,0,0,1,1,1,1,1,1,0,1,0] (enc (fields v) ++ ([0,1,0,1,1,0,0,1,0,1,0,1,0,1,0] ++ (tiles [1,0] n ++ [1,0,1,0,1,0]))))
      (R 9 (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]) ([0,1,0,1,1,0,0,1,0,1,0,1,0,1,0] ++ (tiles [1,0] n ++ [1,0,1,0,1,0]))) :=
    fwd v [1,0,0,1,1,1,1,1,1,0,1,0] ([0,1,0,1,1,0,0,1,0,1,0,1,0,1,0] ++ (tiles [1,0] n ++ [1,0,1,0,1,0]))
  have j2 : Reach physical 15
      (R 9 (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]) ([0,1,0,1,1,0,0,1,0,1,0,1,0,1,0] ++ (tiles [1,0] n ++ [1,0,1,0,1,0])))
      (R 13 ([0,0,0,0,0,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) (tiles [1,0] n ++ [1,0,1,0,1,0])) :=
    verified rfl
  have j3 : Reach physical (2*n)
      (R 13 ([0,0,0,0,0,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) (tiles [1,0] n ++ [1,0,1,0,1,0]))
      (R 13 (tiles [0,0] n ++ ([0,0,0,0,0,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))) [1,0,1,0,1,0]) :=
    pRN ([0,0,0,0,0,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) [1,0,1,0,1,0]
  have j4 : Reach physical 17
      (R 13 (tiles [0,0] n ++ ([0,0,0,0,0,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))) [1,0,1,0,1,0])
      (L 20 (tiles [0,0] n ++ ([0,0,0,0,0,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))) [1,0,1,0,1,0,1,0]) :=
    verified rfl
  have j5 : Reach physical (2*n)
      (L 20 (tiles [0,0] n ++ ([0,0,0,0,0,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))) [1,0,1,0,1,0,1,0])
      (L 20 ([0,0,0,0,0,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) (tiles [1,0] n ++ [1,0,1,0,1,0,1,0])) :=
    pLU [1,0,1,0,1,0,1,0] ([0,0,0,0,0,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))
  have j6 : Reach physical 21
      (L 20 ([0,0,0,0,0,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) (tiles [1,0] n ++ [1,0,1,0,1,0,1,0]))
      (R 7 ([1,1,1,1,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) (tiles [1,0] n ++ [1,0,1,0,1,0,1,0])) :=
    verified rfl
  have j7 : Reach physical (2*n)
      (R 7 ([1,1,1,1,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) (tiles [1,0] n ++ [1,0,1,0,1,0,1,0]))
      (R 7 (tiles [1,1] n ++ ([1,1,1,1,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))) [1,0,1,0,1,0,1,0]) :=
    pRH ([1,1,1,1,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) [1,0,1,0,1,0,1,0]
  have j8 : Reach physical 19
      (R 7 (tiles [1,1] n ++ ([1,1,1,1,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))) [1,0,1,0,1,0,1,0])
      (L 22 (tiles [1,1] n ++ ([1,1,1,1,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))) [1,1,1,1,1,1,1,1,1,1]) :=
    verified rfl
  have j9 : Reach physical (2*n)
      (L 22 (tiles [1,1] n ++ ([1,1,1,1,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))) [1,1,1,1,1,1,1,1,1,1])
      (L 22 ([1,1,1,1,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) (tiles [1,1] n ++ [1,1,1,1,1,1,1,1,1,1])) :=
    pLW [1,1,1,1,1,1,1,1,1,1] ([1,1,1,1,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))
  have j10 : Reach physical 13
      (L 22 ([1,1,1,1,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) (tiles [1,1] n ++ [1,1,1,1,1,1,1,1,1,1]))
      (R 24 ([1,0,1,0,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) (tiles [1,1] n ++ [1,1,1,1,1,1,1,1,1,1])) :=
    verified rfl
  have j11 : Reach physical (2*n)
      (R 24 ([1,0,1,0,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) (tiles [1,1] n ++ [1,1,1,1,1,1,1,1,1,1]))
      (R 24 (tiles [1,0] n ++ ([1,0,1,0,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))) [1,1,1,1,1,1,1,1,1,1]) :=
    pRY ([1,0,1,0,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) [1,1,1,1,1,1,1,1,1,1]
  have j12 : Reach physical 23
      (R 24 (tiles [1,0] n ++ ([1,0,1,0,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))) [1,1,1,1,1,1,1,1,1,1])
      (L 25 (tiles [1,0] n ++ ([1,0,1,0,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))) [1,1,1,1,1,1,1,1,0,0,1,0]) :=
    verified rfl
  have j13 : Reach physical (2*n)
      (L 25 (tiles [1,0] n ++ ([1,0,1,0,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))) [1,1,1,1,1,1,1,1,0,0,1,0])
      (L 25 ([1,0,1,0,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) (tiles [1,1] n ++ [1,1,1,1,1,1,1,1,0,0,1,0])) :=
    pLa [1,1,1,1,1,1,1,1,0,0,1,0] ([1,0,1,0,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))
  have j14 : Reach physical 31
      (L 25 ([1,0,1,0,1,1,0,1,0,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) (tiles [1,1] n ++ [1,1,1,1,1,1,1,1,0,0,1,0]))
      (R 24 ([1,0,0,0,1,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) (tiles [1,1] n ++ [1,1,1,1,1,1,1,1,0,0,1,0])) :=
    verified rfl
  have j15 : Reach physical (2*n)
      (R 24 ([1,0,0,0,1,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) (tiles [1,1] n ++ [1,1,1,1,1,1,1,1,0,0,1,0]))
      (R 24 (tiles [1,0] n ++ ([1,0,0,0,1,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))) [1,1,1,1,1,1,1,1,0,0,1,0]) :=
    pRY ([1,0,0,0,1,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) [1,1,1,1,1,1,1,1,0,0,1,0]
  have j16 : Reach physical 19
      (R 24 (tiles [1,0] n ++ ([1,0,0,0,1,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))) [1,1,1,1,1,1,1,1,0,0,1,0])
      (L 25 (tiles [1,0] n ++ ([1,0,0,0,1,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))) [1,1,1,1,1,1,0,0,1,0,1,0]) :=
    verified rfl
  have j17 : Reach physical (2*n)
      (L 25 (tiles [1,0] n ++ ([1,0,0,0,1,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))) [1,1,1,1,1,1,0,0,1,0,1,0])
      (L 25 ([1,0,0,0,1,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) (tiles [1,1] n ++ [1,1,1,1,1,1,0,0,1,0,1,0])) :=
    pLa [1,1,1,1,1,1,0,0,1,0,1,0] ([1,0,0,0,1,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]))
  have j18 : Reach physical 45
      (L 25 ([1,0,0,0,1,0,0,1,1,1,1,0,0,1,1] ++ (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0])) (tiles [1,1] n ++ [1,1,1,1,1,1,0,0,1,0,1,0]))
      (L 25 (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]) ([1,1,1,0,1,0,0,1,0,1,1,1,1,1,0] ++ (tiles [1,1] n ++ [1,1,1,1,1,1,0,0,1,0,1,0]))) :=
    verified rfl
  have j19 : Reach physical (width v)
      (L 25 (packed v ++ [1,0,0,1,1,1,1,1,1,0,1,0]) ([1,1,1,0,1,0,0,1,0,1,1,1,1,1,0] ++ (tiles [1,1] n ++ [1,1,1,1,1,1,0,0,1,0,1,0])))
      (L 25 [1,0,0,1,1,1,1,1,1,0,1,0] (enc (fields v) ++ ([1,1,1,0,1,0,0,1,0,1,1,1,1,1,0] ++ (tiles [1,1] n ++ [1,1,1,1,1,1,0,0,1,0,1,0])))) :=
    back v [1,0,0,1,1,1,1,1,1,0,1,0] ([1,1,1,0,1,0,0,1,0,1,1,1,1,1,0] ++ (tiles [1,1] n ++ [1,1,1,1,1,1,0,0,1,0,1,0]))
  have j20 : Reach physical 43
      (L 25 [1,0,0,1,1,1,1,1,1,0,1,0] (enc (fields v) ++ ([1,1,1,0,1,0,0,1,0,1,1,1,1,1,0] ++ (tiles [1,1] n ++ [1,1,1,1,1,1,0,0,1,0,1,0]))))
      (R 9 [1,0,0,1,1,0,0,1,1,1,1,0,1,0] (enc (fields v) ++ ([1,1,1,0,1,0,0,1,0,1,1,1,1,1,0] ++ (tiles [1,1] n ++ [1,1,1,1,1,1,0,0,1,0,1,0])))) :=
    verified rfl
  have j21 : Reach physical (width v)
      (R 9 [1,0,0,1,1,0,0,1,1,1,1,0,1,0] (enc (fields v) ++ ([1,1,1,0,1,0,0,1,0,1,1,1,1,1,0] ++ (tiles [1,1] n ++ [1,1,1,1,1,1,0,0,1,0,1,0]))))
      (R 9 (packed v ++ [1,0,0,1,1,0,0,1,1,1,1,0,1,0]) ([1,1,1,0,1,0,0,1,0,1,1,1,1,1,0] ++ (tiles [1,1] n ++ [1,1,1,1,1,1,0,0,1,0,1,0]))) :=
    fwd v [1,0,0,1,1,0,0,1,1,1,1,0,1,0] ([1,1,1,0,1,0,0,1,0,1,1,1,1,1,0] ++ (tiles [1,1] n ++ [1,1,1,1,1,1,0,0,1,0,1,0]))
  have j22 : Reach physical 15
      (R 9 (packed v ++ [1,0,0,1,1,0,0,1,1,1,1,0,1,0]) ([1,1,1,0,1,0,0,1,0,1,1,1,1,1,0] ++ (tiles [1,1] n ++ [1,1,1,1,1,1,0,0,1,0,1,0])))
      (R 9 ([0,0,1,0,1,0,0,1,1,0,0,0,0,1,0] ++ (packed v ++ [1,0,0,1,1,0,0,1,1,1,1,0,1,0])) (tiles [1,1] n ++ [1,1,1,1,1,1,0,0,1,0,1,0])) :=
    verified rfl
  have j23 : Reach physical (2*n)
      (R 9 ([0,0,1,0,1,0,0,1,1,0,0,0,0,1,0] ++ (packed v ++ [1,0,0,1,1,0,0,1,1,1,1,0,1,0])) (tiles [1,1] n ++ [1,1,1,1,1,1,0,0,1,0,1,0]))
      (R 9 (tiles [1,0] n ++ ([0,0,1,0,1,0,0,1,1,0,0,0,0,1,0] ++ (packed v ++ [1,0,0,1,1,0,0,1,1,1,1,0,1,0]))) [1,1,1,1,1,1,0,0,1,0,1,0]) :=
    pRJ ([0,0,1,0,1,0,0,1,1,0,0,0,0,1,0] ++ (packed v ++ [1,0,0,1,1,0,0,1,1,1,1,0,1,0])) [1,1,1,1,1,1,0,0,1,0,1,0]
  cases n with
  | zero => omega
  | succ z =>
    let n := z + 1
    have j24 : Reach physical 2634
      (R 9 (tiles [1,0] n ++ ([0,0,1,0,1,0,0,1,1,0,0,0,0,1,0] ++ (packed v ++ [1,0,0,1,1,0,0,1,1,1,1,0,1,0]))) [1,1,1,1,1,1,0,0,1,0,1,0])
      (R 31 ([1,0,1,0,1,1,1,0,0,0,0,1,0,0,0,0,0,1,1,0,0,1,0,1,0,1,0,0,1,0,1,1,1,0,1,0,1,0,1,0,0,1,1,1,1,1,1,0,1,0,1,1] ++ (tiles [1,0] z ++ ([0,0,1,0,1,0,0,1,1,0,0,0,0,1,0] ++ (packed v ++ [1,0,0,1,1,0,0,1,1,1,1,0,1,0])))) [1,0,1,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0]) :=
      tailStep (tiles [1,0] z ++ ([0,0,1,0,1,0,0,1,1,0,0,0,0,1,0] ++ (packed v ++ [1,0,0,1,1,0,0,1,1,1,1,0,1,0])))
    refine ⟨([1,0,1,0,1,1,1,0,0,0,0,1,0,0,0,0,0,1,1,0,0,1,0,1,0,1,0,0,1,0,1,1,1,0,1,0,1,0,1,0,0,1,1,1,1,1,1,0,1,0,1,1] ++ (tiles [1,0] z ++ ([0,0,1,0,1,0,0,1,1,0,0,0,0,1,0] ++ (packed v ++ [1,0,0,1,1,0,0,1,1,1,1,0,1,0])))), [1,0,1,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0], ?_, ?_⟩
    · rw [show 2908 + 3*width v + 18*n = 13+(width v)+15+(2*n)+17+(2*n)+21+(2*n)+19+(2*n)+13+(2*n)+23+(2*n)+31+(2*n)+19+(2*n)+45+(width v)+43+(width v)+15+(2*n)+2634 by omega]
      exact ((((((((((((((((((((((((j0.join j1).join j2).join j3).join j4).join j5).join j6).join j7).join j8).join j9).join j10).join j11).join j12).join j13).join j14).join j15).join j16).join j17).join j18).join j19).join j20).join j21).join j22).join j23).join j24)
    · simp only [Score.nz_append, packedCount, tileCount]
      simp [Score.nz,n]
      omega

private theorem splitM (n : Nat) :
    tiles [1,0] (n+7) = [1,0,1,0,1,0,1,0] ++ (tiles [1,0] n ++ [1,0,1,0,1,0]) := by
  change [1,0,1,0,1,0,1,0] ++ tiles [1,0] (n+3) = _
  rw [tileLast, tileLast, tileLast, List.append_assoc, List.append_assoc]
  rfl

theorem terminal (u : List Nat) (hu : ∃ v : List Nat, u = 1::1::v)
    (hn : 7 ≤ u.length) :
    ∃ l r, Reach physical (6*Score.sum u + 27*u.length + 2770)
      (L 17 [0] (enc (fields (u ++ [1])) ++ B ++ enc (List.replicate (u.length+1) .m)))
      (R 31 l r) ∧ Score.nz l + Score.nz r = Score.sum u + 3*u.length + 41 := by
  obtain ⟨v,rfl⟩ := hu
  let n := v.length - 4
  obtain ⟨l,r,h,p⟩ := phases v n (by simp only [List.length_cons] at hn; dsimp [n]; omega)
  simp only [List.length_cons] at hn
  refine ⟨l,r,?_,?_⟩
  · have z : (1::1::v).length + 1 = n+7 := by
      simp only [List.length_cons,n]
      omega
    rw [z,mTiles,splitM,fields_append,enc_append,fields,fields,enc_append,enc_append]
    simp only [List.append_assoc]
    have time : 6*Score.sum (1::1::v) + 27*(1::1::v).length + 2770 =
        2908 + 3*width v + 18*n := by
      simp only [Score.sum,List.length_cons,width,n]
      omega
    rw [time]
    exact h
  · simp only [Score.sum,List.length_cons]
    dsimp only [n] at p
    omega

#print axioms terminal
end Bud
