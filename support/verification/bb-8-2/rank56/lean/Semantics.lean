-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Windows

namespace BB
open Eight

/-- Canonicalize a stack in head-outward order by dropping its far-end zeros. -/
def trim : W → W
  | [] => []
  | b :: bs => pushCell b (trim bs)

/-- Interpret a whole site with the head at absolute position `p`. -/
def encode (s : Site) (p : Int) : Cfg :=
  ⟨s.q, p, trim s.l.reverse, s.r.headD false, trim (s.r.drop 1)⟩

@[simp] theorem trim_append_false (xs : W) : trim (xs ++ [false]) = trim xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [List.cons_append, trim, ih]

@[simp] theorem trim_append_true (xs : W) : trim (xs ++ [true]) = xs ++ [true] := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.cons_append, trim, ih]
    cases b <;> cases xs <;> rfl

@[simp] theorem trim_count_true (xs : W) : (trim xs).count true = xs.count true := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have h : (pushCell b (trim bs)).count true = (b :: trim bs).count true := by
      cases b <;> cases trim bs <;> rfl
    simp only [trim, h, List.count_cons, ih]

private theorem headD_pushCell (b : Bool) (xs : W) :
    (pushCell b xs).headD false = b := by
  cases b <;> cases xs <;> rfl

private theorem drop_one_pushCell (b : Bool) (xs : W) :
    (pushCell b xs).drop 1 = xs := by
  cases b <;> cases xs <;> rfl

private theorem headD_trim (xs : W) : (trim xs).headD false = xs.headD false := by
  cases xs with
  | nil => rfl
  | cons b xs => exact headD_pushCell b (trim xs)

private theorem drop_one_trim (xs : W) : (trim xs).drop 1 = trim (xs.drop 1) := by
  cases xs with
  | nil => rfl
  | cons b xs => exact drop_one_pushCell b (trim xs)

@[simp] theorem encode_padL (q : Q) (l r : W) (p : Int) :
    encode ⟨q, false :: l, r⟩ p = encode ⟨q, l, r⟩ p := by
  simp [encode]

@[simp] theorem encode_padR (q : Q) (l r : W) (p : Int) :
    encode ⟨q, l, r ++ [false]⟩ p = encode ⟨q, l, r⟩ p := by
  cases r <;> simp [encode]

/-- Each physical move takes one step, and each change of blank padding takes zero. -/
theorem realize {s t : Site} (h : Whole s t) (p : Int) :
    ∃ n p', run m3 n (encode s p) = encode t p' := by
  induction h generalizing p with
  | refl => exact ⟨0, p, rfl⟩
  | trans _ _ first second =>
    obtain ⟨n, u, hn⟩ := first p
    obtain ⟨m, v, hm⟩ := second u
    exact ⟨n + m, v, by rw [run_add, hn, hm]⟩
  | right q q' b w l r act =>
    refine ⟨1, p + 1, ?_⟩
    simp [run, encode, step, act, exec, List.reverse_append, trim]
    exact ⟨by simpa using headD_trim r, by simpa using drop_one_trim r⟩
  | left q q' b w a l r act =>
    refine ⟨1, p - 1, ?_⟩
    simp [run, encode, step, act, exec, List.reverse_append, trim]
    exact ⟨by simpa using drop_one_pushCell a (trim l.reverse),
      by simpa using headD_pushCell a (trim l.reverse)⟩
  | padL _ q l r => exact ⟨0, p, (encode_padL q l r p).symm⟩
  | unpadL _ q l r => exact ⟨0, p, encode_padL q l r p⟩
  | padR _ q l r => exact ⟨0, p, (encode_padR q l r p).symm⟩
  | unpadR _ q l r => exact ⟨0, p, encode_padR q l r p⟩

end BB
