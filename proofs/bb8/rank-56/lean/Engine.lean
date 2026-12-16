-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Windows

namespace BB.Engine
open Eight

/-- The cursor is a cut. The flag selects its right or left neighbor as the head.
The left stack has its nearest cell first. -/
structure Edge where
  q : Q
  right : Bool
  ls : W
  rs : W
  deriving DecidableEq

def edge (q : Q) (right : Bool) (l r : W) : Edge :=
  ⟨q, right, l.reverse, r⟩

def readAt (q : Q) (right b : Bool) (l r : W) : Edge :=
  if right then ⟨q, true, l, b :: r⟩ else ⟨q, false, b :: l, r⟩

def written (a : Action) (l r : W) : Edge :=
  if a.right then ⟨a.dest, true, a.bit :: l, r⟩ else ⟨a.dest, false, l, a.bit :: r⟩

inductive Path : Edge → Edge → Prop where
  | refl (c) : Path c c
  | trans : Path s t → Path t u → Path s u
  | move (q : Q) (d b : Bool) (l r : W) (a : Action) (h : m3 q b = some a) :
      Path (readAt q d b l r) (written a l r)

def tick (c : Edge) : Option Edge :=
  match c with
  | ⟨q, true, l, b :: r⟩ | ⟨q, false, b :: l, r⟩ =>
    (m3 q b).map fun a => written a l r
  | _ => none

private theorem tickPath {c d : Edge} (h : tick c = some d) : Path c d := by
  rcases c with ⟨q, f, l, r⟩
  cases f
  · cases l with
    | nil => contradiction
    | cons b l =>
      cases ha : m3 q b with
      | none => simp [tick, ha] at h
      | some a =>
        simp [tick, ha] at h
        exact h ▸ Path.move q false b l r a ha
  · cases r with
    | nil => contradiction
    | cons b r =>
      cases ha : m3 q b with
      | none => simp [tick, ha] at h
      | some a =>
        simp [tick, ha] at h
        exact h ▸ Path.move q true b l r a ha

def run : Nat → Edge → Option Edge
  | 0, c => some c
  | n+1, c => (tick c).bind (run n)

theorem literal {s t : Edge} (n : Nat) (h : run n s = some t) : Path s t := by
  induction n generalizing s with
  | zero => cases h; exact .refl _
  | succ n ih =>
    cases ht : tick s with
    | none => simp [run, ht] at h
    | some u => exact .trans (tickPath ht) (ih (by simpa [run, ht] using h))

private def extend (l r : W) (c : Edge) : Edge :=
  ⟨c.q, c.right, c.ls ++ l, c.rs ++ r⟩

private theorem extendPath (p x : W) (h : Path s t) :
    Path (extend p x s) (extend p x t) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | move q d b l r a h =>
    have hs : extend p x (readAt q d b l r) = readAt q d b (l ++ p) (r ++ x) := by
      cases d <;> rfl
    have ht : extend p x (written a l r) = written a (l ++ p) (r ++ x) := by
      cases a with | mk b' d' q' => cases d' <;> rfl
    rw [hs, ht]
    exact .move _ _ _ _ _ _ h

/-- Add unchanged material on either side, in reading order. -/
theorem frame (p x : W) (h : Path (edge q d l r) (edge q' d' l' r')) :
    Path (edge q d (p ++ l) (r ++ x)) (edge q' d' (p ++ l') (r' ++ x)) := by
  simpa only [extend, edge, List.reverse_append] using extendPath p.reverse x h

/-- Repeat a complete rightward passage. The head starts and ends at a cut. -/
theorem sweepR (q : Q) (u v : W) (pass : Path (edge q true [] u) (edge q true v [])) (n : Nat) :
    Path (edge q true [] (pow u n)) (edge q true (pow v n) []) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact .trans (by simpa using frame [] u ih)
                 (by simpa using frame (pow v n) [] pass)

/-- Repeat a complete leftward passage. Both tape words are in reading order. -/
theorem sweepL (q : Q) (u v : W) (pass : Path (edge q false u []) (edge q false [] v)) (n : Nat) :
    Path (edge q false (pow u n) []) (edge q false [] (pow v n)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact .trans (by simpa using frame (pow u n) [] pass)
                 (by simpa using frame [] v ih)

/-- A left-facing cursor at the very left edge cannot take a step. Deferring
its interpretation permits local traces to stop immediately after crossing. -/
def view : Edge → Option Site
  | ⟨q, true, l, r⟩ => some ⟨q, l.reverse, r⟩
  | ⟨q, false, a :: l, r⟩ => some ⟨q, l.reverse, a :: r⟩
  | ⟨_, false, [], _⟩ => none

private theorem sound (h : Path s t) :
    ∀ {v : Site}, view t = some v → ∃ u, view s = some u ∧ Seg u v := by
  induction h with
  | refl =>
    intro v hv
    exact ⟨_, hv, .refl _⟩
  | trans _ _ ih₁ ih₂ =>
    intro v hv
    obtain ⟨w, hw, h₂⟩ := ih₂ hv
    obtain ⟨u, hu, h₁⟩ := ih₁ hw
    exact ⟨u, hu, .trans h₁ h₂⟩
  | move q d b l r a ha =>
    intro v hv
    refine ⟨⟨q, l.reverse, b :: r⟩, by cases d <;> rfl, ?_⟩
    rcases a with ⟨w, dir, q'⟩
    cases dir
    · cases l with
      | nil => contradiction
      | cons x xs =>
        cases hv
        simpa only [List.reverse_cons] using
          (Reach.left (bl := false) (br := false) q q' b w x xs.reverse r ha)
    · cases hv
      simpa only [List.reverse_cons] using
        (Reach.right (bl := false) (br := false) q q' b w l.reverse r ha)

theorem toSeg (h : Path (edge q true l r) (edge q' true l' r')) :
    Seg ⟨q, l, r⟩ ⟨q', l', r'⟩ := by
  obtain ⟨_, hs, hh⟩ := sound h (v := ⟨q', l', r'⟩) (by simp [edge, view])
  simp [edge, view] at hs
  subst_vars
  exact hh

/-- Move a common first cell through a repeated word. The remaining cells
rotate by one. This aligns a discovered strip with the statement's powers. -/
theorem rotate (a : Bool) (u : W) (n : Nat) :
    pow (a :: u) n ++ [a] = a :: pow (u ++ [a]) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [pow_succ, List.append_assoc, List.cons_append, List.nil_append] using
      congrArg (fun w : W => w ++ u ++ [a]) ih

theorem rotateAppend (a : Bool) (u s : W) (n : Nat) :
    pow (a :: u) n ++ (a :: s) = a :: (pow (u ++ [a]) n ++ s) := by
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    congrArg (fun w : W => w ++ s) (rotate a u n)

end BB.Engine
