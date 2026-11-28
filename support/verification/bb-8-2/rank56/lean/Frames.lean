-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Windows
namespace BB
def pre (p : W) (s : Site) : Site := ⟨s.q,p++s.l,s.r⟩
def post (s : Site) (x : W) : Site := ⟨s.q,s.l,s.r++x⟩
theorem frameL (p : W) (h : Reach false br s t) : Reach false br (pre p s) (pre p t) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | right q q' b w l r act => simpa [pre,List.append_assoc] using
      (Reach.right (bl:=false) (br:=br) q q' b w (p++l) r act)
  | left q q' b w a l r act => simpa [pre,List.append_assoc] using
      (Reach.left (bl:=false) (br:=br) q q' b w a (p++l) r act)
  | padL h => contradiction
  | unpadL h => contradiction
  | padR h q l r => exact .padR h q (p++l) r
  | unpadR h q l r => exact .unpadR h q (p++l) r

theorem frameR (x : W) (h : Reach bl false s t) : Reach bl false (post s x) (post t x) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | right q q' b w l r act => exact .right q q' b w l (r++x) act
  | left q q' b w a l r act => exact .left q q' b w a l (r++x) act
  | padL h q l r => exact .padL h q l (r++x)
  | unpadL h q l r => exact .unpadL h q l (r++x)
  | padR h => contradiction
  | unpadR h => contradiction

theorem weaken (hl : bl = true → bl' = true) (hr : br = true → br' = true)
    (h : Reach bl br s t) : Reach bl' br' s t := by
  induction h with
  | refl => exact .refl _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | right q q' b w l r act => exact .right q q' b w l r act
  | left q q' b w a l r act => exact .left q q' b w a l r act
  | padL h q l r => exact .padL (hl h) q l r
  | unpadL h q l r => exact .unpadL (hl h) q l r
  | padR h q l r => exact .padR (hr h) q l r
  | unpadR h q l r => exact .unpadR (hr h) q l r
theorem segTail (h : Seg s t) : Tail s t := weaken id (fun _ => rfl) h
theorem tailWhole (h : Tail s t) : Whole s t := weaken (fun _ => rfl) id h
theorem segWhole (h : Seg s t) : Whole s t := tailWhole (segTail h)
theorem frame (p x : W) (h : Seg s t) : Seg (pre p (post s x)) (pre p (post t x)) :=
  frameL p (frameR x h)
end BB
