/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import Challenge.Delivery

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler
namespace Plane
namespace Transfer
open Saddle

/-- A unit square and a nearby horizontal pair of exact values zero and one. -/
def Active (g : Field) (j : ℕ) (h : ℝ) : Prop :=
  (∀ x ∈ square j, g x = 1) ∧
  ∃ x z y : ℝ, y ∈ Ioo (width j) (2*width j) ∧
    x ∈ Icc 0 (width j) ∧ z ∈ Icc 0 (width j) ∧ x < z ∧ z-x ≤ h ∧
    g (x,y) = 0 ∧ g (z,y) = 1

/-- A smooth datum vanishing on a vertical strip and equal to one on the given rectangle. -/
def Edge (g : Field) (a w : ℝ) : Prop :=
  Rapid g ∧ HasCompactSupport g ∧ Function.support g ⊆ Icc (-2) 2 ×ˢ Icc (-2) 2 ∧
  OddOdd g ∧ agrees g ∧ (∀ z, |g z| ≤ 1) ∧
  (∀ x y : ℝ, |x| ≤ a → g (x,y) = 0) ∧
  ∀ x y : ℝ, a+w ≤ x → x ≤ 1 → w ≤ y → y ≤ 1 → g (x,y) = 1

end Transfer
end Plane
end LogEuler
