/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Block
public import LogEuler.Growth

/-! A smooth, steep transition bordering a vacant vertical strip. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

/-- At scale j, a full square at the right of a genuine 0 to 1 transition. -/
def Active (g : Field) (j : ℕ) (h : ℝ) : Prop :=
  (∀ x ∈ square j, g x = 1) ∧
  ∃ x z y : ℝ, y ∈ Ioo (width j) (((2:ℕ):ℝ)*width j) ∧
    x ∈ Icc 0 (width j) ∧ z ∈ Icc 0 (width j) ∧ x < z ∧ z-x ≤ h ∧
    g (x,y) = 0 ∧ g (z,y) = 1

/-- The inner horizontal cutoff is translated to x=a. The transition
has width w. This definition specifies the data on the positive core. -/
def Edge (g : Field) (a w : ℝ) : Prop :=
  Rapid g ∧ HasCompactSupport g ∧ Function.support g ⊆ Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ) ×ˢ Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ) ∧
  OddOdd g ∧ agrees g ∧ (∀ z, |g z| ≤ 1) ∧
  (∀ x y : ℝ, |x| ≤ a → g (x,y) = 0) ∧
  ∀ x y : ℝ, a+w ≤ x → x ≤ 1 → w ≤ y → y ≤ 1 → g (x,y) = 1

end LogEuler.Plane.Transfer
