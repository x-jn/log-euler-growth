/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import Challenge.History

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler
namespace Plane

namespace Feed

/-- Sum of coordinate velocity ratios. -/
def ratio (x v : Point) : ℝ := v.1 / x.1 + v.2 / x.2

/-- Admissible range of the heat time. -/
def Band (x : Point) (G h : ℝ) : Prop :=
  0 < h ∧ min x.1 x.2 ≤ √h ∧ √h ≤ ‖x‖ / exp G ∧ √h ≤ exp (-√(depth x))

/-- A signed tangential difference on a coordinate line. -/
def Pair (g : Field) (x : Point) (η h : ℝ) (p q : Point) : Prop :=
  ∃ z : Point, ‖z‖ ≤ ‖x‖ / 2 ∧ ‖z‖ ≤ 1024 * depth x * √h ∧
    ((x.2 ≤ x.1 ∧ ∃ b ∈ Icc (0:ℝ) x.2, p = (x.1,b) + z ∧ q = (x.1,b+z.2) ∧
      η * |mixedHeat h z| < (g q - g p) * mixedHeat h z) ∨
     (x.1 ≤ x.2 ∧ ∃ a ∈ Icc (0:ℝ) x.1, p = (a,x.2) + z ∧ q = (a+z.1,x.2) ∧
      η * |mixedHeat h z| < (g p - g q) * mixedHeat h z))

/-- The corresponding radii are separated by a factor of at least two. -/
def Separated (S : Finset ℝ) : Prop :=
  ∀ r ∈ S, ∀ h ∈ S, r < h → 2 * √r ≤ √h

end Feed

end Plane
end LogEuler
