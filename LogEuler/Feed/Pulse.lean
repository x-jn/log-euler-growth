/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Deliver

/-! Separated heat scales and signed horizontal or vertical contrasts of the scalar. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed


/-- Good scales for a material pressure event. -/
def Band (x : Point) (G h : ℝ) : Prop :=
  0 < h ∧ min x.1 x.2 ≤ √h ∧ √h ≤ ‖x‖ / exp G ∧ √h ≤ exp (-√(depth x))

/-- Product compression after accounting for the speed in the longer direction. -/
def Pulse (f : Field) (x : Point) (A G h : ℝ) : Prop :=
  Band x G h ∧
  A * G / depth x + ((1024:ℕ):ℝ) * A * √h / ‖x‖ ≤ -(h * ratio x (sliceV f h x))

/-- A signed difference in the long direction on the same short-coordinate line. -/
def Pair (g : Field) (x : Point) (η h : ℝ) (p q : Point) : Prop :=
  ∃ z : Point, ‖z‖ ≤ ‖x‖ / ((2:ℕ):ℝ) ∧ ‖z‖ ≤ ((1024:ℕ):ℝ) * depth x * √h ∧
    ((x.2 ≤ x.1 ∧ ∃ b ∈ Icc (0:ℝ) x.2, p = (x.1,b) + z ∧ q = (x.1,b+z.2) ∧
      η * |mixedHeat h z| < (g q - g p) * mixedHeat h z) ∨
     (x.1 ≤ x.2 ∧ ∃ a ∈ Icc (0:ℝ) x.1, p = (a,x.2) + z ∧ q = (a+z.1,x.2) ∧
      η * |mixedHeat h z| < (g p - g q) * mixedHeat h z))

def Separated (S : Finset ℝ) : Prop :=
  ∀ r ∈ S, ∀ h ∈ S, r < h → ((2:ℕ):ℝ) * √r ≤ √h

end LogEuler.Plane.Feed
