/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Pulse

/-! Signed material area on each selected heat scale. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed


def turn (b : Bool) (z : Point) : Point :=
  if b then (-z.1,z.2) else (z.1,-z.2)

def orientation (b : Bool) : ℝ := if b then -1 else 1

/-- This single endpoint makes a positive contribution, as does the pair.
Both orientations are measured in the sign of compression of the shorter side. -/
def wing (g : Field) (w : Point) (b : Bool) (η H R h : ℝ) : Set Point :=
  {z | ‖z‖ ≤ R / ((2:ℕ):ℝ) ∧ ‖z‖ ≤ ((1024:ℕ):ℝ) * H * √h ∧
   η * |mixedHeat h z| < orientation b * g (w + z) * mixedHeat h z ∧
   η * |mixedHeat h z| <
    orientation b * (g (w+z) - g (w + turn b z)) * mixedHeat h z}

/-- Position of the test point on the segment perpendicular to the longer side. -/
def Foot (x w : Point) (b : Bool) : Prop :=
  if b then x.2 ≤ x.1 ∧ w.1 = x.1 ∧ w.2 ∈ Icc (0:ℝ) x.2
  else x.1 ≤ x.2 ∧ w.2 = x.2 ∧ w.1 ∈ Icc (0:ℝ) x.1

/-- The raw displacement set has positive two-dimensional measure. -/
def Broad (g : Field) (x : Point) (A G h : ℝ) : Prop :=
  ∃ (w : Point) (b : Bool), Foot x w b ∧
    ENNReal.ofReal (h * G / (64 * depth x)) ≤
      volume (wing g w b (A * G / (1024 * depth x)) (depth x) ‖x‖ h)

end LogEuler.Plane.Feed
