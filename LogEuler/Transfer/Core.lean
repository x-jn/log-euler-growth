/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Dipole.InvariantFlow
public import LogEuler.Deficit

/-! A finite collection of moving sides above the horizontal symmetry axis. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

open Saddle

/-- Positive side of every test function, above the horizontal axis. -/
def interiorAt {n : ℕ} (F : Fin n → ℝ × Point → ℝ) (t : ℝ) : Set Point :=
  {x | 0 < x.2 ∧ ∀ i, 0 < F i (t,x)}

/-- Allow zero values on moving sides at the starting time. -/
def regionAt {n : ℕ} (F : Fin n → ℝ × Point → ℝ) (t : ℝ) : Set Point :=
  {x | 0 < x.2 ∧ ∀ i, 0 ≤ F i (t,x)}

/-- The test is imposed only on a face, including its intersections with
other faces. The normal derivative includes the time motion of the face. -/
def Outflow {n : ℕ} (F : Fin n → ℝ × Point → ℝ) (u : Wind) (a b : ℝ) : Prop :=
  (∀ i, ContinuousOn (F i) (Icc a b ×ˢ univ)) ∧
  ∀ t ∈ Ioo a b, ∀ x ∈ regionAt F t, ∀ i, F i (t,x) = 0 →
    ∃ L : (ℝ × Point) →L[ℝ] ℝ, HasFDerivAt (F i) L (t,x) ∧ L (1,u t x) < 0

/-- The area of each Borel set of scalar values can only decrease on such
a region. No choice of trajectory map enters this assertion. -/
def Retention (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {θ : History} {u : Wind} {T a b : ℝ},
    Closed m f T θ u → OddOdd f → 0 ≤ a → a ≤ b → b ≤ T →
    ∀ {n : ℕ} (F : Fin n → ℝ × Point → ℝ), Outflow F u a b →
    ∀ D : Set ℝ, MeasurableSet D →
      volume (interiorAt F b ∩ θ b ⁻¹' D) ≤ volume (regionAt F a ∩ θ a ⁻¹' D)

end LogEuler.Plane.Transfer

