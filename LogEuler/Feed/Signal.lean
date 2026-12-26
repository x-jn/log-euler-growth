/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Late

/-! A measurable test for the particle history of the strain at the origin. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

/-- Scalar points whose depth is limited by the logarithm of their inverse amplitude. -/
def quiet (f : Field) (B D : ℝ) : Field :=
  fun z => if -log ‖z‖ ≤ D * (1 + log (B / |f z|)) ^ 2 then f z else 0

/-- A homogeneous slope cutoff at a given log radius. -/
def ramp (L : ℝ) (x : Point) : ℝ := min 1 (exp L * ‖x‖)

/-- A finite envelope with a common bound after heat integration. -/
def layer (D : ℝ) (j : ℕ) (x : Point) : ℝ :=
  exp (-(j:ℝ)) * ramp (D * ((j:ℝ) + 2)^2) x

/-- Absolute mixed pressure of a selected scalar, with integrability included. -/
def BoundedCharge (g : Field) (C : ℝ) : Prop :=
  (∀ h : ℝ, 0 < h → Integrable (fun z => |g z| * |mixedHeat h z|)) ∧
  let F := fun p : Point => exp (-p.2) * (∫ z, |g z| * |mixedHeat (p.1*p.2) z|)
  IntegrableOn F mixDomain ∧ (∫ p in mixDomain, F p) ≤ C

end LogEuler.Plane.Feed

