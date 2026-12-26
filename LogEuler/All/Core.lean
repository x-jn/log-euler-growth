/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Higher.Core
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Angular profile and normalization for higher heat orders. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace LogEuler.Plane.Higher

/-- Conditions at positive radii only. -/
def Slowly (m : ℝ → ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → 0 < m r) ∧
  (∀ a b : ℝ, 0 < a → a ≤ b → m a ≤ m b) ∧
  (∀ t : ℝ, 0 < t → Tendsto (fun q : ℝ => m (√(q*t)) / m (√q)) atTop (𝓝 1)) ∧
  (∃ k : ℕ, ∀ q t : ℝ, 0 < q → 0 < t → m (√(q*t)) ≤ (1+t)^k * m (√q)) ∧
  ContinuousOn m (Ioi 0)

/-- Heat-time profile at squared distance four. -/
def radial : ℕ → ℝ → ℝ
  | 0, t => (t^3)⁻¹ * exp (-(1/t))
  | n+1, t => (n:ℝ) * radial n t - t * deriv (radial n) t

def scale (z : Point) : ℝ := 4 / sq z

/-- Physical mixed derivative coefficient at a nonzero displacement. -/
def crossHeat (n : ℕ) (h : ℝ) (z : Point) : ℝ :=
  z.1 * z.2 * scale z ^ 3 / (16 * π) * radial n (h * scale z)

def crossKernel (n : ℕ) (μ : Measure ℝ) (z : Point) : ℝ :=
  ∫ h, crossHeat n h z ∂μ

/-- Weight used for weak convergence of rescaled spectral measures. -/
def weight (n : ℕ) (t : ℝ) : ℝ := t^n / (1+t)^(n+2)

end LogEuler.Plane.Higher
