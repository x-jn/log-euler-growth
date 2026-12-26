/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Mixture
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Laplace laws in the squared angular frequency q. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace LogEuler.Plane

/-- Laplace representation only on the open positive ray. A measure may have
infinite total mass, a feature needed at the low frequencies of fractional powers. -/
def LaplaceLaw (μ : Measure ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ q : ℝ, 0 < q →
    Integrable (fun h : ℝ => exp (-(h*q))) μ ∧
      (∫ h, exp (-(h*q)) ∂μ) = F q

def HeatLaw (m : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  (∀ᵐ h ∂μ, 0 < h) ∧ LaplaceLaw μ (fun q => m (√q) / q)

/-- The Laplace transform corresponding to differentiation in q. -/
def derivativeLaw (p : ℝ) (q : ℝ) : ℝ := p * q^(p-1)

def subordinated (F : ℝ → ℝ) (q : ℝ) : ℝ :=
  F (log (1+q)) / (1+q)

def heatMass (μ : Measure ℝ) : ℝ := ∫ h, 2 / √h ∂μ

def heatKernel (μ : Measure ℝ) (z : Point) : Point :=
  ∫ h, (exp (-sq z / (4*h)) / (8*π*h^2)) • (z.2,-z.1) ∂μ

end LogEuler.Plane
