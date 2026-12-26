/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Laplace.Estimate

/-!
# Higher powers through heat multipliers with a polynomial factor

The transfer of powers of frequency to the heat kernel retains positivity
on the frequency side. No sign assertion is made for the physical kernel.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real
namespace LogEuler.Plane.Higher

def Law (n : ℕ) (m : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  (∀ᵐ h ∂μ, 0 < h) ∧ ∀ q : ℝ, 0 < q →
    Integrable (fun h : ℝ => (h*q)^n * exp (-(h*q))) μ ∧
      (∫ h, (h*q)^n * exp (-(h*q)) ∂μ) = m (√q) / q

def symbol (n : ℕ) (h : ℝ) (k : Point) : ℝ := (h * sq k)^n * heatMultiplier h k

def profile (n : ℕ) (h : ℝ) (z : Point) : Point :=
  ((2 * π)^2)⁻¹ • ∫ k : Point, symbol n h k • (sin (dot k z) • (k.2,-k.1))

def slice (n : ℕ) (f : Field) (h : ℝ) (x : Point) : Point :=
  ∫ z, f z • profile n h (x-z)

def kernel (n : ℕ) (μ : Measure ℝ) (z : Point) : Point :=
  ∫ h, profile n h z ∂μ

def doubleLevel (p L : ℝ) : ℝ := L * (1 + log L)^p

def Size (F : Point → Point) (h C : ℝ) : Prop :=
  Integrable F ∧ (∫ z, ‖F z‖) ≤ C / √h ∧
  ∀ x y : Point, (∫ z, ‖F (x-z) - F (y-z)‖) ≤ C / h * ‖x-y‖

def nested (h : ℝ) (F : Point → Point) (z : Point) : Point :=
  ∫ a, ∫ b, (-dot (velocityHeat (h/4) a) (velocityHeat (h/4) b)) • F (z-a-b)

end LogEuler.Plane.Higher
