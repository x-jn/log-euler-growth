/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Problem

/-! The positive heat mixture for the exact single logarithm. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace LogEuler.Plane

def sq (k : Point) : ℝ := k.1 ^ 2 + k.2 ^ 2

def mixDomain : Set Point := Ioo (0:ℝ) 1 ×ˢ Ioi (0:ℝ)

def heatMultiplier (h : ℝ) (k : Point) : ℝ := exp (-h * sq k)

/-- The Fourier weight for minus the horizontal derivative of velocity component one,
before multiplication by the real transform at the origin. -/
def mixedFreq (k : Point) : ℝ :=
  -(k.1 * k.2) * potential single (√(sq k))

/-- The physical mixed derivative of the planar heat kernel. -/
def mixedHeat (h : ℝ) (z : Point) : ℝ :=
  (z.1 * z.2) / (16 * π * h ^ 3) * exp (-(sq z) / (4 * h))

/-- Integrability of all polynomial moments of both parts of the Fourier transform. -/
def Moments (f : Field) : Prop :=
  ∀ n : ℕ, Integrable (fun k : Point => (1 + ‖k‖) ^ n * ‖transform f k‖)

def compression (f : Field) : ℝ :=
  ((2 * π) ^ 2)⁻¹ * ∫ k : Point, mixedFreq k * (transform f k).1

end LogEuler.Plane
