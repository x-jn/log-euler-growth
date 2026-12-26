/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace LogEuler

/-- The nonnegative radius variable is used in angular frequency. -/
def single (r : ℝ) : ℝ := Real.log (1 + r ^ 2)

def logPower (δ r : ℝ) : ℝ := single r ^ δ

def doublePower (γ r : ℝ) : ℝ := Real.log (1 + single r) ^ γ

/-- The value at zero is a convention for the velocity, even for Euler. -/
def potential (m : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then 0 else m r / r ^ 2

/-- The real vector multiplying i in the Fourier law. -/
def drift (m : ℝ → ℝ) (k : ℝ × ℝ) : ℝ × ℝ :=
  potential m (Real.sqrt (k.1 ^ 2 + k.2 ^ 2)) • (-k.2, k.1)

end LogEuler
