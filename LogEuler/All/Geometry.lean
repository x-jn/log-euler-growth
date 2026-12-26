/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Records
public import LogEuler.All.Core

/-! Interfaces for the two independent parts of the multi-scale estimate. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace LogEuler.Plane

/-- Compression in the presence of an integral deficit on the half square. -/
def BlockRate (m : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {f : Field} {u : Point → Point}, Velocity m f u → Rapid f → OddOdd f →
      agrees f → (∀ z, |f z| ≤ 1) → (∫ z, |f z|) ≤ 16 →
      (∫ z in Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2), 1 - f z) ≤ 1 / 2^(4*n+2) →
      2 * (c * (n:ℝ) * m (2^n)) ≤ -(fderiv ℝ u 0 (1,0)).1

/-- One datum for all windows, before comparing its slope to the dyadic scale. -/
def BlockGrowth (m : ℝ → ℝ) : Prop :=
  ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∀ᶠ n : ℕ in atTop,
    ∃ J : ℕ, Fine.outer n ≤ J ∧ ∀ T ∈ Ioc 0 τ,
      GrowthAt m (finePlateau (Fine.outer n) J) T
        (Fine.base n * exp ((c * (n:ℝ) * m (2^n)) * T))

end LogEuler.Plane
