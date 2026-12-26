/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Stability.Core
public import LogEuler.Euler.Global
public import LogEuler.All.Angular

/-! Euler scaling limit and velocity norm inflation on smooth planar solutions. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom

/-- Multiplier seen through the spatial dilation of factor L. -/
def normalized (m : ℝ → ℝ) (L : ℝ) : ℝ → ℝ := fun r => m (L*r) / m L

/-- The scalar viewed on length scale 1/L, with its amplitude normalized. -/
def shrink (m : ℝ → ℝ) (L : ℝ) (f : Field) : Field :=
  fun x => f (L • x) / m L

/-- The velocity viewed on length scale 1/L. -/
def reduceV (L : ℝ) (v : Point → Point) : Point → Point :=
  fun x => L⁻¹ • v (L • x)

/-- Global zeroth order comparison for data supported in a common box. -/
def SpeedAt (m : ℝ → ℝ) (R C : ℝ) : Prop :=
  ∀ {f : Field} {u : Point → Point}, Velocity m f u → Rapid f →
    (∀ x, R < ‖x‖ → f x = 0) → ∀ a : ℝ, 0 < a → (∀ z, |f z| ≤ a) →
      ∀ x, ‖u x‖ ≤ C * a

/-- Uniform speed estimate for the normalized symbols. -/
def Speed (m : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
    SpeedAt (normalized m L) R C

/-- Convergence of the constitutive law on a fixed smooth test scalar. -/
def Test (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {u : Point → Point}, Rapid f → Velocity (doublePower 0) f u →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ v, Velocity (normalized m L) f v → ∀ x, ‖v x - u x‖ ≤ ε

/-- Spatial derivatives can be estimated with the same uniformity. -/
def SpeedOneAt (m : ℝ → ℝ) (R C : ℝ) : Prop :=
  ∀ {f : Field} {u : Point → Point}, Velocity m f u → Rapid f →
    (∀ x, R < ‖x‖ → f x = 0) → ∀ a : ℝ, 0 < a →
    (∀ z, |f z| ≤ a) → (∀ z, ‖fderiv ℝ f z‖ ≤ a) →
      ∀ x, ‖u x‖ ≤ C*a ∧ ‖fderiv ℝ u x‖ ≤ C*a

/-- The comparison is uniform on the whole reference interval. -/
def TestSlab (m : ℝ → ℝ) : Prop :=
  ∀ {f T θ u}, HasCompactSupport f → Closed (doublePower 0) f T θ u →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ t ∈ Icc 0 T,
    ∀ v, Velocity (normalized m L) (θ t) v →
      ∀ x, ‖v x - u t x‖ ≤ ε ∧ ‖fderiv ℝ v x - fderiv ℝ (u t) x‖ ≤ ε

/-- The original smooth solution shadows Euler at small scales. Both
solutions are expressed in the Euler spatial coordinates for comparison. -/
def Shadows (m : ℝ → ℝ) : Prop :=
  ∀ {f T θ u}, Closed (doublePower 0) f T θ u → HasCompactSupport f →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∃ (η : History) (v : ℝ → Point → Point),
      Closed m (shrink m L f) T (fun t => shrink m L (η t)) (fun t => reduceV L (v t)) ∧
      ∀ t ∈ Icc 0 T, ∀ x, |η t x - θ t x| ≤ ε ∧ ‖v t x - u t x‖ ≤ ε ∧
        ‖fderiv ℝ (η t) x - fderiv ℝ (θ t) x‖ ≤ ε ∧ ‖fderiv ℝ (v t) x - fderiv ℝ (u t) x‖ ≤ ε

/-- Arbitrarily large velocity gradients in Euler from smooth compact
vorticities, initially with arbitrarily small velocity gradient. -/
def EulerPulse : Prop :=
  ∀ ε B : ℝ, 0 < ε → 0 < B → ∃ f T θ u, Rapid f ∧ OddOdd f ∧
    HasCompactSupport f ∧ (∃ r : ℝ, 0 < r ∧ ∀ x, ‖x‖ ≤ r → f x = 0) ∧
    Closed (doublePower 0) f T θ u ∧ T < ε ∧
    (∀ x, ‖fderiv ℝ (u 0) x‖ ≤ ε) ∧ ∃ x, B < ‖fderiv ℝ (u T) x‖

/-- Smooth norm inflation at zero. The prescribed field, its first two
derivatives in L¹, and the initial C¹ velocity are all small. -/
def Burst (m : ℝ → ℝ) : Prop :=
  ∀ ε B : ℝ, 0 < ε → 0 < B → ∃ f T θ u, Rapid f ∧ OddOdd f ∧
    (∀ x, ε ≤ ‖x‖ → f x = 0) ∧ (∃ r : ℝ, 0 < r ∧ ∀ x, ‖x‖ ≤ r → f x = 0) ∧
    (∀ x, |f x| ≤ ε) ∧ (∀ b : ℕ, b ≤ 2 →
      Integrable (iteratedFDeriv ℝ b f) ∧ (∫ x, ‖iteratedFDeriv ℝ b f x‖) ≤ ε) ∧
    Closed m f T θ u ∧ T < ε ∧
    (∀ x, ‖u 0 x‖ ≤ ε ∧ ‖fderiv ℝ (u 0) x‖ ≤ ε) ∧
    ∃ x, B < ‖fderiv ℝ (u T) x‖

end LogEuler.Plane.Zoom
