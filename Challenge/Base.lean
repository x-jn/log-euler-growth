/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Independent statement file. Only the compared conclusions are left open. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler

/-- Logarithm of one plus squared angular frequency. -/
def single (r : ℝ) : ℝ := Real.log (1 + r ^ 2)

/-- A real power of the single logarithm. -/
def logPower (δ r : ℝ) : ℝ := single r ^ δ

/-- A real power of the double logarithm. Exponent zero gives Euler. -/
def doublePower (γ r : ℝ) : ℝ := Real.log (1 + single r) ^ γ

/-- Symbol of the stream function, with the zero mode set to zero. -/
def potential (m : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then 0 else m r / r ^ 2

/-- Imaginary part of the velocity symbol. The rotation is counterclockwise. -/
def drift (m : ℝ → ℝ) (k : ℝ × ℝ) : ℝ × ℝ :=
  potential m (Real.sqrt (k.1 ^ 2 + k.2 ^ 2)) • (-k.2, k.1)

/-- Integral of the multiplier over logarithmic scales, with unit offset. -/
def clock (m : ℝ → ℝ) (L : ℝ) : ℝ := 1 + ∫ s in (0 : ℝ)..L, m (exp s)

namespace Strip

/-- Width of a proposed initial strip. -/
def width (ℓ : ℝ) := exp (-√ℓ)

end Strip
namespace Plane

/-- Cartesian plane. Its product norm for seminorm estimates is the maximum norm. -/
abbrev Point := ℝ × ℝ

/-- Real-valued spatial scalar. -/
abbrev Field := Point → ℝ

/-- Time-dependent scalar, restricted to the indicated interval in each statement. -/
abbrev History := ℝ → Field

/-- Euclidean scalar product. -/
def dot (x y : Point) : ℝ := x.1 * y.1 + x.2 * y.2

/-- Real Schwartz class, with all spatial seminorms bounded. -/
def Rapid (f : Field) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ a b : ℕ, ∃ C : ℝ, ∀ x : Point,
    (1 + ‖x‖) ^ a * ‖iteratedFDeriv ℝ b f x‖ ≤ C

/-- Fourier transform with negative phase, encoded as a pair of real numbers. -/
def transform (f : Field) (k : Point) : Point :=
  (∫ x, f x * Real.cos (dot k x), ∫ x, -(f x * Real.sin (dot k x)))

/-- Real part of the Fourier velocity integrand at x. -/
def wave (m : ℝ → ℝ) (f : Field) (x k : Point) : Point :=
  let z := transform f k
  (-(z.1 * Real.sin (dot k x) + z.2 * Real.cos (dot k x))) • drift m k

/-- The velocity is given by absolutely convergent Fourier integrals. -/
def Velocity (m : ℝ → ℝ) (f : Field) (v : Point → Point) : Prop :=
  Integrable f ∧ (∀ k, Integrable (fun x => f x * Real.cos (dot k x)) ∧
    Integrable (fun x => -(f x * Real.sin (dot k x)))) ∧
  ∀ x, Integrable (wave m f x) ∧ v x = ((2 * Real.pi) ^ 2)⁻¹ • ∫ k, wave m f x k

/-- Smooth solution on [0,T], with uniform scalar Schwartz bounds and one-sided endpoint equations. -/
def Closed (m : ℝ → ℝ) (f : Field) (T : ℝ) (θ : History)
    (u : ℝ → Point → Point) : Prop :=
  0 < T ∧ θ 0 = f ∧
  ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 T ×ˢ univ) ∧
  ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
  (∀ a b : ℕ, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x : Point,
    (1 + ‖x‖) ^ a * ‖iteratedFDeriv ℝ b (θ t) x‖ ≤ C) ∧
  ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (θ t) ∧ Velocity m (θ t) (u t) ∧
    ∀ x, HasDerivWithinAt (fun s => θ s x) (-(fderiv ℝ (θ t) x (u t x))) (Icc 0 T) t

/-- Each Schwartz datum gives one history solving on all positive time intervals. -/
def Regular (m : ℝ → ℝ) : Prop :=
  ∀ f, Rapid f → ∃ θ u, ∀ T : ℝ, 0 < T → Closed m f T θ u

/-- Equality on the common closed interval, including both velocities. -/
def Unique (m : ℝ → ℝ) : Prop :=
  ∀ f T θ u η v, Closed m f T θ u → Closed m f T η v →
    ∀ t ∈ Icc 0 T, θ t = η t ∧ u t = v t

/-- Uniqueness and a positive time of smooth existence for each datum. -/
def Local (m : ℝ → ℝ) : Prop :=
  Unique m ∧ ∀ f, Rapid f → ∃ T θ u, Closed m f T θ u

/-- A uniform gradient bound on [0,T) gives continuation to some E strictly larger than T. -/
def Continues (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}, 0 < T →
    (∀ S ∈ Ioo 0 T, Closed m f S θ u) →
    ∀ {B : ℝ}, (∀ r ∈ Ico 0 T, ∀ x, ‖fderiv ℝ (θ r) x‖ ≤ B) →
    ∃ E > T, ∃ ψ w, Closed m f E ψ w ∧ ∀ r ∈ Ico 0 T, ψ r = θ r ∧ w r = u r

/-- Operator-norm supremum of the spatial derivative. All uses are on Schwartz fields. -/
def slope (g : Field) : ℝ := ⨆ x, ‖fderiv ℝ g x‖

/-- Logarithmic size of the gradient relative to a positive amplitude bound. -/
def level (A : ℝ) (g : Field) : ℝ := 1 + log (max 1 (slope g / A))

/-- Lower lifespan and pointwise necessary rate at any first failure of extension. -/
def TimeScale (m R : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {A T : ℝ}, 0 < A → (∀ x, |f x| ≤ A) → 0 < T →
    (Rapid f → C*A*T < R (level A f) → ∃ θ u, Closed m f T θ u) ∧
    ∀ {θ : History} {u : ℝ → Point → Point}, (∀ S ∈ Ioo 0 T, Closed m f S θ u) →
      (¬ ∃ η v, Closed m f T η v) →
      ∀ t ∈ Ico 0 T, R (level A (θ t)) ≤ C*A*(T-t)

/-- Uniform spatial velocity estimate in terms of amplitude and relative slope. -/
def LipEstimate (m P : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {u : Point → Point}, Velocity m f u →
    Rapid f → ∀ A M : ℝ, 0 < A → 1 ≤ M → (∀ x, |f x| ≤ A) →
      (∀ x, ‖fderiv ℝ f x‖ ≤ A*M) → ∀ x y, ‖u x - u y‖ ≤ C*A*P (1+log M)*‖x-y‖

/-- Single-log integrated growth order. -/
def logScale (p L : ℝ) : ℝ := L^(1+p)

namespace Higher

/-- Double-log integrated growth order. -/
def doubleLevel (p L : ℝ) : ℝ := L * (1 + log L)^p

/-- Positive heat-time measure with a polynomial weight of order n, tested only at positive squared frequency. -/
def Law (n : ℕ) (m : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  (∀ᵐ h ∂μ, 0 < h) ∧ ∀ q : ℝ, 0 < q →
    Integrable (fun h : ℝ => (h*q)^n * exp (-(h*q))) μ ∧
      (∫ h, (h*q)^n * exp (-(h*q)) ∂μ) = m (√q) / q

end Higher

/-- Side length of the j-th dyadic square. -/
def width (j : ℕ) : ℝ := (1 / ((2 : ℕ) : ℝ) : ℝ) ^ (j + 1)

/-- Open rectangle with lower left corner (a,b) and opposite corner (2a,2b). -/
def box (a b : ℝ) : Set Point := Ioo a (((2 : ℕ) : ℝ)*a) ×ˢ Ioo b (((2 : ℕ) : ℝ)*b)

/-- Dyadic square on the positive diagonal. -/
def square (j : ℕ) : Set Point := box (width j) (width j)

/-- Average of the scalar over one dyadic square. -/
def content (f : Field) (j : ℕ) : ℝ := (∫ z in square j, f z) / width j ^ 2

/-- Scalar sign agrees with the product of coordinates off the axes. -/
def agrees (f : Field) : Prop := ∀ z : Point, 0 ≤ z.1 * z.2 * f z

/-- Oddness in each coordinate separately. -/
def OddOdd (f : Field) : Prop :=
  ∀ x y : ℝ, f (-x, y) = -f (x, y) ∧ f (x, -y) = -f (x, y)

/-- Smooth unit-amplitude data in a fixed box, with both reflection symmetries and the quadrant sign. -/
def UnitDatum (f : Field) : Prop :=
  Rapid f ∧ HasCompactSupport f ∧ Function.support f ⊆ Icc (-((2 : ℕ) : ℝ)) ((2 : ℕ) : ℝ) ×ˢ Icc (-((2 : ℕ) : ℝ)) ((2 : ℕ) : ℝ) ∧
    OddOdd f ∧ agrees f ∧ (∀ z, |f z| ≤ 1) ∧ f (1,1) = 1

/-- The slope reaches at least B at a smooth time no later than T, possibly at time zero. -/
def GrowthAt (m : ℝ → ℝ) (f : Field) (T B : ℝ) : Prop :=
  ∃ S ∈ Ioc 0 T, ∃ θ u, Closed m f S θ u ∧ ∃ r ∈ Icc 0 S, B ≤ slope (θ r)

/-- For arbitrarily large initial gradients a single datum produces records on all short intervals. -/
def Amplifies (m P : ℝ → ℝ) : Prop :=
  ∃ c C τ : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < τ ∧ ∀ B : ℝ, ∃ f : Field,
    UnitDatum f ∧ max B (exp 1) < slope f ∧ ∀ T ∈ Ioc 0 τ,
      GrowthAt m f T (slope f / C * exp (c * P (log (slope f)) * T))

/-- A uniform lower time bound for all passages and first attainment with the stated upper time. -/
def Passage (m P : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : ℝ, 1 < a →
    (∀ {f T θ u}, UnitDatum f → exp 1 < slope f → Closed m f T θ u →
      slope f ^ a ≤ slope (θ T) →
      c * ((a-1) * log (slope f)) ≤ T * P (log (slope f)) * P (1+a)) ∧
    ∀ B : ℝ, ∃ f T θ u, UnitDatum f ∧ max B (exp 1) < slope f ∧ Closed m f T θ u ∧
      T * P (log (slope f)) ≤ C * ((a-1) * log (slope f)) ∧
      slope (θ T) = slope f ^ a ∧ ∀ t ∈ Ico 0 T, slope (θ t) < slope f ^ a

/-- Exact mixed strain factor with inverse squared separation q. The value at z = 0 is zero. -/
def angular (m d : ℝ → ℝ) (z : Point) : ℝ :=
  let q := ((4 : ℕ) : ℝ) / (z.1^2 + z.2^2)
  z.1*z.2 * q^2 / (((16 : ℕ) : ℝ)*π) * m (√q) * d q

/-- A bounded radial correction tending to one at high frequency, with an absolutely convergent spatial pairing. -/
def MixedEstimate (m : ℝ → ℝ) : Prop :=
  ∃ d : ℝ → ℝ, Tendsto d atTop (𝓝 1) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → |d q| ≤ C) ∧
    ∀ {f : Field} {u : Point → Point}, Velocity m f u → Rapid f → f 0 = 0 →
      Integrable (fun z => f z * angular m d z) ∧
      -(fderiv ℝ u 0 (1,0)).1 = ∫ z, f z * angular m d z

/-- A smooth step near zero cut off at distance two. -/
def halfProfile (n : ℕ) (t : ℝ) : ℝ :=
  smoothTransition (((2 : ℕ) : ℝ) ^ n * t) * smoothTransition (((2 : ℕ) : ℝ) - t)

/-- Its odd extension. -/
def oddProfile (n : ℕ) (t : ℝ) : ℝ := halfProfile n t - halfProfile n (-t)

/-- A smooth quadrant pattern with transitions of width two to the power minus n. -/
def plateauField (n : ℕ) (z : Point) : ℝ := oddProfile n z.1 * oddProfile n z.2

/-- An amplitude-weighted mixture of two different transition widths. -/
def finePlateau (N J : ℕ) : Field := fun z =>
  let b := ((2 : ℕ) : ℝ)^N / ((2 : ℕ) : ℝ)^J
  (1-b) * plateauField N z + b * plateauField J z

namespace Fine

/-- The coarse transition index. -/
def outer (n : ℕ) : ℕ := 4*n+3

/-- The reference gradient at this index. -/
def base (n : ℕ) : ℝ := ((2 : ℕ) : ℝ)^(outer n)

end Fine

/-- Comparison with a reference solution on a fixed common time interval. -/
def UniformComparison (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point},
    UnitDatum f → Closed m f T θ u →
    ∃ C : ℝ, 0 < C ∧ ∀ {g : Field} {S : ℝ} {η : History} {v : ℝ → Point → Point},
      UnitDatum g → Closed m g S η v → S ≤ T →
      ∀ a : ℝ, 0 < a → (∀ x, |g x - f x| ≤ a) →
      ∀ t ∈ Icc 0 S, ∀ x, |η t x - θ t x| ≤ C * a

/-- A uniform perturbation of bounded initial slope lives through a fixed smooth slab and has close velocity in Lipschitz seminorm. -/
def StableSlab (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point},
    UnitDatum f → Closed m f T θ u →
    ∀ K ε : ℝ, 1 ≤ K → 0 < ε →
      ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧
        ∀ g : Field, UnitDatum g → slope g ≤ K → (∀ x, |g x - f x| ≤ δ) →
        ∃ η v, Closed m g T η v ∧ ∀ t ∈ Icc 0 T,
          slope (η t) ≤ D ∧ (∀ x, |η t x - θ t x| ≤ ε) ∧
          ∀ x y, ‖(v t x - u t x) - (v t y - u t y)‖ ≤ ε * ‖x-y‖

/-- For every smooth coarse slab, sufficiently fine markers stay smooth on it and give a lower bound at every time. -/
def BlockPersistence (m : ℝ → ℝ) : Prop :=
  ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ T ∈ Ioc 0 τ, (∃ θ u, Closed m (plateauField (Fine.outer n)) T θ u) →
    ∀ᶠ J : ℕ in atTop, ∃ η v, Closed m (finePlateau (Fine.outer n) J) T η v ∧
      ∀ t ∈ Icc 0 T, Fine.base n * exp ((c * (n:ℝ) * m (((2 : ℕ) : ℝ)^n)) * t) ≤ slope (η t)

/-- One datum for every time in a fixed slab, including its endpoint. -/
def Sustains (m P : ℝ → ℝ) : Prop :=
  ∃ c C τ : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < τ ∧ ∀ B : ℝ, ∃ f θ u,
    UnitDatum f ∧ max B (exp 1) < slope f ∧ Closed m f τ θ u ∧
    ∀ t ∈ Icc 0 τ, slope f / C * exp (c * P (log (slope f)) * t) ≤ slope (θ t)

/-- Every sufficiently fine coarse profile has a true singularity before each prescribed positive horizon. -/
def Fine.CoarseBreakdown (m : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let f := plateauField (Fine.outer n)
    UnitDatum f ∧ ∃ T ∈ Ioo (0:ℝ) ε, ∃ θ u,
      (∀ S ∈ Ioo 0 T, Closed m f S θ u) ∧
      (¬ ∃ η v, Closed m f T η v) ∧
      ∀ M : ℝ, ∃ t ∈ Ico 0 T, ∃ x, M < ‖fderiv ℝ (θ t) x‖

/-- The squared Euclidean length of a pair. -/
def sq (k : Point) : ℝ := k.1 ^ 2 + k.2 ^ 2

/-- Mixing parameters for the exact single logarithm. -/
def mixDomain : Set Point := Ioo (0:ℝ) 1 ×ˢ Ioi (0:ℝ)

/-- The rotated planar heat gradient. -/
def velocityHeat (h : ℝ) (z : Point) : Point :=
  (exp (-sq z / (4 * h)) / (8 * π * h ^ 2)) • (z.2, -z.1)

/-- The absolutely integrable single-logarithm kernel. -/
def singleKernel (z : Point) : Point :=
  ∫ p in mixDomain, exp (-p.2) • velocityHeat (p.1 * p.2) z

namespace Steady

/-- Planar convolution for a bounded profile. -/
def vel (g : Field) (x : Point) : Point := ∫ z, g (x - z) • singleKernel z

/-- The open first quadrant. -/
def quadrant : Set Point := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)

/-- A bounded measurable scalar with amplitude at most one. -/
def Bdd (g : Field) : Prop := Measurable g ∧ ∀ z, |g z| ≤ 1

/-- An odd-odd nonnegative-quadrant profile saturated beyond unit distance from both axes. -/
def Profile (g : Field) : Prop :=
  Bdd g ∧ OddOdd g ∧ (∀ z ∈ quadrant, 0 ≤ g z) ∧
    ∀ z : Point, 1 ≤ z.1 → 1 ≤ z.2 → g z = 1

/-- Compact odd-odd quadrant data of exact amplitude one. The support radius is free. -/
def Datum (f : Field) : Prop :=
  Rapid f ∧ HasCompactSupport f ∧ OddOdd f ∧ agrees f ∧ (∀ z, |f z| ≤ 1) ∧ f (1,1) = 1

/-- Smooth bounded stationary profiles with prescribed inner scale. -/
def Equilibria : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∃ g : Field,
    Profile g ∧ ContDiff ℝ ∞ g ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ C / r^2) ∧
    (∀ x, Integrable (fun z => g (x-z) • singleKernel z) ∧ fderiv ℝ g x (vel g x) = 0) ∧
    ∀ z : Point, r ≤ z.1 → r ≤ z.2 → g z = 1

/-- Scalar and velocity oscillations on a full time slab. -/
def Quiet (ε S : ℝ) (θ : History) (u : ℝ → Point → Point) : Prop :=
  ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
    (∀ x, |θ s x - θ t x| ≤ ε) ∧ (∀ x, ‖u s x - u t x‖ ≤ ε) ∧
      ∀ x y, ‖(u s x - u t x) - (u s y - u t y)‖ ≤ ε * ‖x-y‖

/-- Slope and compression growth at every time on any prescribed slab. -/
def FullSlabs : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ S B ε : ℝ, 0 < S → exp 1 ≤ B → 0 < ε →
    ∃ f θ u, Datum f ∧ B < slope f ∧ slope f ≤ C * B ∧
      Closed single f S θ u ∧ Quiet ε S θ u ∧
      ∀ t ∈ Icc 0 S,
        c * log (slope f) ^ 2 ≤ -(fderiv ℝ (u t) 0 (1, 0)).1 ∧
        slope f / C * exp (c * log (slope f) ^ 2 * t) ≤ slope (θ t)

end Steady

namespace Precision
open Steady

/-- Two-sided slope curves. The rate is chosen before the time horizon and accuracy. -/
def ExactSlabs : Prop :=
  ∃ c C M₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ exp 1 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
    ∃ d ∈ Icc (c * log M ^ 2) (C * log M ^ 2),
    ∀ S ε : ℝ, 0 < S → 0 < ε →
      ∃ f θ u, Datum f ∧ slope f = M ∧ Closed single f S θ u ∧ Quiet ε S θ u ∧
        ∀ t ∈ Icc 0 S, |-(fderiv ℝ (u t) 0 (1,0)).1 - d| ≤ ε ∧
          M * exp ((d-ε)*t) ≤ slope (θ t) ∧ slope (θ t) ≤ M * exp ((d+ε)*t)

end Precision

namespace Saddle

/-- A time-dependent vector field. -/
abbrev Wind := ℝ → Point → Point

end Saddle

end Plane
end LogEuler
