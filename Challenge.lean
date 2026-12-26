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
  (exp (-sq z / (((4:ℕ):ℝ) * h)) / (((8:ℕ):ℝ) * π * h ^ 2)) • (z.2, -z.1)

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

namespace LogEuler
namespace Plane

namespace Feed

/-- A logarithmic weight on the open first quadrant. -/
def depth (x : Point) : ℝ :=
  1 + (((2:ℕ):ℝ) * log (1 + x.1) - log x.1) + (((2:ℕ):ℝ) * log (1 + x.2) - log x.2)

/-- Increment control in the two cones where the chosen coordinate is comparable to the larger one. -/
def Tangent (g : Field) (K : ℝ) : Prop :=
  (∀ x y h : ℝ, |y| ≤ ((2:ℕ):ℝ) * |x| → |x| * |g (x+h,y) - g (x,y)| ≤ K * |h|) ∧
  (∀ x y h : ℝ, |x| ≤ ((2:ℕ):ℝ) * |y| → |y| * |g (x,y+h) - g (x,y)| ≤ K * |h|)

/-- Coordinate increments relative to the distance to the corresponding axis. -/
def Relative (g : Field) (K : ℝ) : Prop :=
  (∀ x y h : ℝ, |x| * |g (x+h,y) - g (x,y)| ≤ K * |h|) ∧
  (∀ x y h : ℝ, |y| * |g (x,y+h) - g (x,y)| ≤ K * |h|)

/-- Positive power decay towards both reflection axes. -/
def Depleted (g : Field) (B b : ℝ) : Prop :=
  ∀ x : Point, 0 < x.1 → 0 < x.2 → |g x| ≤ B * exp (-b * depth x)

/-- An integrable upper bound on an open lifespan. -/
def Budget (T : ℝ) (G : ℝ → ℝ) : Prop :=
  ContinuousOn G (Ico 0 T) ∧ (∀ t ∈ Ico 0 T, 1 ≤ G t) ∧
  ∃ D : ℝ, ∀ S ∈ Ioo 0 T, (∫ t in (0:ℝ)..S, G t) ≤ D

/-- Depletion under the integrated tangential hypothesis. -/
def NoFeed (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point},
    0 < T → OddOdd f → (∀ S ∈ Ioo 0 T, Closed m f S θ u) →
    ∀ G, Budget T G → (∀ t ∈ Ico 0 T, Tangent (θ t) (exp (G t))) →
    ∃ B b : ℝ, 1 ≤ B ∧ 0 < b ∧ ∀ t ∈ Ico 0 T, Depleted (θ t) B b

/-- Continuation under integrated relative increment control. -/
def Continue (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point},
    0 < T → OddOdd f → (∀ S ∈ Ioo 0 T, Closed m f S θ u) →
    ∀ G, Budget T G → (∀ t ∈ Ico 0 T, Relative (θ t) (exp (G t))) →
    ∃ E > T, ∃ ψ w, Closed m f E ψ w ∧ ∀ r ∈ Ico 0 T, ψ r = θ r ∧ w r = u r

/-- Quantitative lower cost of attaining a large gradient. -/
def Expense (m : ℝ → ℝ) : Prop :=
  ∀ f, Rapid f → OddOdd f → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {T : ℝ} {θ : History} {u : ℝ → Point → Point}, Closed m f T θ u →
    ∀ G : ℝ → ℝ, ContinuousOn G (Icc 0 T) → (∀ s ∈ Icc 0 T, 1 ≤ G s) →
    (∀ s ∈ Icc 0 T, Relative (θ s) (exp (G s))) →
      level 1 (θ T) ≤ C * exp (C * (∫ s in (0:ℝ)..T, G s))

end Feed

/-- Material labels on a closed time interval. -/
def Characteristic (u : ℝ → Point → Point) (T : ℝ) (X : ℝ → Point) : Prop :=
  ContinuousOn X (Icc 0 T) ∧ ∀ t ∈ Ioo 0 T, HasDerivAt X (u t (X t)) t

/-- Mixed derivative of the whole-space heat kernel. -/
def mixedHeat (h : ℝ) (z : Point) : ℝ :=
  (z.1 * z.2) / (16 * π * h ^ 3) * exp (-(sq z) / (4 * h))

/-- A single contribution at the origin. -/
def physicalSlice (f : Field) (h : ℝ) : ℝ := ∫ z, f z * mixedHeat h z

/-- The exact resolvent mixture integrand. -/
def mixtureValue (f : Field) (p : Point) : ℝ := exp (-p.2) * physicalSlice f (p.1*p.2)

namespace Feed

/-- Tangential differences tested only near an exponentially unbalanced particle. -/
def Probe (g : Field) (x : Point) (K : ℝ) : Prop :=
  (x.2 * K < x.1 → ∀ b ∈ Icc (0:ℝ) x.2, ∀ z : Point, ‖z‖ ≤ x.1 →
    x.1 * |g ((x.1,b) + z) - g (x.1,b+z.2)| ≤ K * ‖z‖) ∧
  (x.1 * K < x.2 → ∀ a ∈ Icc (0:ℝ) x.1, ∀ z : Point, ‖z‖ ≤ x.2 →
    x.2 * |g ((a,x.2) + z) - g (a+z.1,x.2)| ≤ K * ‖z‖)

/-- One fixed characteristic and all its local budgets. -/
def Travel (m : ℝ → ℝ) : Prop :=
  ∀ f, Rapid f → OddOdd f → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {T : ℝ} {θ : History} {u : ℝ → Point → Point}, Closed m f T θ u →
    ∀ x : Point, 0 < x.1 → 0 < x.2 → θ T x ≠ 0 →
      ∃ X : ℝ → Point, Characteristic u T X ∧ X T = x ∧
        (∀ s ∈ Icc 0 T, 0 < (X s).1 ∧ 0 < (X s).2 ∧ θ s (X s) = θ T x) ∧
        ∀ G : ℝ → ℝ, ContinuousOn G (Icc 0 T) → (∀ s ∈ Icc 0 T, 1 ≤ G s) →
          (∀ s ∈ Icc 0 T, Probe (θ s) (X s) (exp (G s))) →
          |θ T x| ≤ C * exp (-(exp (-C * (∫ s in (0:ℝ)..T, G s))) * depth x)

/-- A time-weighted depth functional. -/
def budgetValue (n : ℕ) (c T s H : ℝ) : ℝ :=
  (T - s) * H ^ (n+2) + c * H ^ (n+1)

/-- Local tangential contrast forced by any net increase. -/
def Crossing (m : ℝ → ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ {f : Field} {t : ℝ} {θ : History} {u : ℝ → Point → Point},
    Closed m f t θ u → OddOdd f → (∀ z, |f z| ≤ A) →
    ∀ {X : ℝ → Point}, Characteristic u t X →
    (∀ s ∈ Icc 0 t, 0 < (X s).1 ∧ 0 < (X s).2) →
    ∀ {a T : ℝ}, 0 ≤ a → a < t → t ≤ T → T-a ≤ c →
    budgetValue n c T a (depth (X a)) < budgetValue n c T t (depth (X t)) →
    ∃ s ∈ Ioo a t, ¬Probe (θ s) (X s) (exp (c / (T-s)))

/-- Truncation according to radius and transported amplitude. -/
def quiet (f : Field) (B D : ℝ) : Field :=
  fun z => if -log ‖z‖ ≤ D * (1 + log (B / |f z|)) ^ 2 then f z else 0

/-- Absolute pressure and its integrability. -/
def BoundedCharge (g : Field) (C : ℝ) : Prop :=
  (∀ h : ℝ, 0 < h → Integrable (fun z => |g z| * |mixedHeat h z|)) ∧
  let F := fun p : Point => exp (-p.2) * (∫ z, |g z| * |mixedHeat (p.1*p.2) z|)
  IntegrableOn F mixDomain ∧ (∫ p in mixDomain, F p) ≤ C

/-- The complementary contribution. -/
def deep (g : Field) (B : ℝ) : Field := g - quiet g B 1

/-- Recovery of the signed physical compression to bounded error. -/
def Represents (g : Field) (v : Point → Point) (B C : ℝ) : Prop :=
  BoundedCharge (quiet g B 1) C ∧
  (∀ h : ℝ, 0 < h → Integrable (fun z => deep g B z * mixedHeat h z)) ∧
  IntegrableOn (mixtureValue (deep g B)) mixDomain ∧
    |-(fderiv ℝ v 0 (1,0)).1 - (∫ p in mixDomain, mixtureValue (deep g B) p)| ≤ C

/-- First crossings along a particular label, with pointwise derivative information. -/
def PassageTest (T a t c B : ℝ) (θ : History) (X : ℝ → Point) : Prop :=
  ∀ r : ℝ, c * (1 + log (B / |θ t (X t)|)) ^ 2 < r →
    r < c * (-log ‖X t‖) →
    ∃ s ∈ Ioo a t, budgetValue 0 c T s (depth (X s)) = r ∧
      (∀ q ∈ Ico a s, budgetValue 0 c T q (depth (X q)) < r) ∧
      ((2:ℕ):ℝ) * c ≤ (T-s) * depth (X s) ∧
      (∃ d : ℝ, Tendsto
        (fun q => (depth (X q) - depth (X s)) / (q-s)) (𝓝[≠] s) (𝓝 d) ∧
        ((2:ℕ):ℝ) * depth (X s) ≤ ((5:ℕ):ℝ) * ((T-s) * d)) ∧
      ¬Probe (θ s) (X s) (exp (c / (T - s)))

/-- A uniform pressure decomposition and a supply requirement valid at every sufficiently late observation. -/
def Renewal : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧
    ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}, 0 < T →
    OddOdd f → (∀ z, |f z| ≤ A) → (∀ S ∈ Ioo 0 T, Closed single f S θ u) →
    ∀ t₀ ∈ Ico 0 T, ∃ a ∈ Ioo t₀ T, ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧
    ∀ t ∈ Ioo a T, Represents (θ t) (u t) B C ∧
      ∀ x : Point, 0 < x.1 → 0 < x.2 → deep (θ t) B x ≠ 0 →
        (1 + log (B / |θ t x|)) ^ 2 < -log ‖x‖ ∧
        ∃ X, Characteristic u t X ∧ X t = x ∧
          (∀ s ∈ Icc 0 t, 0 < (X s).1 ∧ 0 < (X s).2 ∧ θ s (X s) = θ t x) ∧
          PassageTest T a t c B θ X

end Feed

end Plane
end LogEuler

namespace LogEuler
namespace Plane

namespace Feed

/-- Sum of coordinate velocity ratios. -/
def ratio (x v : Point) : ℝ := v.1 / x.1 + v.2 / x.2

/-- Admissible range of the heat time. -/
def Band (x : Point) (G h : ℝ) : Prop :=
  0 < h ∧ min x.1 x.2 ≤ √h ∧ √h ≤ ‖x‖ / exp G ∧ √h ≤ exp (-√(depth x))

/-- A signed tangential difference on a coordinate line. -/
def Pair (g : Field) (x : Point) (η h : ℝ) (p q : Point) : Prop :=
  ∃ z : Point, ‖z‖ ≤ ‖x‖ / ((2:ℕ):ℝ) ∧ ‖z‖ ≤ ((1024:ℕ):ℝ) * depth x * √h ∧
    ((x.2 ≤ x.1 ∧ ∃ b ∈ Icc (0:ℝ) x.2, p = (x.1,b) + z ∧ q = (x.1,b+z.2) ∧
      η * |mixedHeat h z| < (g q - g p) * mixedHeat h z) ∨
     (x.1 ≤ x.2 ∧ ∃ a ∈ Icc (0:ℝ) x.1, p = (a,x.2) + z ∧ q = (a+z.1,x.2) ∧
      η * |mixedHeat h z| < (g p - g q) * mixedHeat h z))

/-- The corresponding radii are separated by a factor of at least two. -/
def Separated (S : Finset ℝ) : Prop :=
  ∀ r ∈ S, ∀ h ∈ S, r < h → ((2:ℕ):ℝ) * √r ≤ √h

end Feed

end Plane
end LogEuler

namespace LogEuler
namespace Plane

namespace Feed

/-- Reflection of a displacement along the longer side. -/
def turn (b : Bool) (z : Point) : Point :=
  if b then (-z.1,z.2) else (z.1,-z.2)

/-- Sign giving compression of the shorter side. -/
def orientation (b : Bool) : ℝ := if b then -1 else 1

/-- The endpoint and its paired difference both contribute in the required direction. -/
def wing (g : Field) (w : Point) (b : Bool) (η H R h : ℝ) : Set Point :=
  {z | ‖z‖ ≤ R / ((2:ℕ):ℝ) ∧ ‖z‖ ≤ ((1024:ℕ):ℝ) * H * √h ∧
   η * |mixedHeat h z| < orientation b * g (w + z) * mixedHeat h z ∧
   η * |mixedHeat h z| <
    orientation b * (g (w+z) - g (w + turn b z)) * mixedHeat h z}

/-- Admissible center for testing the short velocity. -/
def Foot (x w : Point) (b : Bool) : Prop :=
  if b then x.2 ≤ x.1 ∧ w.1 = x.1 ∧ w.2 ∈ Icc (0:ℝ) x.2
  else x.1 ≤ x.2 ∧ w.2 = x.2 ∧ w.1 ∈ Icc (0:ℝ) x.1

/-- A positive-coordinate label above a logarithmic short-side threshold. -/
def Incoming (g : Field) (B : ℝ) (x : Point) : Prop :=
  0 < x.1 ∧ 0 < x.2 ∧ g x ≠ 0 ∧
  (1 + log (B / |g x|)) ^ 2 < -log (min x.1 x.2)

/-- Positive-area sets of contributors in the previous generation. -/
def Stock (g : Field) (A G B : ℝ) (x : Point) (h : ℝ) : Prop :=
  ∃ (w : Point) (b : Bool), Foot x w b ∧
    let E := wing g w b (A * G / (((1024:ℕ):ℝ) * depth x)) (depth x) ‖x‖ h
    MeasurableSet E ∧ ENNReal.ofReal (h * G / (((64:ℕ):ℝ) * depth x)) ≤ volume E ∧
    ∀ z ∈ E, Incoming g B (|(w+z).1|,|(w+z).2|)

/-- A positive slice in the true velocity and its accompanying material. -/
def SourceAt (g : Field) (A G B : ℝ) (x : Point) (h : ℝ) : Prop :=
  Band x G h ∧ Stock g A G B x h ∧
  A * G / depth x + ((1024 : ℕ) : ℝ) * A * √h / ‖x‖ ≤
    -(h * ratio x (∫ z, g (x-z) • velocityHeat h z)) ∧
  ∃ p q, Pair g x (A * G / (((1024 : ℕ) : ℝ) * depth x)) h p q ∧
    ∃ z : Point, (z = p ∨ z = q) ∧ A * G / (((2048 : ℕ) : ℝ) * depth x) ≤ |g z| ∧
      |g (|z.1|, |z.2|)| = |g z| ∧ Incoming g B (|z.1|, |z.2|)

/-- Many separated contributions to one and the same pressure event. -/
def Multiple (g : Field) (A G B : ℝ) (x : Point) : Prop :=
  ∀ m : ℕ, (m:ℝ) ≤ G → ∃ S : Finset ℝ, S.card = m ∧ Separated S ∧ ∀ h ∈ S, SourceAt g A G B x h

/-- All first crossings for a single carrier force material in the preceding set. -/
def Link (θ : History) (u : ℝ → Point → Point) (T a A c B D : ℝ) : Prop :=
  ∀ t ∈ Ioo a T, ∀ x, Incoming (θ t) D x →
    ∃ X, Characteristic u t X ∧ X t = x ∧
      (∀ s ∈ Icc 0 t, 0 < (X s).1 ∧ 0 < (X s).2 ∧ θ s (X s) = θ t x) ∧
      ∀ r : ℝ, c * (1 + log (D / |θ t x|)) ^ 2 < r →
        r < c * (-log (min x.1 x.2)) →
        ∃ s ∈ Ioo a t, budgetValue 0 c T s (depth (X s)) = r ∧
          (∀ v ∈ Ico a s, budgetValue 0 c T v (depth (X v)) < r) ∧
          Multiple (θ s) A (c / (((8:ℕ):ℝ) * (T-s))) B (X s)

/-- A late tail common to every generation and involving just the given solution. -/
def Ancestry : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧
    ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}, 0 < T →
    OddOdd f → (∀ z, |f z| ≤ A) → (∀ S ∈ Ioo 0 T, Closed single f S θ u) →
    ∀ t₀ ∈ Ico 0 T, ∀ n : ℕ, ∃ a ∈ Ioo t₀ T,
      (∀ s ∈ Ioo a T, (n:ℝ) + 1 ≤ c / (((8:ℕ):ℝ) * (T-s))) ∧
      ∃ B : ℕ → ℝ, ∀ j, A ≤ B j ∧ B j + 1 ≤ B (j+1) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo a T, Represents (θ t) (u t) (B j) C ∧
          (C < |-(fderiv ℝ (u t) 0 (1,0)).1| → ∃ x, Incoming (θ t) (B j) x) ∧
          ∀ x : Point, 0 < x.1 → 0 < x.2 → deep (θ t) (B j) x ≠ 0 → Incoming (θ t) (B j) x) ∧
        Link θ u T a A c (B j) (B (j+1))

end Feed

end Plane
end LogEuler

namespace LogEuler
namespace Plane
/-- The positive constant from the signed mixed heat kernel. -/
def gain : ℝ := exp (-1) * (exp (-((2:ℕ):ℝ)) / (((1024:ℕ):ℝ) * π))

end Plane
end LogEuler

namespace LogEuler
namespace Plane

namespace Transfer
open Saddle

/-- Open positive sides above the horizontal axis. -/
def interiorAt {n : ℕ} (F : Fin n → ℝ × Point → ℝ) (t : ℝ) : Set Point :=
  {x | 0 < x.2 ∧ ∀ i, 0 < F i (t,x)}

/-- Moving sides allowing equality, still above the axis. -/
def regionAt {n : ℕ} (F : Fin n → ℝ × Point → ℝ) (t : ℝ) : Set Point :=
  {x | 0 < x.2 ∧ ∀ i, 0 ≤ F i (t,x)}

/-- Strict outward velocity on each moving side, only where all other inequalities hold. -/
def Outflow {n : ℕ} (F : Fin n → ℝ × Point → ℝ) (u : Wind) (a b : ℝ) : Prop :=
  (∀ i, ContinuousOn (F i) (Icc a b ×ˢ univ)) ∧
  ∀ t ∈ Ioo a b, ∀ x ∈ regionAt F t, ∀ i, F i (t,x) = 0 →
    ∃ L : (ℝ × Point) →L[ℝ] ℝ, HasFDerivAt (F i) L (t,x) ∧ L (1,u t x) < 0

/-- Comparison of the areas with prescribed scalar values. -/
def Retention (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {θ : History} {u : Wind} {T a b : ℝ},
    Closed m f T θ u → OddOdd f → 0 ≤ a → a ≤ b → b ≤ T →
    ∀ {n : ℕ} (F : Fin n → ℝ × Point → ℝ), Outflow F u a b →
    ∀ D : Set ℝ, MeasurableSet D →
      volume (interiorAt F b ∩ θ b ⁻¹' D) ≤ volume (regionAt F a ∩ θ a ⁻¹' D)

/-- The true scalar above threshold in a consecutive block of squares. -/
def selection (g : Field) (v : ℝ) (k r : ℕ) : Field :=
  ((⋃ j ∈ Finset.range r, square (k+j)) ∩ g ⁻¹' Ici v).indicator g

/-- The measured Fourier strain splits into integrable contributions from the indicated material and its complement. -/
def Split (g h : Field) (w : Point → Point) : Prop :=
  (∀ s : ℝ, 0 < s → Integrable (fun z => h z * mixedHeat s z) ∧
    Integrable (fun z => (g z - h z) * mixedHeat s z)) ∧
  IntegrableOn (mixtureValue h) mixDomain ∧
  IntegrableOn (mixtureValue (g-h)) mixDomain ∧
  -(fderiv ℝ w 0 (1,0)).1 =
    (∫ p in mixDomain, mixtureValue h p) + ∫ p in mixDomain, mixtureValue (g-h) p

/-- Material supplied from an initial region with small deficiency produces measured strain. -/
def Delivery (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {θ : History} {u : Wind} {T a b v : ℝ},
    Closed m f T θ u → OddOdd f → 0 ≤ a → a ≤ b → b ≤ T → 0 < v →
    ∀ {n : ℕ} (F : Fin n → ℝ × Point → ℝ), Outflow F u a b →
    ∀ k r : ℕ, 0 < r →
      (∀ j < r, square (k+j) ⊆ interiorAt F b) →
      volume (regionAt F a ∩ θ a ⁻¹' Iio v) ≤
        ENNReal.ofReal (width (k+(r-1)) ^ 2 / ((2:ℕ):ℝ)) →
      let g := selection (θ b) v k r
      Split (θ b) g (u b) ∧ (∀ j < r, v / ((2:ℕ):ℝ) ≤ content g (k+j)) ∧
        gain * (v / ((2:ℕ):ℝ)) * ((k:ℝ)+1) * r ≤ ∫ p in mixDomain, mixtureValue g p

end Transfer
end Plane
end LogEuler

namespace LogEuler
namespace Plane
namespace Transfer
open Saddle

/-- A unit square and a nearby horizontal pair of exact values zero and one. -/
def Active (g : Field) (j : ℕ) (h : ℝ) : Prop :=
  (∀ x ∈ square j, g x = 1) ∧
  ∃ x z y : ℝ, y ∈ Ioo (width j) (((2:ℕ):ℝ)*width j) ∧
    x ∈ Icc 0 (width j) ∧ z ∈ Icc 0 (width j) ∧ x < z ∧ z-x ≤ h ∧
    g (x,y) = 0 ∧ g (z,y) = 1

/-- A smooth datum vanishing on a vertical strip and equal to one on the given rectangle. -/
def Edge (g : Field) (a w : ℝ) : Prop :=
  Rapid g ∧ HasCompactSupport g ∧ Function.support g ⊆ Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ) ×ˢ Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ) ∧
  OddOdd g ∧ agrees g ∧ (∀ z, |g z| ≤ 1) ∧
  (∀ x y : ℝ, |x| ≤ a → g (x,y) = 0) ∧
  ∀ x y : ℝ, a+w ≤ x → x ≤ 1 → w ≤ y → y ≤ 1 → g (x,y) = 1

end Transfer
end Plane
end LogEuler

namespace LogEuler
namespace Plane
namespace Transfer
open Saddle

/-- For each block length, simultaneous entry and formation of steeper transitions on a positive interval with smooth existence through its endpoint. -/
def Filling (m : ℝ → ℝ) : Prop :=
  ∃ K D : ℕ, 1 ≤ K ∧ K < D ∧ ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
    ∀ r : ℕ, 0 < r →
      ∃ (f : Field) (θ : History) (u : Wind) (T : ℝ), T * r = c ∧
        Edge f ((1/((2:ℕ):ℝ):ℝ)^(K*r)) ((1/((2:ℕ):ℝ):ℝ)^(D*r)) ∧
        ((2:ℕ):ℝ)^(D*r) ≤ slope f ∧ slope f ≤ C * ((2:ℕ):ℝ)^(D*r) ∧ Closed m f T θ u ∧
        ∀ t ∈ Icc (T/((2:ℕ):ℝ)) T,
          (∀ j < r, Active (θ t) (K*r+j) ((1/((2:ℕ):ℝ):ℝ)^(D*r+r))) ∧
          ((2:ℕ):ℝ)^(D*r+r) ≤ slope (θ t) ∧
          let g := selection (θ t) 1 (K*r) r
          Split (θ t) g (u t) ∧
          gain * (r:ℝ)^2 ≤ (∫ p in mixDomain, mixtureValue g p) ∧
          (∫ p in mixDomain, mixtureValue g p) ≤ -(fderiv ℝ (u t) 0 (1,0)).1

end Transfer

end Plane
end LogEuler

namespace LogEuler.Plane.Verified

theorem amplification :
    ∃ c C τ : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < τ ∧ ∀ B : ℝ, ∃ f : Field, UnitDatum f ∧
      B < slope f ∧ ∀ T ∈ Ioc 0 τ, GrowthAt single f T
        (slope f / C * exp (c * (log (slope f))^2 * T)) := by sorry

theorem hitting_time :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 1 < p → ∀ B : ℝ, ∃ f T θ u,
      UnitDatum f ∧ max B 1 < slope f ∧ Closed single f T θ u ∧
      (p-1) / (2*(1+p)*(400 * exp 1)) ≤ T * log (slope f) ∧
      T * log (slope f) ≤ C*p ∧ slope (θ T) = slope f ^ p ∧
      ∀ t ∈ Ico 0 T, slope (θ t) < slope f ^ p := by sorry

theorem power_records {p : ℝ} (hp : 0 < p) :
    Amplifies (logPower p) (logScale p) ∧ Amplifies (doublePower p) (Higher.doubleLevel p) := by sorry

theorem power_passage {p : ℝ} (hp : 0 < p) :
    Passage (logPower p) (logScale p) ∧ Passage (doublePower p) (Higher.doubleLevel p) := by sorry

theorem uniform_comparison {p : ℝ} (hp : 0 < p) :
    UniformComparison (logPower p) ∧ UniformComparison (doublePower p) := by sorry

theorem stable_slab {p : ℝ} (hp : 0 < p) :
    StableSlab (logPower p) ∧ StableSlab (doublePower p) := by sorry

theorem marker_persistence {p : ℝ} (hp : 0 < p) :
    BlockPersistence (logPower p) ∧ BlockPersistence (doublePower p) := by sorry

theorem slab_alternative {p : ℝ} (hp : 0 < p) :
    (Sustains (logPower p) (logScale p) ∨ Fine.CoarseBreakdown (logPower p)) ∧
    (Sustains (doublePower p) (Higher.doubleLevel p) ∨ Fine.CoarseBreakdown (doublePower p)) := by sorry

theorem regular_growth {p : ℝ} (hp : 0 < p) (hle : p ≤ 1) :
    Sustains (doublePower p) (Higher.doubleLevel p) := by sorry

theorem mixed_strain {p : ℝ} (hp : 0 < p) :
    MixedEstimate (logPower p) ∧ MixedEstimate (doublePower p) := by sorry

theorem local_theory {p : ℝ} (hp : 0 < p) :
    (Local (logPower p) ∧ Continues (logPower p)) ∧
    (Local (doublePower p) ∧ Continues (doublePower p)) := by sorry

theorem double_regular {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1) :
    Local (doublePower p) ∧ Regular (doublePower p) := by sorry

theorem log_lifespan {p : ℝ} (hp : 0 < p) :
    TimeScale (logPower p) (fun x => x ^ (-p)) := by sorry

theorem double_lifespan {p : ℝ} (hp : 1 < p) :
    TimeScale (doublePower p) (fun x => (1+log x)^(1-p)) := by sorry

theorem distortion {p : ℝ} (hp : 0 < p) :
    LipEstimate (logPower p) (logScale p) ∧
    LipEstimate (doublePower p) (Higher.doubleLevel p) := by sorry

theorem heat_order {p : ℝ} (hp : 0 < p) :
    IsLeast {n : ℕ | ∃ μ : Measure ℝ, SFinite μ ∧ Higher.Law n (logPower p) μ} (⌈p⌉₊ - 1) ∧
    IsLeast {n : ℕ | ∃ μ : Measure ℝ, SFinite μ ∧ Higher.Law n (doublePower p) μ} (⌈p⌉₊ - 1) := by sorry

theorem compression_bound {f : Field} {u : Point → Point}
    (hv : Velocity single f u) (hf : Rapid f) (hs : agrees f) (n : ℕ) :
    exp (-1) * (exp (-2) / (1024 * π)) *
      (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * content f j) ≤ -(fderiv ℝ u 0 (1,0)).1 := by sorry

theorem moving_box {f : Field} {θ : History} {u : ℝ → Point → Point} {T t r R : ℝ}
    (h : Closed single f T θ u) (ho : OddOdd f) (ha : ∀ z, |f z| ≤ 1)
    (ht : t ∈ Icc 0 T) (hr : 0 < r) (he : r + 4*√π*t ≤ R) :
    (∫ z in Icc (0:ℝ) r ×ˢ Icc (0:ℝ) r, 1 - θ t z) ≤
      (∫ z in Icc (0:ℝ) R ×ˢ Icc (0:ℝ) R, 1 - f z) := by sorry

theorem conservation {m : ℝ → ℝ} {f : Field} {θ : History} {u : ℝ → Point → Point}
    {T t p : ℝ} (hm : ∃ a : ℝ, 0 ≤ a ∧ (m = logPower a ∨ m = doublePower a))
    (h : Closed m f T θ u) (ht : t ∈ Icc 0 T) (hp : 0 < p) :
    Integrable (fun z => |f z| ^ p) ∧ Integrable (fun z => |θ t z| ^ p) ∧
    (∫ z, |θ t z| ^ p) = (∫ z, |f z| ^ p) ∧
    ∀ b : ℝ, 0 ≤ b → volume {z | b < |θ t z|} = volume {z | b < |f z|} := by sorry

theorem reciprocal_test {p : ℝ} (hp : 0 ≤ p) :
    (IntegrableOn (fun L => (clock (logPower p) L)⁻¹) (Ioi 4) ↔ 0 < p) ∧
    (IntegrableOn (fun L => (clock (doublePower p) L)⁻¹) (Ioi 4) ↔ 1 < p) := by sorry

theorem strip_limit {L a R : ℕ → ℝ} (hL : Tendsto L atTop atTop) {A C p d g : ℝ}
    (hd : 0 < d) (hg : 0 < g) (ha : ∀ᶠ i in atTop, |a i| ≤ A * Strip.width (L i))
    (hR : ∀ᶠ i in atTop, 0 < R i ∧ log (R i) ≤ C * L i) :
    Tendsto (fun i => L i ^ p * (a i * single (R i / Strip.width (L i)))) atTop (𝓝 0) ∧
    Tendsto (fun i => L i ^ p * (a i * logPower d (R i / Strip.width (L i)))) atTop (𝓝 0) ∧
    Tendsto (fun i => L i ^ p * (a i * doublePower g (R i / Strip.width (L i)))) atTop (𝓝 0) := by sorry

theorem single_equilibria : Steady.Equilibria := by sorry

theorem approximate_equilibrium {A f : Field} {S K a b t : ℝ}
    {θ : History} {u : ℝ → Point → Point} (hK : 0 < K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : Rapid A) (hs : slope A ≤ K) (hr : ∀ x, |fderiv ℝ A x (Steady.vel A x)| ≤ b)
    (hf : ∀ x, |f x - A x| ≤ a) (h : Closed single f S θ u)
    (ht : t ∈ Icc 0 S) (x : Point) :
    |θ t x - A x| ≤ exp (K * (((4 : ℕ) : ℝ) * √π) * t) * (a + b*t) := by sorry

theorem single_sustained : Steady.FullSlabs := by sorry

theorem single_curve : Precision.ExactSlabs := by sorry

theorem single_depletion : Feed.NoFeed single := by sorry

theorem single_expense : Feed.Expense single := by sorry

theorem single_relative : Feed.Continue single := by sorry

theorem single_travel : Feed.Travel single := by sorry

theorem single_crossing : Feed.Crossing single := by sorry

theorem single_renewal : Feed.Renewal := by sorry

theorem single_ancestry : Feed.Ancestry := by sorry

theorem single_retention : Transfer.Retention single := by sorry

theorem single_delivery : Transfer.Delivery single := by sorry

theorem single_filling : Transfer.Filling single := by sorry

end LogEuler.Plane.Verified
