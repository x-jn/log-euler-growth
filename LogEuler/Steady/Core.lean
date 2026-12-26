/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.SingleVelocity
public import LogEuler.Stability.Core

/-! The exact single logarithm. Constant-sign quadrants and a target on any prescribed slab. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Steady

/-- Heat kernel at diffusion time h. -/
def green (h : ℝ) (z : Point) : ℝ :=
  exp (-sq z / (4 * h)) / (4 * π * h)

def warm (h : ℝ) (g : Field) (x : Point) : ℝ := ∫ y, g y * green h (x - y)

def stream (g : Field) (x : Point) : ℝ :=
  ∫ p in mixDomain, exp (-p.2) * warm (p.1 * p.2) g x

def vel (g : Field) (x : Point) : Point := ∫ z, g (x - z) • singleKernel z

def rot (g : Field) (x : Point) : Point :=
  (-fderiv ℝ g x (0,1), fderiv ℝ g x (1,0))

def sigmoid (t : ℝ) : ℝ := smoothTransition t - smoothTransition (-t)

def quadrant : Set Point := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)

def Bdd (g : Field) : Prop := Measurable g ∧ ∀ z, |g z| ≤ 1

def Profile (g : Field) : Prop :=
  Bdd g ∧ OddOdd g ∧ (∀ z ∈ quadrant, 0 ≤ g z) ∧
    ∀ z : Point, 1 ≤ z.1 → 1 ≤ z.2 → g z = 1

def GreenLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {g : Field}, Profile g →
    ∀ r ∈ Ioc (0:ℝ) 1, ∀ x : Point, r ≤ x.1 → r ≤ x.2 →
      c * r ^ 2 ≤ stream g x

def Update (ε : ℝ) (g : Field) : Field :=
  fun x => sigmoid (stream g x / ε)

/-- The support radius can depend on both the observation time and the initial slope. -/
def Datum (f : Field) : Prop :=
  Rapid f ∧ HasCompactSupport f ∧ OddOdd f ∧ agrees f ∧ (∀ z, |f z| ≤ 1) ∧ f (1,1) = 1

def Flat (A : Field) (K δ : ℝ) : Prop :=
  Datum A ∧ slope A ≤ K ∧ ∀ x, |fderiv ℝ A x (vel A x)| ≤ δ

def Reference : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ A : Field, Flat A (C * (2:ℝ)^(2*n)) δ ∧
      ∀ z : Point, 1 / (2:ℝ)^n ≤ z.1 → z.1 ≤ 1 →
        1 / (2:ℝ)^n ≤ z.2 → z.2 ≤ 1 → A z = 1

def Shadow : Prop :=
  ∀ S K ε : ℝ, 0 < S → 1 ≤ K → 0 < ε →
    ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧
      ∀ {A f : Field}, Flat A K δ → Datum f → slope f ≤ K →
        (∀ x, |f x - A x| ≤ δ) →
          ∃ θ u, Closed single f S θ u ∧ ∀ t ∈ Icc 0 S,
            slope (θ t) ≤ D ∧ ∀ x, |θ t x - A x| ≤ ε

/-- All positive observation times. There is no common bound on support radii. -/
def ArbitrarySlabs : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ S : ℝ, 0 < S → ∀ B : ℝ, ∃ f θ u,
    Datum f ∧ max B (exp 1) < slope f ∧ Closed single f S θ u ∧
    ∀ t ∈ Icc 0 S, slope f / C * exp (c * log (slope f) ^ 2 * t) ≤ slope (θ t)

end LogEuler.Plane.Steady
