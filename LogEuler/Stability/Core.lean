/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module

public import LogEuler.All.Passage

/-! Comparison with a smooth reference and growth at every time. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane

/-- The amplitude bound holds on the common lifespan. The comparison
constant does not use any derivative of the second solution. -/
def UniformComparison (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point},
    UnitDatum f → Closed m f T θ u →
    ∃ C : ℝ, 0 < C ∧ ∀ {g : Field} {S : ℝ} {η : History} {v : ℝ → Point → Point},
      UnitDatum g → Closed m g S η v → S ≤ T →
      ∀ a : ℝ, 0 < a → (∀ x, |g x - f x| ≤ a) →
      ∀ t ∈ Icc 0 S, ∀ x, |η t x - θ t x| ≤ C * a

/-- Spatial Lipschitz convergence of the velocities under uniform
convergence and a common scalar gradient bound. -/
def LipSmall (m : ℝ → ℝ) : Prop :=
  ∀ B ε : ℝ, 1 ≤ B → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {f : Field} {u : Point → Point}, Velocity m f u → Rapid f →
      (∀ z, |f z| ≤ δ) → slope f ≤ B →
      ∀ x y, ‖u x - u y‖ ≤ ε * ‖x-y‖

/-- Stability on a fixed smooth slab for uniformly Lipschitz perturbations.
The perturbation need only be small in the uniform norm. -/
def StableSlab (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point},
    UnitDatum f → Closed m f T θ u →
    ∀ K ε : ℝ, 1 ≤ K → 0 < ε →
      ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧
        ∀ g : Field, UnitDatum g → slope g ≤ K → (∀ x, |g x - f x| ≤ δ) →
        ∃ η v, Closed m g T η v ∧ ∀ t ∈ Icc 0 T,
          slope (η t) ≤ D ∧ (∀ x, |η t x - θ t x| ≤ ε) ∧
          ∀ x y, ‖(v t x - u t x) - (v t y - u t y)‖ ≤ ε * ‖x-y‖

/-- The coarse solution determines the slab. For each such positive
time the conclusion holds for every sufficiently fine marker. -/
def BlockPersistence (m : ℝ → ℝ) : Prop :=
  ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ T ∈ Ioc 0 τ, (∃ θ u, Closed m (plateauField (Fine.outer n)) T θ u) →
    ∀ᶠ J : ℕ in atTop, ∃ η v, Closed m (finePlateau (Fine.outer n) J) T η v ∧
      ∀ t ∈ Icc 0 T, Fine.base n * exp ((c * (n:ℝ) * m (((2 : ℕ) : ℝ)^n)) * t) ≤ slope (η t)

/-- Growth throughout a common slab including its right endpoint. -/
def Sustains (m P : ℝ → ℝ) : Prop :=
  ∃ c C τ : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < τ ∧ ∀ B : ℝ, ∃ f θ u,
    UnitDatum f ∧ max B (exp 1) < slope f ∧ Closed m f τ θ u ∧
    ∀ t ∈ Icc 0 τ, slope f / C * exp (c * P (log (slope f)) * t) ≤ slope (θ t)

/-- A linear velocity estimate with a fixed support radius. -/
def CompactSpeed (m : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
    ∀ {f : Field} {u : Point → Point}, Velocity m f u → Rapid f →
      (∀ x, R < ‖x‖ → f x = 0) → ∀ a : ℝ, 0 < a → (∀ z, |f z| ≤ a) →
      ∀ x, ‖u x‖ ≤ C * a

end LogEuler.Plane
