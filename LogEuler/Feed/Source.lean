/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Signal

/-! Identifying, through their own past, the particles supplying the actual strain. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

/-- The part of the physical scalar deeper than its inverse amplitude permits
without an active interval. This is evaluated at the observation time. -/
def deep (g : Field) (B : ℝ) : Field := g - quiet g B 1

/-- Contribution of the selected particles and absolute control of the rest. -/
def Represents (g : Field) (v : Point → Point) (B C : ℝ) : Prop :=
  BoundedCharge (quiet g B 1) C ∧
  (∀ h : ℝ, 0 < h → Integrable (fun z => deep g B z * mixedHeat h z)) ∧
  IntegrableOn (mixtureValue (deep g B)) mixDomain ∧
    |-(fderiv ℝ v 0 (1,0)).1 - (∫ p in mixDomain, mixtureValue (deep g B) p)| ≤ C

/-- For each intermediate value we use its first passage after the reference time. -/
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

/-- A necessary property of repeated supply, with the same constants at every
observation time in the tail. The last time T need not be a time of breakdown. -/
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

end LogEuler.Plane.Feed
