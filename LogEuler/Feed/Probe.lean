/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Core

/-! A short segment test at a single moving particle. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

/-- Only the thinner side of an exponentially unbalanced particle is tested.
For each displacement the two scalar values have the same short coordinate. -/
def Probe (g : Field) (x : Point) (K : ℝ) : Prop :=
  (x.2 * K < x.1 → ∀ b ∈ Icc (0:ℝ) x.2, ∀ z : Point, ‖z‖ ≤ x.1 →
    x.1 * |g ((x.1,b) + z) - g (x.1,b+z.2)| ≤ K * ‖z‖) ∧
  (x.1 * K < x.2 → ∀ a ∈ Icc (0:ℝ) x.1, ∀ z : Point, ‖z‖ ≤ x.2 →
    x.2 * |g ((a,x.2) + z) - g (a+z.1,x.2)| ≤ K * ‖z‖)

/-- A single physical path, fixed before the test budget is chosen. -/
def Travel (m : ℝ → ℝ) : Prop :=
  ∀ f, Rapid f → OddOdd f → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {T : ℝ} {θ : History} {u : ℝ → Point → Point}, Closed m f T θ u →
    ∀ x : Point, 0 < x.1 → 0 < x.2 → θ T x ≠ 0 →
      ∃ X : ℝ → Point, Characteristic u T X ∧ X T = x ∧
        (∀ s ∈ Icc 0 T, 0 < (X s).1 ∧ 0 < (X s).2 ∧ θ s (X s) = θ T x) ∧
        ∀ G : ℝ → ℝ, ContinuousOn G (Icc 0 T) → (∀ s ∈ Icc 0 T, 1 ≤ G s) →
          (∀ s ∈ Icc 0 T, Probe (θ s) (X s) (exp (G s))) →
          |θ T x| ≤ C * exp (-(exp (-C * (∫ s in (0:ℝ)..T, G s))) * depth x)

theorem Tangent.probe {f : Field} {K : ℝ} (ht : Tangent f K) (hk : 1 ≤ K)
    {x : Point} (hx : 0 < x.1) (hy : 0 < x.2) : Probe f x K := by
  have h (y : ℝ) (hy : 0 < y) : y ≤ y*K := le_mul_of_one_le_right hy.le hk
  constructor
  · intro h0 b hb z hz
    have hl : |b+z.2| ≤ 2 * |x.1| := by
      have ht' : |z.2| ≤ ‖z‖ := norm_snd_le z
      rw [abs_of_pos hx]
      linarith only [abs_add_le b z.2, abs_of_nonneg hb.1, hb.2,h _ hy, h0, ht',hz]
    have hr := ht.1 x.1 (b+z.2) z.1 hl
    rw [abs_of_pos hx] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left (norm_fst_le z) (zero_le_one.trans hk))
  · intro h0 a ha z hz
    have hl : |a+z.1| ≤ 2 * |x.2| := by
      have ht' : |z.1| ≤ ‖z‖ := norm_fst_le z
      rw [abs_of_pos hy]
      linarith only [abs_add_le a z.1, abs_of_nonneg ha.1, ha.2,h _ hx, h0, ht',hz]
    have hr := ht.2 (a+z.1) x.2 z.2 hl
    rw [abs_of_pos hy] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left (norm_snd_le z) (zero_le_one.trans hk))

end LogEuler.Plane.Feed

