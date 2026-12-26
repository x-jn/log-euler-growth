/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Core
public import LogEuler.HeatLipschitz
public import LogEuler.Slope

/-! Pointwise speeds and the outer and inner ends of an active heat interval. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

variable {f : Field} {x : Point} {A h : ℝ}

theorem speed {u : Point → Point} (hv : Velocity single f u) (hf : Rapid f)
    (hA : 1 ≤ A) (h₀ : ∀ z, |f z| ≤ A) (x : Point) : ‖u x‖ ≤ 4 * √π * A := by
  rw [hv.single_kernel hf x]
  refine (norm_integral_le_of_norm_le (singleKernel_integrable.norm.const_mul A)
    (Eventually.of_forall fun z => ?_)).trans ?_
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h₀ _) (norm_nonneg _)
  · rw [integral_const_mul, mul_comm A]
    exact mul_le_mul_of_nonneg_right singleKernel_l1 (by linarith)

theorem slice_speed (_hf : Rapid f) (hA : 1 ≤ A) (h₀ : ∀ z, |f z| ≤ A)
    (hh : 0 < h) (x : Point) : ‖sliceV f h x‖ ≤ A * (2 / √h) := by
  rw [sliceV_trans hh]
  refine (norm_integral_le_of_norm_le ((velocityHeat_l1 hh).1.norm.const_mul A)
    (Eventually.of_forall fun z => ?_)).trans ?_
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h₀ _) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (velocityHeat_l1 hh).2 (by linarith)

theorem mixed_outer (hf : Rapid f) (hA : 1 ≤ A) (h₀ : ∀ z, |f z| ≤ A)
    (hh : 0 < h) {z w : Point} {R : ℝ} (hd : ‖z - w‖ ≤ R) :
    |physicalSlice (fun a => f (z + a)) h - physicalSlice (fun a => f (w + a)) h| ≤
      256 * A / h * min 1 (R / √h) := by
  have hpos := zero_lt_one.trans_le hA
  have hs := slice_displacement_between hf hh h₀ hf.le_slope z w
  simp only [le_min_iff] at hs
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  apply le_min
  · refine hs.2.1.trans ?_
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hh.le
    exact (div_le_iff₀ pi_pos).mpr (by nlinarith [two_le_pi])
  · refine hs.2.2.1.trans ?_
    calc
      _ ≤ 256 * A / (h * √h) * R :=
        mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by positivity))
          hd (norm_nonneg _) (by positivity)
      _ = _ := by ring

theorem ratio_bound {d r a b : ℝ} (hr : 0 < r) (hdr : d ≤ r) (hd : 0 < d)
    (h₁ : |a| ≤ b) : |a / r| ≤ b / d := by
  rw [abs_div, abs_of_pos hr]
  exact (div_le_div_of_nonneg_right h₁ hr.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans h₁) hd hdr)

end LogEuler.Plane.Feed

