/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Translation
public import LogEuler.HeatWeight
public import LogEuler.MixedShift
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.MeanValue

/-! Horizontal strain at two points, before integration over the heat times. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Real
namespace LogEuler.Plane

variable {f : Field} {M A h : ℝ}

private theorem field_sub_le (hf : Rapid f) (h₁ : ∀ z, ‖fderiv ℝ f z‖ ≤ M) (x y : Point) :
    |f x - f y| ≤ M * ‖x - y‖ := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.1.differentiable (by simp) z) (fun z _ => h₁ z) (mem_univ y) (mem_univ x)

/-- At short times subtract the value at the center using zero mean. -/
theorem slice_centered_le (hf : Rapid f) (hh : 0 < h) (h₁ : ∀ z, ‖fderiv ℝ f z‖ ≤ M)
    (x : Point) : |physicalSlice (fun z => f (x + z)) h| ≤ M * (8 / √h) := by
  have hM := (norm_nonneg _).trans (h₁ x)
  have hi := (slice_identity (hf.translate x).integrable hh).1
  have he : physicalSlice (fun z => f (x + z)) h = ∫ z, (f (x + z) - f x) * mixedHeat h z := by
    simp_rw [sub_mul]
    rw [integral_sub hi ((mixedHeat_integrable hh).const_mul _),
      integral_const_mul, mixedHeat_mean_zero hh, mul_zero, sub_zero]
    rfl
  rw [he, ← Real.norm_eq_abs]
  obtain ⟨hw, hm⟩ := mixedHeat_weighted_l1 hh
  refine (norm_integral_le_of_norm_le (hw.const_mul M)
    (Eventually.of_forall fun z => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using field_sub_le hf h₁ (x + z) x) (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hm hM

/-- The scalar can also be kept fixed and the kernel translated instead. -/
theorem slice_shift_kernel (hf : Rapid f) (hh : 0 < h) (x : Point) :
    Integrable (fun z => f z * mixedHeat h (z - x)) ∧
    physicalSlice (fun z => f (x + z)) h = ∫ z, f z * mixedHeat h (z - x) := by
  let G (z : Point) := f (x + z) * mixedHeat h z
  have hi : Integrable G := (slice_identity (hf.translate x).integrable hh).1
  have he : (fun z => f z * mixedHeat h (z - x)) = fun z => G (z - x) := by
    funext z
    simp [G, show x + (z - x) = z by abel]
  change Integrable (fun z => f z * mixedHeat h (z - x)) ∧ (∫ z, G z) = _
  rw [he, Measure.volume_eq_prod ℝ ℝ]
  rw [Measure.volume_eq_prod ℝ ℝ] at hi
  exact ⟨hi.comp_sub_right x, (integral_sub_right_eq_self G x).symm⟩

private theorem slice_mass_le (hf : Rapid f) (hh : 0 < h) (x y : Point)
    {B : ℝ} (hb : ∀ z, |f (x + z) - f (y + z)| ≤ B) :
    |physicalSlice (fun z => f (x + z)) h - physicalSlice (fun z => f (y + z)) h| ≤
      B * (1 / (π * h)) := by
  unfold physicalSlice
  rw [← integral_sub (slice_identity (hf.translate x).integrable hh).1
    (slice_identity (hf.translate y).integrable hh).1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((mixedHeat_integrable hh).abs.const_mul B)
    (Eventually.of_forall fun z => ?_)).trans_eq ?_
  · rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)
  · rw [integral_const_mul, mixedHeat_mass hh]

/-- Four regimes for the heat slice. The last estimate keeps the small factor
`M * ‖x - y‖` even when the observation scale is below the inverse gradient. -/
theorem slice_displacement_between (hf : Rapid f) (hh : 0 < h)
    (h₀ : ∀ z, |f z| ≤ A) (h₁ : ∀ z, ‖fderiv ℝ f z‖ ≤ M) (x y : Point) :
    |physicalSlice (fun z => f (x + z)) h - physicalSlice (fun z => f (y + z)) h| ≤
      min (16 * M / √h) (min (2 * A / (π * h))
        (min (192 * A / (h * √h) * ‖x - y‖) (M * ‖x - y‖ / (π * h)))) := by
  refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
  · exact (abs_sub _ _).trans ((add_le_add (slice_centered_le hf hh h₁ x)
      (slice_centered_le hf hh h₁ y)).trans_eq (by ring))
  · refine (slice_mass_le hf hh x y (B := 2 * A) (fun z => ?_)).trans_eq (by ring)
    exact (abs_sub _ _).trans ((add_le_add (h₀ _) (h₀ _)).trans_eq (two_mul _).symm)
  · have hA := (abs_nonneg _).trans (h₀ x)
    obtain ⟨ix, ex⟩ := slice_shift_kernel hf hh x
    obtain ⟨iy, ey⟩ := slice_shift_kernel hf hh y
    rw [ex, ey, ← integral_sub ix iy, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((mixedHeat_shift_integrable hh x y).const_mul A)
      (Eventually.of_forall fun z => ?_)).trans ?_
    · rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (h₀ z) (abs_nonneg _)
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (mixedHeat_shift_le hh x y) hA).trans_eq (by ring)
  · refine (slice_mass_le hf hh x y (B := M * ‖x - y‖) (fun z => ?_)).trans_eq (by ring)
    simpa only [add_sub_add_right_eq_sub] using field_sub_le hf h₁ (x + z) (y + z)

/-- Three-scale form used with the time-mixture bound. -/
theorem slice_displacement {R : ℝ} (hf : Rapid f) (hM : 1 ≤ M)
    (hh : 0 < h) (h0 : ∀ z, |f z| ≤ 1) (h1 : ∀ z, ‖fderiv ℝ f z‖ ≤ M)
    {x : Point} (hx : ‖x‖ ≤ R) :
    |physicalSlice (fun z => f (x + z)) h - physicalSlice f h| ≤
      10000 / h * min (M * √h) (min 1 (R / √h)) := by
  have hs := slice_displacement_between hf hh h0 h1 x 0
  simp only [zero_add, sub_zero, mul_one, le_min_iff] at hs
  rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
  refine le_min (hs.1.trans ?_) (le_min (hs.2.1.trans ?_) (hs.2.2.1.trans ?_))
  · have hp := sqrt_pos.mpr hh
    calc
      _ = 16 / h * (M * √h) := by field_simp; rw [Real.sq_sqrt hh.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) hh.le) (by positivity)
  · rw [mul_one, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ pi_pos).mpr (by linarith [two_le_pi])) hh.le
  · refine (mul_le_mul (div_le_div_of_nonneg_right (by norm_num : (192 : ℝ) ≤ 10000)
      (by positivity : 0 ≤ h * √h)) hx (norm_nonneg _) (by positivity)).trans_eq ?_
    ring

end LogEuler.Plane
