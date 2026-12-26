/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Single
public import LogEuler.HeatInterpolation
public import LogEuler.HeatShift

/-! A logarithmic bound on the Lipschitz constant of the Fourier velocity. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Real
namespace LogEuler.Plane

def sliceV (f : Field) (h : ℝ) (x : Point) :=
  ∫ z, f z • heatVector h (x-z)

variable {f : Field} {u : Point → Point} {h M A : ℝ}

theorem sliceV_trans (hh : 0 < h) (f : Field) (x : Point) :
    sliceV f h x = ∫ z, f (x-z) • velocityHeat h z := by
  have he (F : Point → Point) : (∫ z, F (x-z)) = ∫ z, F z := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact integral_sub_left_eq_self F _ x
  unfold sliceV
  rw [← he (fun z => f z • heatVector h (x-z))]
  simp_rw [sub_sub_cancel, heatVector_eq_velocityHeat hh]

theorem sliceV_lip (hf : Rapid f) (hA : 0 ≤ A) (hM : 1 ≤ M)
    (hf0 : ∀ z, |f z| ≤ A) (hf1 : ∀ z, ‖fderiv ℝ f z‖ ≤ A*M)
    (hh : 0 < h) (x y : Point) :
    ‖sliceV f h x - sliceV f h y‖ ≤ (A * ‖x-y‖) * min (2*M / √h) (100 / h) := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have hi (v : Point) : Integrable (fun z => f (v-z) • velocityHeat h z) :=
      (velocityHeat_l1 hh).1.bdd_smul A
        (hf.1.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hf0 _)
    rw [sliceV_trans hh, sliceV_trans hh, ← integral_sub (hi x) (hi y)]
    calc
      _ ≤ ∫ z, (A*M*‖x-y‖) * ‖velocityHeat h z‖ := by
        refine norm_integral_le_of_norm_le ((velocityHeat_l1 hh).1.norm.const_mul _)
          (Eventually.of_forall fun z => ?_)
        rw [← sub_smul, norm_smul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hid := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => hf.1.differentiable (by simp) z) (fun z _ => hf1 z)
          (mem_univ (y-z)) (mem_univ (x-z))
        simpa only [sub_sub_sub_cancel_right] using hid
      _ = A*M*‖x-y‖ * (∫ z, ‖velocityHeat h z‖) := integral_const_mul _ _
      _ ≤ A*M*‖x-y‖ * (2 / √h) :=
        mul_le_mul_of_nonneg_left (velocityHeat_l1 hh).2 (by positivity)
      _ = _ := by ring
  · unfold sliceV
    rw [← integral_sub (heatVector_pair_integrable hf.integrable x hh)
      (heatVector_pair_integrable hf.integrable y hh)]
    have hij := (velocityHeat_shift_integrable hh x y).norm
    calc
      _ ≤ ∫ z, A * ‖velocityHeat h (x-z) - velocityHeat h (y-z)‖ := by
        refine norm_integral_le_of_norm_le (hij.const_mul A) (Eventually.of_forall fun z => ?_)
        rw [← smul_sub, norm_smul, heatVector_eq_velocityHeat hh, heatVector_eq_velocityHeat hh,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hf0 z) (norm_nonneg _)
      _ = A * ∫ z, ‖velocityHeat h (x-z) - velocityHeat h (y-z)‖ := integral_const_mul _ _
      _ ≤ A * (100/h * ‖x-y‖) := mul_le_mul_of_nonneg_left (velocityHeat_shift hh x y) hA
      _ = _ := by ring

/-- Universal coefficient. The order of growth is sharp, this constant need not be. -/
def logConst : ℝ := 400 * exp 1

theorem logConst_pos : 0 < logConst := by unfold logConst; positivity

theorem Velocity.single_lipschitz (hv : Velocity single f u) (hf : Rapid f)
    (hA : 0 ≤ A) (hM : 1 ≤ M) (hf0 : ∀ z, |f z| ≤ A)
    (hf1 : ∀ z, ‖fderiv ℝ f z‖ ≤ A*M) (x y : Point) :
    ‖u x - u y‖ ≤ logConst * A * (1 + log M)^2 * ‖x-y‖ := by
  let B := fun p : Point => exp (-p.2) * min (2*M / √(p.1*p.2)) (100 / (p.1*p.2))
  obtain ⟨hi,he⟩ := hv.single_heat hf x
  obtain ⟨hj,he'⟩ := hv.single_heat hf y
  rw [he,he',← integral_sub hi hj]
  calc
    _ ≤ ∫ p in mixDomain, (A * ‖x-y‖) * B p := by
      refine norm_integral_le_of_norm_le ((heat_min_mixture hM).1.integrable.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      unfold B
      rw [mul_left_comm (A * ‖x-y‖)]
      exact mul_le_mul_of_nonneg_left (sliceV_lip hf hA hM hf0 hf1
        (mul_pos hp.1.1 hp.2) x y) (exp_pos _).le
    _ = (A * ‖x-y‖) * ∫ p in mixDomain, B p := integral_const_mul _ _
    _ ≤ (A * ‖x-y‖) * (logConst * (1 + log M)^2) :=
      mul_le_mul_of_nonneg_left (heat_min_mixture hM).2 (by positivity)
    _ = _ := by ring

end LogEuler.Plane
