/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Laplace.Core
public import LogEuler.HeatLipschitz

/-! Integrable convolution kernels from heat laws of possibly infinite mass. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real
namespace LogEuler.Plane

variable {m : ℝ → ℝ} {μ : Measure ℝ}

/-- The heat-time / space product is integrable even when the heat law
has infinite total mass. Only the weighted moment enters the estimate. -/
theorem HeatLaw.kernel_product_integrable (hm : HeatLaw m μ)
    (hi : Integrable (fun h => 2 / √h) μ) :
    Integrable (Function.uncurry velocityHeat) (μ.prod volume) := by
  have ha : AEStronglyMeasurable (Function.uncurry velocityHeat) (μ.prod volume) := by
    change AEStronglyMeasurable (fun p : ℝ × Point => velocityHeat p.1 p.2) _
    unfold velocityHeat sq
    fun_prop
  refine (integrable_prod_iff ha).mpr ⟨?_, ?_⟩
  · filter_upwards [hm.1] with h hh
    exact (velocityHeat_l1 hh).1
  · refine hi.mono' ha.norm.integral_prod_right' ?_
    filter_upwards [hm.1] with h hh
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (velocityHeat_l1 hh).2

private theorem weighted_heat_product (hm : HeatLaw m μ)
    (hi : Integrable (fun h => 2 / √h) μ) {f : Field} (hf : Rapid f) (x : Point) :
    Integrable (Function.uncurry (fun h z => f (x-z) • velocityHeat h z))
      (μ.prod volume) := by
  obtain ⟨C,hC⟩ := hf.2 0 0
  have hc : Continuous (fun p : ℝ × Point => f (x - p.2)) :=
    hf.1.continuous.comp (continuous_const.sub continuous_snd)
  refine (hm.kernel_product_integrable hi).bdd_smul C hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun p => by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hC (x-p.2)

variable [SFinite μ]

/-- The whole-plane convolution kernel is absolutely integrable. -/
theorem HeatLaw.kernel_l1 (hm : HeatLaw m μ) (hi : Integrable (fun h => 2 / √h) μ) :
    Integrable (heatKernel μ) ∧ (∫ z, ‖heatKernel μ z‖) ≤ heatMass μ := by
  have hp := hm.kernel_product_integrable hi
  have hk : Integrable (heatKernel μ) := hp.integral_prod_right
  have hn : Integrable (Function.uncurry (fun h z => ‖velocityHeat h z‖))
      (μ.prod volume) := hp.norm
  refine ⟨hk, ?_⟩
  calc
    _ ≤ ∫ z, ∫ h, ‖velocityHeat h z‖ ∂μ :=
      integral_mono hk.norm hp.integral_norm_prod_right
        (fun z => norm_integral_le_integral_norm (fun h => velocityHeat h z))
    _ = ∫ h, ∫ z, ‖velocityHeat h z‖ ∂volume ∂μ := (integral_integral_swap hn).symm
    _ ≤ heatMass μ := by
      refine integral_mono_ae hp.integral_norm_prod_left hi ?_
      filter_upwards [hm.1] with h hh
      exact (velocityHeat_l1 hh).2

/-- Both outer integrands in the convolution formula are integrable. -/
theorem HeatLaw.convolution_integrable (hm : HeatLaw m μ)
    (hi : Integrable (fun h => 2 / √h) μ) {f : Field} (hf : Rapid f) (x : Point) :
    Integrable (fun h => sliceV f h x) μ ∧
      Integrable (fun z => f (x-z) • heatKernel μ z) := by
  have hw := weighted_heat_product hm hi hf x
  constructor
  · refine hw.integral_prod_left.congr ?_
    filter_upwards [hm.1] with h hh
    exact (sliceV_trans hh f x).symm
  · refine hw.integral_prod_right.congr ?_
    exact Eventually.of_forall fun z =>
      integral_smul (μ := μ) (f (x-z)) (fun h => velocityHeat h z)

/-- Absolute Fubini for the heat representation and the original spatial
convolution, with no assumption of finite mass of the representing measure. -/
theorem HeatLaw.convolution (hm : HeatLaw m μ) (hi : Integrable (fun h => 2 / √h) μ)
    {f : Field} (hf : Rapid f) (x : Point) :
    (∫ t, sliceV f t x ∂μ) = ∫ z, f (x-z) • heatKernel μ z := by
  calc
    _ = ∫ h, (∫ z, f (x-z) • velocityHeat h z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hm.1] with h hh
      exact sliceV_trans hh f x
    _ = ∫ z, ∫ h, f (x-z) • velocityHeat h z ∂μ :=
      integral_integral_swap (weighted_heat_product hm hi hf x)
    _ = _ := by simp_rw [integral_smul]; rfl

end LogEuler.Plane
