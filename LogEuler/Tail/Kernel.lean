/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Laplace.Convolution
public import LogEuler.Tail.HeatSize

/-! Heat representations with a finite negative moment but possibly divergent
unweighted kernel mass. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real
namespace LogEuler.Plane
open Picard.Tail

variable {m : ℝ → ℝ} {μ : Measure ℝ} {s : ℝ}

private theorem kernel_joint_meas :
    Measurable (fun p : ℝ × Point => velocityHeat p.1 p.2) := by
  unfold velocityHeat sq
  fun_prop

private theorem heat_weight_nonneg {R : ℝ} (hR : 1 ≤ R) (z : Point) :
    0 ≤ weightR R z := by
  exact inv_nonneg.mpr (pow_nonneg
    (add_nonneg zero_le_one (div_nonneg (norm_nonneg _) (zero_le_one.trans hR))) _)

private theorem weight_cont {R : ℝ} (hR : 1 ≤ R) (x : Point) :
    Continuous (fun z => weightR R (x-z)) := by
  have hR' := zero_lt_one.trans_le hR
  unfold weightR
  fun_prop (disch := intros; positivity)

private theorem weighted_joint (hm : HeatLaw m μ)
    (hs : 1/2 ≤ s) (hs' : s ≤ 1) (hi : Integrable (fun h => h^(-s)) μ)
    {R : ℝ} (hR : 1 ≤ R) (x : Point) :
    Integrable (Function.uncurry (fun h z => weightR R (x-z) * ‖velocityHeat h z‖))
      (μ.prod volume) := by
  have ha : AEStronglyMeasurable
      (Function.uncurry (fun h z => weightR R (x-z) * ‖velocityHeat h z‖))
      (μ.prod volume) :=
    ((weight_cont hR x).comp continuous_snd).aestronglyMeasurable.mul
      kernel_joint_meas.aestronglyMeasurable.norm
  refine (integrable_prod_iff ha).mpr ⟨?_, ?_⟩
  · filter_upwards [hm.1] with h hh
    exact (weighted_heat_size hh hR hs hs' x).1
  · refine (hi.const_mul (heatWeightConstant * R)).mono' ha.norm.integral_prod_right' ?_
    filter_upwards [hm.1] with h hh
    change ‖∫ z, ‖weightR R (x-z) * ‖velocityHeat h z‖‖‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq ?_) (weighted_heat_size hh hR hs hs' x).2
    apply integral_congr_ae
    exact Eventually.of_forall fun z =>
      Real.norm_of_nonneg (mul_nonneg (heat_weight_nonneg hR _) (norm_nonneg _))

private theorem heat_small_bound {q h : ℝ} (hq : 0 < q) (hh : 0 < h) :
    exp (-q / (4*h)) / (8*π*h^2) ≤ 4 / (π*q^2) := by
  have he := Real.pow_div_factorial_le_exp (q / (4*h)) (by positivity) 2
  norm_num at he
  rw [neg_div, exp_neg]
  calc
    _ ≤ ((q / (4*h)) ^ 2 / 2)⁻¹ / (8*π*h^2) :=
      div_le_div_of_nonneg_right (by
        simpa only [one_div] using one_div_le_one_div_of_le (by positivity) he) (by positivity)
    _ = _ := by field_simp; ring

private theorem heat_point_fixed {h : ℝ} (hh : 0 < h) (z : Point) :
    ‖velocityHeat h z‖ ≤ 4 / (π * sq z ^ 2) * ‖(z.2,-z.1)‖ := by
  rw [velocityHeat, norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases (sq_nn z).eq_or_lt with hz | hz
  · have h₁ : z.1 = 0 := by unfold sq at hz; nlinarith [sq_nonneg z.2]
    have h₂ : z.2 = 0 := by unfold sq at hz; nlinarith [sq_nonneg z.1]
    simp [h₁,h₂,Prod.norm_def]
  exact mul_le_mul_of_nonneg_right (heat_small_bound hz hh) (norm_nonneg _)

private theorem heat_point_majorant {h : ℝ} (hh : 0 < h) (z : Point)
    (hs : 1/2 ≤ s) (hs' : s ≤ 1) :
    ‖velocityHeat h z‖ ≤ max (4 / (π * sq z ^ 2) * ‖(z.2,-z.1)‖) 1 * h^(-s) := by
  rcases le_total h 1 with ht | ht
  · have hge : 1 ≤ h^(-s) := by
      simpa only [rpow_zero] using
        rpow_le_rpow_of_exponent_ge hh ht (show -s ≤ 0 by linarith)
    exact ((heat_point_fixed hh z).trans (le_max_left _ 1)).trans
      (le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) hge)
  · refine (velocityHeat_sup hh z).trans ?_
    have hb : 1 / h ≤ h^(-s) := by
      rw [one_div, ← rpow_neg_one]
      exact rpow_le_rpow_of_exponent_le ht (neg_le_neg hs')
    exact (one_div_le_one_div_of_le hh (le_mul_of_one_le_right hh.le
      (Real.one_le_sqrt.mpr ht))).trans
      (hb.trans (le_mul_of_one_le_left (by positivity) (le_max_right _ _)))

/-- Absolute convergence of the defining vector integral holds at every
spatial point, including zero. -/
theorem HeatLaw.tail_kernel_point_integrable (hm : HeatLaw m μ)
    (hs : 1/2 ≤ s) (hs' : s ≤ 1) (hi : Integrable (fun h => h^(-s)) μ) (z : Point) :
    Integrable (fun h => velocityHeat h z) μ := by
  have ha : Measurable (fun h => velocityHeat h z) :=
    kernel_joint_meas.comp (f := fun h => (h,z)) (measurable_id.prodMk measurable_const)
  refine (hi.const_mul (max (4 / (π * sq z ^ 2) * ‖(z.2,-z.1)‖) 1)).mono'
    ha.aestronglyMeasurable ?_
  filter_upwards [hm.1] with h hh
  exact heat_point_majorant hh z hs hs'

variable [SFinite μ]

/-- A finite negative moment gives a spatially uniform translated weighted
estimate. The total mass of the heat law and the unweighted L¹ norm of the
kernel may both be infinite. -/
theorem HeatLaw.tail_kernel (hm : HeatLaw m μ)
    (hs : 1/2 ≤ s) (hs' : s ≤ 1) (hi : Integrable (fun h => h^(-s)) μ) :
    ∃ C : ℝ, 1 ≤ C ∧ KernelBound (heatKernel μ) C := by
  have hm' : AEStronglyMeasurable (heatKernel μ) volume := by
    have hr : AEStronglyMeasurable (fun p : Point × ℝ => velocityHeat p.2 p.1)
        (volume.prod μ) := (kernel_joint_meas.comp measurable_swap).aestronglyMeasurable
    exact hr.integral_prod_right'
  let B := heatWeightConstant * ∫ h, h^(-s) ∂μ
  refine ⟨max 1 B, le_max_left _ _, hm', ?_⟩
  intro R hR x
  have hp := weighted_joint hm hs hs' hi hR x
  let g := fun z => weightR R (x-z) * ‖heatKernel μ z‖
  have hg (z : Point) :
      g z ≤ ∫ h, weightR R (x-z) * ‖velocityHeat h z‖ ∂μ := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_integral_le_integral_norm (μ := μ) (fun h => velocityHeat h z))
      (heat_weight_nonneg hR _)
  have hgi : Integrable g := by
    refine hp.integral_prod_right.mono'
      ((weight_cont hR x).aestronglyMeasurable.mul hm'.norm) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (show 0 ≤ g z from
      mul_nonneg (heat_weight_nonneg hR _) (norm_nonneg _))]
    exact hg z
  refine ⟨hgi, ?_⟩
  calc
    _ ≤ ∫ z, ∫ h, weightR R (x-z) * ‖velocityHeat h z‖ ∂μ :=
      integral_mono hgi hp.integral_prod_right hg
    _ = ∫ h, (∫ z, weightR R (x-z) * ‖velocityHeat h z‖) ∂μ :=
      (integral_integral_swap hp).symm
    _ ≤ ∫ h, heatWeightConstant * R * h^(-s) ∂μ := by
      refine integral_mono_ae hp.integral_prod_left (hi.const_mul _) ?_
      filter_upwards [hm.1] with h hh
      exact (weighted_heat_size hh hR hs hs' x).2
    _ = B * R := by rw [integral_const_mul]; unfold B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hR)

omit [SFinite μ] in
private theorem tail_fubini (hm : HeatLaw m μ)
    (hs : 1/2 ≤ s) (hs' : s ≤ 1) (hi : Integrable (fun h => h^(-s)) μ)
    {f : Field} (hf : Rapid f) (x : Point) :
    Integrable (Function.uncurry (fun h z => f (x-z) • velocityHeat h z))
      (μ.prod volume) := by
  obtain ⟨C, hc⟩ := hf.2 4 0
  have hdecay (y : Point) : ‖f y‖ ≤ C * weight y := by
    rw [weight_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    simpa only [norm_iteratedFDeriv_zero] using hc y
  have ha : Continuous (fun p : ℝ × Point => f (x-p.2)) :=
    hf.1.continuous.comp (continuous_const.sub continuous_snd)
  refine ((weighted_joint hm hs hs' hi le_rfl x).const_mul C).mono'
    (ha.aestronglyMeasurable.smul kernel_joint_meas.aestronglyMeasurable) ?_
  filter_upwards with p
  change ‖f (x-p.2) • velocityHeat p.1 p.2‖ ≤ C * (weight (x-p.2) * ‖velocityHeat p.1 p.2‖)
  rw [norm_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hdecay _) (norm_nonneg _)

/-- Both integrals in the heat law convolution formula converge absolutely
even when the kernel is only controlled in weighted spaces. -/
theorem HeatLaw.tail_convolution_integrable (hm : HeatLaw m μ)
    (hs : 1/2 ≤ s) (hs' : s ≤ 1) (hi : Integrable (fun h => h^(-s)) μ)
    {f : Field} (hf : Rapid f) (x : Point) :
    Integrable (fun h => sliceV f h x) μ ∧
      Integrable (fun z => f (x-z) • heatKernel μ z) := by
  have hp := tail_fubini hm hs hs' hi hf x
  constructor
  · refine hp.integral_prod_left.congr ?_
    filter_upwards [hm.1] with h hh
    exact (sliceV_trans hh f x).symm
  · refine hp.integral_prod_right.congr ?_
    exact Eventually.of_forall fun z =>
      integral_smul (μ := μ) (f (x-z)) (fun h => velocityHeat h z)

/-- The velocity is the convolution against the same heat kernel, without
any low-frequency modification. -/
theorem HeatLaw.tail_convolution (hm : HeatLaw m μ)
    (hs : 1/2 ≤ s) (hs' : s ≤ 1) (hi : Integrable (fun h => h^(-s)) μ)
    {f : Field} (hf : Rapid f) (x : Point) :
    (∫ t, sliceV f t x ∂μ) = ∫ z, f (x-z) • heatKernel μ z := by
  calc
    _ = ∫ h, (∫ z, f (x-z) • velocityHeat h z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hm.1] with h hh
      exact sliceV_trans hh f x
    _ = ∫ z, ∫ h, f (x-z) • velocityHeat h z ∂μ :=
      integral_integral_swap (tail_fubini hm hs hs' hi hf x)
    _ = _ := by simp_rw [integral_smul]; rfl

end LogEuler.Plane
