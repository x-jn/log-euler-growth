/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Higher.Core

/-! Convolution and translation for signed higher heat profiles on the plane. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Real
namespace LogEuler.Plane.Higher

variable {n : ℕ} {C : ℝ}

private theorem translate_slice (n : ℕ) (f : Field) (h : ℝ) (x : Point) :
    slice n f h x = ∫ z, f (x - z) • profile n h z := by
  have he (F : Point → Point) : (∫ z, F (x - z)) = ∫ z, F z := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact integral_sub_left_eq_self F _ x
  unfold slice
  rw [← he (fun z => f z • profile n h (x - z))]
  simp_rw [sub_sub_cancel]

/-- The half-order moment gives absolute integrability in both the
spatial and heat variables. No sign of the profile is assumed. -/
private theorem profile_product (hC : 1 ≤ C) (ha : Measurable (Function.uncurry (profile n)))
    (hs : ∀ h : ℝ, 0 < h → Size (profile n h) h C)
    {m : ℝ → ℝ} {μ : Measure ℝ} (hm : Law n m μ)
    (hi : Integrable (fun h : ℝ => h ^ ((1/2 : ℝ) - 1)) μ) :
    Integrable (Function.uncurry (profile n)) (μ.prod volume) := by
  have ha' : AEStronglyMeasurable (Function.uncurry (profile n)) (μ.prod volume) :=
    ha.aestronglyMeasurable
  refine (integrable_prod_iff ha').mpr ⟨?_, ?_⟩
  · filter_upwards [hm.1] with h hh
    exact (hs h hh).1
  · refine (hi.const_mul C).mono ha'.norm.integral_prod_right' ?_
    filter_upwards [hm.1] with h hh
    have hc := zero_lt_one.trans_le hC
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      Real.norm_of_nonneg (show 0 ≤ C * h ^ ((1/2 : ℝ) - 1) by positivity),
      show (1/2 : ℝ) - 1 = -(1/2 : ℝ) by norm_num, rpow_neg hh.le, ← sqrt_eq_rpow,
      ← div_eq_mul_inv]
    exact (hs h hh).2.1

private theorem weighted_product (hC : 1 ≤ C) (ha : Measurable (Function.uncurry (profile n)))
    (hs : ∀ h : ℝ, 0 < h → Size (profile n h) h C)
    {m : ℝ → ℝ} {μ : Measure ℝ} (hm : Law n m μ)
    (hi : Integrable (fun h : ℝ => h ^ ((1/2 : ℝ) - 1)) μ)
    {f : Field} (hf : Rapid f) (x : Point) :
    Integrable (Function.uncurry (fun h z => f (x - z) • profile n h z)) (μ.prod volume) := by
  obtain ⟨B, hb⟩ := hf.2 0 0
  have hc : Continuous (fun p : ℝ × Point => f (x - p.2)) :=
    hf.1.continuous.comp (continuous_const.sub continuous_snd)
  refine (profile_product hC ha hs hm hi).bdd_smul B hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun p => by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hb (x - p.2)

/-- Both outer integrands of the mixture identity are integrable. -/
theorem kernel_mixture_integrable (hC : 1 ≤ C)
    (ha : Measurable (Function.uncurry (profile n)))
    (hs : ∀ h : ℝ, 0 < h → Size (profile n h) h C)
    {m : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ] (hm : Law n m μ)
    (hi : Integrable (fun h : ℝ => h ^ ((1/2 : ℝ) - 1)) μ)
    {f : Field} (hf : Rapid f) (x : Point) :
    Integrable (fun t => slice n f t x) μ ∧ Integrable (fun z => f (x - z) • kernel n μ z) := by
  have hp := weighted_product hC ha hs hm hi hf x
  exact ⟨hp.integral_prod_left.congr (Eventually.of_forall fun t =>
    (translate_slice n f t x).symm), hp.integral_prod_right.congr (Eventually.of_forall fun z =>
    integral_smul (μ := μ) (f (x - z)) (fun t => profile n t z))⟩

/-- Absolute Fubini identifies the signed mixture with convolution
against a single L¹ kernel, also for laws of infinite total mass. -/
theorem kernel_l1 (hC : 1 ≤ C) (ha : Measurable (Function.uncurry (profile n)))
    (hs : ∀ h : ℝ, 0 < h → Size (profile n h) h C)
    {m : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ] (hm : Law n m μ)
    (hi : Integrable (fun h : ℝ => h ^ ((1/2 : ℝ) - 1)) μ) :
    Integrable (kernel n μ) ∧ ∀ {f : Field}, Rapid f → ∀ x : Point,
      (∫ t, slice n f t x ∂μ) = ∫ z, f (x - z) • kernel n μ z := by
  refine ⟨(profile_product hC ha hs hm hi).integral_prod_right, ?_⟩
  intro f hf x
  calc
    _ = ∫ t, (∫ z, f (x - z) • profile n t z) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun t => translate_slice n f t x)
    _ = ∫ z, ∫ t, f (x - z) • profile n t z ∂μ :=
      integral_integral_swap (weighted_product hC ha hs hm hi hf x)
    _ = _ := by simp_rw [integral_smul]; rfl

/-- One estimate shifts the scalar, the other shifts the spatial profile.
Only the given time slice enters these bounds. -/
theorem slice_lip_fine (hC : 1 ≤ C)
    (hs : ∀ h : ℝ, 0 < h → Size (profile n h) h C)
    {f : Field} {A M h : ℝ} (hf : Rapid f) (hA : 0 ≤ A) (hM : 1 ≤ M)
    (hf0 : ∀ z, |f z| ≤ A) (hf1 : ∀ z, ‖fderiv ℝ f z‖ ≤ A * M) (hh : 0 < h)
    (x y : Point) :
    ‖slice n f h x - slice n f h y‖ ≤ (A * ‖x - y‖) * (C * min (M / √h) (1 / h)) := by
  obtain ⟨hi, hm, hd⟩ := hs h hh
  have hc := zero_lt_one.trans_le hC
  have hM' := zero_lt_one.trans_le hM
  rw [mul_min_of_nonneg _ _ hc.le, mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have hp (v : Point) : Integrable (fun z => f (v - z) • profile n h z) :=
      hi.bdd_smul A
        (hf.1.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hf0 _)
    rw [translate_slice, translate_slice, ← integral_sub (hp x) (hp y)]
    calc
      _ ≤ ∫ z, (A * M * ‖x - y‖) * ‖profile n h z‖ := by
        refine norm_integral_le_of_norm_le (hi.norm.const_mul _) (Eventually.of_forall fun z => ?_)
        rw [← sub_smul, norm_smul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hsub := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => hf.1.differentiable (by simp) z) (fun z _ => hf1 z)
          (mem_univ (y - z)) (mem_univ (x - z))
        simpa only [sub_sub_sub_cancel_right] using hsub
      _ = A * M * ‖x - y‖ * (∫ z, ‖profile n h z‖) := integral_const_mul _ _
      _ ≤ A * M * ‖x - y‖ * (C / √h) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring
  · have hj (v : Point) : Integrable (fun z => profile n h (v - z)) := by
      rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
      exact hi.comp_sub_left v
    have hp (v : Point) : Integrable (fun z => f z • profile n h (v - z)) :=
      (hj v).bdd_smul A hf.1.continuous.aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hf0 _)
    unfold slice
    rw [← integral_sub (hp x) (hp y)]
    calc
      _ ≤ ∫ z, A * ‖profile n h (x - z) - profile n h (y - z)‖ := by
        refine norm_integral_le_of_norm_le (((hj x).sub (hj y)).norm.const_mul A)
          (Eventually.of_forall fun z => ?_)
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hf0 z) (norm_nonneg _)
      _ = A * ∫ z, ‖profile n h (x - z) - profile n h (y - z)‖ := integral_const_mul _ _
      _ ≤ A * (C / h * ‖x - y‖) := mul_le_mul_of_nonneg_left (hd x y) hA
      _ = _ := by ring

/-- Normalization for the existing interpolation inequality. -/
theorem slice_lip (hC : 1 ≤ C)
    (hs : ∀ h : ℝ, 0 < h → Size (profile n h) h C)
    {f : Field} {A M h : ℝ} (hf : Rapid f) (hA : 0 ≤ A) (hM : 1 ≤ M)
    (hf0 : ∀ z, |f z| ≤ A) (hf1 : ∀ z, ‖fderiv ℝ f z‖ ≤ A * M) (hh : 0 < h)
    (x y : Point) :
    ‖slice n f h x - slice n f h y‖ ≤
      (A * ‖x - y‖) * (C * min (2 * M / √h) (100 / h)) := by
  apply (slice_lip_fine hC hs hf hA hM hf0 hf1 hh x y).trans
  refine mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (min_le_min ?_ ?_) (zero_le_one.trans hC)) (by positivity)
  · exact div_le_div_of_nonneg_right (by linarith) (sqrt_nonneg _)
  · exact div_le_div_of_nonneg_right (by norm_num) hh.le

end LogEuler.Plane.Higher
