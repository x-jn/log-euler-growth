/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.HeatLipschitz
public import LogEuler.Slope
public import LogEuler.Gradient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The inverse logarithmic slope has a one-sided Lipschitz estimate. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace LogEuler.Plane

/-- The normalization by amplitude makes the estimates covariant under
rescaling the scalar and time by reciprocal factors. -/
def level (A : ℝ) (g : Field) : ℝ := 1 + log (max 1 (slope g / A))

theorem level_ge (A : ℝ) (g : Field) : 1 ≤ level A g :=
  le_add_of_nonneg_right (log_nonneg (le_max_left _ _))

theorem level_pos (A : ℝ) (g : Field) : 0 < level A g :=
  zero_lt_one.trans_le (level_ge A g)

theorem level_slope {A : ℝ} (hA : 0 < A) (g : Field) :
    slope g ≤ A * exp (level A g - 1) := by
  unfold level
  rw [add_sub_cancel_left, exp_log (by positivity), mul_comm]
  exact (div_le_iff₀ hA).mp (le_max_right _ _)

private theorem reciprocal_estimate {H D : ℝ → ℝ} {T C : ℝ}
    (hc : ContinuousOn H (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < H t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt H (D t) t)
    (hb : ∀ t ∈ Ioo 0 T, D t ≤ C*(H t)^2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (H 0)⁻¹ - C * t ≤ (H t)⁻¹ := by
  rcases ht.1.eq_or_lt with hz | hz
  · rw [← hz, mul_zero, sub_zero]
  let F := fun s => (H s)⁻¹
  let G := fun s => -D s / (H s)^2
  have hf : ContinuousOn F (Icc 0 t) :=
    (hc.inv₀ (fun u hu => (hp u hu).ne')).mono (Icc_subset_Icc_right ht.2)
  have hg (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt F (G s) s := by
    have hs' : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le ht.2⟩
    exact (hd s hs').inv (hp s (Ioo_subset_Icc_self hs')).ne'
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope F G hz hf hg
  have hs' : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le ht.2⟩
  have hle : -C ≤ G s := by
    rw [show G s = -D s / (H s)^2 from rfl,
      le_div_iff₀ (sq_pos_of_pos (hp s (Ioo_subset_Icc_self hs'))), neg_mul]
    exact neg_le_neg (hb s hs')
  have hdiff : -C*t ≤ F t - F 0 := by
    rw [← (eq_div_iff (sub_ne_zero.mpr hz.ne')).mp he, sub_zero]
    exact mul_le_mul_of_nonneg_right hle hz.le
  unfold F at hdiff
  linarith

variable {f : Field} {T A : ℝ} {θ : History} {u : ℝ → Point → Point}

theorem Closed.log_lip (h : Closed single f T θ u) (hA : 0 < A)
    (hb : ∀ x, |f x| ≤ A) {t : ℝ} (ht : t ∈ Icc 0 T) (x y : Point) :
    ‖u t x - u t y‖ ≤ logConst * A * (level A (θ t))^2 * ‖x-y‖ := by
  have hg := h.rapid_at ht
  apply (h.2.2.2.2.2 t ht).2.1.single_lipschitz hg hA.le
    (le_max_left (1:ℝ) (slope (θ t) / A)) ((h.bound_iff ht hA.le).mpr hb)
  intro z
  refine (hg.le_slope z).trans ?_
  rw [mul_comm]
  exact (div_le_iff₀ hA).mp (le_max_right _ _)

theorem Closed.log_reciprocal (h : Closed single f T θ u) (hA : 0 < A)
    (hb : ∀ x, |f x| ≤ A) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (level A f)⁻¹ - logConst * A * t ≤ (level A (θ t))⁻¹ := by
  let D := fun r => logConst * A * (level A (θ r))^2
  have hD : ContinuousOn D (Icc 0 T) := by
    have hl : ContinuousOn (fun r => level A (θ r)) (Icc 0 T) :=
      continuousOn_const.add
        ((show ContinuousOn (fun r => max 1 (slope (θ r) / A)) (Icc 0 T) by
          have := h.continuous_slope
          fun_prop).log
          (fun _ _ => (zero_lt_one.trans_le (le_max_left _ _)).ne'))
    exact continuousOn_const.mul (hl.pow 2)
  let H := fun r => level A f + ∫ s in (0:ℝ)..r, D s
  have hc : ContinuousOn H (Icc 0 T) := by
    apply ContinuousOn.add continuousOn_const
    apply (intervalIntegral.continuousOn_primitive (μ := volume) hD.integrableOn_Icc).congr
    exact fun _ hr => intervalIntegral.integral_of_le hr.1
  have hder (r : ℝ) (hr : r ∈ Ioo 0 T) : HasDerivAt H (D r) r := by
    apply HasDerivAt.const_add
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.1.le]
      exact hD.mono (Icc_subset_Icc_right hr.2.le)
    · exact (hD.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr
    · exact hD.continuousAt (Icc_mem_nhds hr.1 hr.2)
  have hupper (r : ℝ) (hr : r ∈ Icc 0 T) : level A (θ r) ≤ H r := by
    have hn : 0 ≤ ∫ s in (0:ℝ)..r, D s := by
      have hC := logConst_pos
      exact intervalIntegral.integral_nonneg hr.1 fun s _ => by unfold D; positivity
    have h1 : 1 ≤ H r := (level_ge A f).trans (le_add_of_nonneg_right hn)
    have hfi : Rapid f := by simpa only [h.2.1] using h.rapid_at ⟨le_rfl,h.1.le⟩
    have hgrad := h.gradient_growth_integral
      (M := A * exp (level A f - 1)) (by positivity) hD
      (fun x => (hfi.le_slope x).trans (level_slope hA f))
      (fun _ hu => h.log_lip hA hb (Ioo_subset_Icc_self hu)) r hr
    have hs : slope (θ r) ≤ A * exp (H r - 1) := by
      rw [show H r - 1 = level A f - 1 + ∫ s in (0:ℝ)..r, D s by unfold H; ring,
          exp_add, ← mul_assoc]
      exact slope_le hgrad
    have hlog : log (max 1 (slope (θ r) / A)) ≤ H r - 1 := by
      apply (log_le_iff_le_exp (by positivity)).mpr
      refine max_le (one_le_exp (sub_nonneg.mpr h1)) ((div_le_iff₀ hA).mpr ?_)
      rwa [mul_comm]
    unfold level
    linarith
  have hp (r : ℝ) (hr : r ∈ Icc 0 T) := (level_pos A (θ r)).trans_le (hupper r hr)
  have hC := logConst_pos
  have hbound (r : ℝ) (hr : r ∈ Ioo 0 T) : D r ≤ logConst*A*(H r)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (level_pos A _).le
      (hupper r (Ioo_subset_Icc_self hr)) _) (by positivity)
  have hrec := reciprocal_estimate hc hp hder hbound ht
  rw [show H 0 = level A f by simp [H]] at hrec
  exact hrec.trans (inv_anti₀ (level_pos A _) (hupper t ht))

end LogEuler.Plane
