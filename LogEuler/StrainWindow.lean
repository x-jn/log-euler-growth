/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.StrainSlice
public import LogEuler.HeatWindow

/-! Oscillation of horizontal compression on a ball of radius R.
The estimate retains the logarithmic length of the scales between 1/M and R. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace LogEuler.Plane

def strainConst : ℝ := 10000 * (32 * exp 1)

theorem strainConst_pos : 0 < strainConst := by unfold strainConst; positivity

theorem Velocity.strain_window {f : Field} {u : Point → Point} {M R : ℝ}
    (hv : Velocity single f u) (hf : Rapid f) (hM : 1 ≤ M) (hR : 0 < R)
    (hMR : 1 ≤ M * R) (h0 : ∀ z, |f z| ≤ 1) (h1 : ∀ z, ‖fderiv ℝ f z‖ ≤ M)
    {x : Point} (hx : ‖x‖ ≤ R) :
    |-(fderiv ℝ u x (1,0)).1 - (-(fderiv ℝ u 0 (1,0)).1)| ≤
      strainConst * (1 + log M) * (1 + log (M * R)) := by
  obtain ⟨hi,he⟩ := (hf.translate x).compression_eq
  obtain ⟨hj,he'⟩ := hf.compression_eq
  rw [hv.translated_compression hf x, hv.fderiv_horizontal hf.moments,
    neg_neg, he, he', ← integral_sub hi hj, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ p in mixDomain, 10000 * heatWindow M R p := by
      have hw := heatWindow_integrable (zero_lt_one.trans_le hM) hR
      refine norm_integral_le_of_norm_le (hw.integrable.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
      rw [Real.norm_eq_abs, mixtureValue, mixtureValue, ← mul_sub, abs_mul,
        abs_of_pos (exp_pos _)]
      refine (mul_le_mul_of_nonneg_left
        (slice_displacement hf hM (mul_pos hp.1.1 hp.2) h0 h1 hx) (exp_pos _).le).trans_eq ?_
      unfold heatWindow
      ring
    _ = 10000 * (∫ p in mixDomain, heatWindow M R p) := integral_const_mul _ _
    _ ≤ 10000 * (32 * exp 1 * (1 + log M) * (1 + log (M * R))) :=
      mul_le_mul_of_nonneg_left (heat_window_bound hM hR hMR) (by norm_num)
    _ = _ := by unfold strainConst; ring

end LogEuler.Plane
