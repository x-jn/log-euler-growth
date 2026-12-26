/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Radial
public import LogEuler.All.Cross
public import LogEuler.HeatWeight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Absolute integrability of centered mixed derivatives

The scalar vanishes at the center. Its linear bound near the center gives an
integrable short-time cost, and its uniform bound controls the long-time tail.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
namespace LogEuler.Plane.Higher

private theorem mixed_eq_cross {t : ℝ} (ht : 0 < t) (z : Point) :
    mixedHeat t z = crossHeat 0 t z := by
  by_cases hs : sq z = 0
  · have hx : z.1 = 0 := by unfold sq at hs; nlinarith [sq_nonneg z.2]
    simp [crossHeat, mixedHeat, hx]
  have he : -(1 / (t * (4 / sq z))) = -sq z / (4 * t) := by field_simp
  rw [crossHeat, radial, scale, he, mixedHeat]
  field_simp

/-- Domination by a mixed heat derivative at twice the time.
The estimate is valid on both axes and at the origin. -/
theorem crossHeat_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h →
    ∀ z : Point, |crossHeat n h z| ≤ C * |mixedHeat (2*h) z| := by
  obtain ⟨C, hC, hb⟩ := radial_bound n
  refine ⟨C, hC, fun h hh z => ?_⟩
  rw [mixed_eq_cross (by positivity : 0 < 2*h)]
  by_cases hz : sq z = 0
  · simp [crossHeat, scale, hz]
  have hp : 0 < h * scale z := mul_pos hh (div_pos (by norm_num) (lt_of_le_of_ne
    (sq_nn z) (Ne.symm hz)))
  rw [crossHeat, crossHeat, abs_mul, abs_mul, mul_assoc 2 h (scale z), mul_left_comm C]
  refine mul_le_mul_of_nonneg_left ((hb _ hp).trans ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left (le_abs_self _) hC.le

private theorem centered_bounds {f : Field} (hf : Rapid f) (hz : f 0 = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ z, |f z| ≤ B) ∧ ∀ z, |f z| ≤ B * ‖z‖ := by
  obtain ⟨A, ha⟩ := hf.2 0 0
  obtain ⟨D, hd⟩ := hf.2 0 1
  have ha' (z : Point) : |f z| ≤ A := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using ha z
  have hd' (z : Point) : ‖fderiv ℝ f z‖ ≤ D := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_one] using hd z
  refine ⟨max A D, ((abs_nonneg _).trans (ha' 0)).trans (le_max_left _ _),
    fun z => (ha' z).trans (le_max_left _ _), fun z => ?_⟩
  have h := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf.1.differentiable (by simp) x) (fun x _ => hd' x)
    (mem_univ (0 : Point)) (mem_univ z)
  rw [hz, sub_zero, sub_zero, Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private theorem mixed_slice_le {f : Field} (hf : Rapid f) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z, |f z| ≤ B) (hd : ∀ z, |f z| ≤ B * ‖z‖)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) {h : ℝ} (hh : 0 < h) :
    Integrable (fun z => f z * mixedHeat (2*h) z) ∧
    (∫ z, ‖f z * mixedHeat (2*h) z‖) ≤ (B * 100) * h^(s-1) := by
  have ht : 0 < 2*h := by positivity
  have hi := (mixedHeat_integrable ht).abs.const_mul B
  obtain ⟨_, hm, hw, hw'⟩ := mixedHeat_bounds ht
  have hl (z : Point) : ‖f z * mixedHeat (2*h) z‖ ≤ B * |mixedHeat (2*h) z| := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)
  have hj : Integrable (fun z => f z * mixedHeat (2*h) z) :=
    hi.mono' (hf.1.continuous.aestronglyMeasurable.mul
      (mixedHeat_integrable ht).aestronglyMeasurable)
      (Eventually.of_forall hl)
  refine ⟨hj, ?_⟩
  rw [mul_assoc B]
  rcases le_total h 1 with he | he
  · have hr : (√h)⁻¹ ≤ h^(s-1) := by
      rw [sqrt_eq_rpow, ← rpow_neg hh.le]
      exact rpow_le_rpow_of_exponent_ge hh he (by linarith)
    calc
      _ ≤ ∫ z, B * (‖z‖ * |mixedHeat (2*h) z|) := by
        refine integral_mono hj.norm (hw.const_mul B) (fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hd z) (abs_nonneg _)
      _ ≤ B * (100 / √h) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (hw'.trans (div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr hh)
            (sqrt_le_sqrt (by linarith)))) hB
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by norm_num)) hB
  · have hr : h⁻¹ ≤ h^(s-1) := by
      rw [← rpow_neg_one]
      exact rpow_le_rpow_of_exponent_le he (by linarith)
    refine (integral_mono hj.norm hi hl).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (hm.trans ?_) hB
    refine (div_le_div_of_nonneg_left (by norm_num) hh (by linarith : h ≤ 2*h)).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hr (by norm_num)

/-- Absolute convergence on the heat-time and space product, with no
finite-mass hypothesis on the heat law. -/
theorem cross_integrable {n : ℕ} {μ : Measure ℝ} [SFinite μ]
    (hμ : ∀ᵐ h ∂μ, 0 < h) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2)
    (hi : Integrable (fun h => h^(s-1)) μ) {f : Field} (hf : Rapid f) (hz : f 0 = 0) :
    Integrable (fun p : ℝ × Point => f p.2 * crossHeat n p.1 p.2) (μ.prod volume) := by
  obtain ⟨B, hB, hb, hd⟩ := centered_bounds hf hz
  have hfm : Measurable (fun p : ℝ × Point => f p.2) :=
    hf.1.continuous.measurable.comp measurable_snd
  have hm : AEStronglyMeasurable (fun p : ℝ × Point => f p.2 * mixedHeat (2*p.1) p.2)
      (μ.prod volume) := by
    apply Measurable.aestronglyMeasurable
    refine hfm.mul ?_
    unfold mixedHeat sq
    fun_prop
  have hj : Integrable (fun p : ℝ × Point => f p.2 * mixedHeat (2*p.1) p.2) (μ.prod volume) := by
    refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
    · exact hμ.mono fun _ hh => (mixed_slice_le hf hB hb hd hs hs' hh).1
    · refine (hi.const_mul (B*100)).mono' hm.norm.integral_prod_right' ?_
      filter_upwards [hμ] with h hh
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (mixed_slice_le hf hB hb hd hs hs' hh).2
  have hpos : ∀ᵐ p : ℝ × Point ∂μ.prod volume, 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hμ
  obtain ⟨C, hC, hc⟩ := crossHeat_bound n
  refine (hj.const_mul C).mono ?_ ?_
  · apply hfm.aestronglyMeasurable.mul
    have hk : Continuous (fun p : (ℝ × Point) × Point =>
        -(p.2.1*p.2.2) * symbol n p.1.1 p.2 * cos (dot p.2 p.1.2)) := by
      unfold symbol heatMultiplier sq dot
      fun_prop
    have ht := (hk.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have hπ : Measurable (fun _ : ℝ × Point => ((2 * π)^2)⁻¹) := measurable_const
    refine (hπ.mul ht).aestronglyMeasurable.congr ?_
    filter_upwards [hpos] with p hp
    exact (cross_fourier n hp p.2).2
  · filter_upwards [hpos] with p hp
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hC, abs_mul,
      mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hc _ hp _) (abs_nonneg _)

end LogEuler.Plane.Higher
