/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Heat
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Planar angular frequencies and rapid decay

The product norm in the specification is the maximum norm. We move to
the Hilbert product for Mathlib's Fourier transform and pull back with
the angular frequency divided by `2π`. Both coordinate systems use
Lebesgue measure. This also proves convergence of every moment in the
original real coordinate pair.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped FourierTransform RealInnerProductSpace SchwartzMap ContDiff
namespace LogEuler.Plane

variable {f : Field}

local instance : Measure.HasTemperateGrowth (volume : Measure Point) := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- Turn the inhomogeneous seminorm bounds into Mathlib's Schwartz bounds. -/
def Rapid.schwartz (hf : Rapid f) : 𝓢(Point, ℝ) where
  toFun := f
  smooth' := hf.1
  decay' := by
    intro k n
    obtain ⟨C, h⟩ := hf.2 k n
    refine ⟨C, fun x => le_trans ?_ (h x)⟩
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k)
      (norm_nonneg _)

@[simp] theorem Rapid.schwartz_apply (hf : Rapid f) (x : Point) :
    hf.schwartz x = f x := rfl

theorem Rapid.integrable (hf : Rapid f) : Integrable f :=
  hf.schwartz.integrable

/-- Convert angular frequency to the cycles-per-unit convention of Mathlib. -/
def frequencyScale : Point ≃L[ℝ] WithLp 2 Point :=
  (Units.mk0 ((2 * π)⁻¹ : ℝ) (by positivity) •
    ContinuousLinearEquiv.refl ℝ Point).trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm

private theorem angular_phase (x k : Point) :
    -2 * π * ⟪WithLp.toLp 2 x, frequencyScale k⟫ = -dot k x := by
  change -2 * π * ⟪WithLp.toLp 2 x, WithLp.toLp 2 (((2 * π)⁻¹ : ℝ) • k)⟫ = -dot k x
  simp only [WithLp.prod_inner_apply, Prod.smul_fst, Prod.smul_snd,
    Real.inner_apply, smul_eq_mul, dot]
  field_simp

/-- Lift a real Schwartz scalar to the complex Hilbert-space input of the transform. -/
def fftPlane (hf : Rapid f) : 𝓢(WithLp 2 Point, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ)
    (hf.schwartz.postcompCLM Complex.ofRealCLM)

private theorem fftPlane_formula (hf : Rapid f) (k : Point) :
    𝓕 (fftPlane hf) (frequencyScale k) =
      ∫ x : Point, Complex.exp (↑(-dot k x) * Complex.I) * (f x : ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq',
    ← (WithLp.volume_preserving_toLp ℝ ℝ).integral_comp
      (MeasurableEquiv.toLp 2 Point).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  rw [angular_phase]
  rfl

private theorem integrable_complex_wave (hf : Rapid f) (k : Point) :
    Integrable (fun x : Point => Complex.exp (↑(-dot k x) * Complex.I) * (f x : ℂ)) := by
  refine hf.integrable.norm.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    apply Continuous.mul _ (Complex.continuous_ofReal.comp hf.1.continuous)
    unfold dot
    fun_prop
  · filter_upwards with x
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

/-- Pull back the complex transform to the angular frequencies and real coordinates
used by the planar velocity law. -/
def Rapid.spectrum (hf : Rapid f) : 𝓢(Point, Point) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ frequencyScale (𝓕 (fftPlane hf))).postcompCLM
    Complex.equivRealProdCLM.toContinuousLinearMap

@[simp] theorem Rapid.spectrum_apply (hf : Rapid f) (k : Point) :
    hf.spectrum k = transform f k := by
  change Complex.equivRealProdCLM (𝓕 (fftPlane hf) (frequencyScale k)) = _
  rw [fftPlane_formula]
  have hi := integrable_complex_wave hf k
  apply Prod.ext
  · change RCLike.re (∫ x : Point, Complex.exp (↑(-dot k x) * Complex.I) * (f x : ℂ)) =
      ∫ x : Point, f x * Real.cos (dot k x)
    rw [← integral_re hi]
    apply integral_congr_ae
    filter_upwards with x
    rw [RCLike.re_to_complex, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    simp [mul_comm]
  · change RCLike.im (∫ x : Point, Complex.exp (↑(-dot k x) * Complex.I) * (f x : ℂ)) =
      ∫ x : Point, -(f x * Real.sin (dot k x))
    rw [← integral_im hi]
    apply integral_congr_ae
    filter_upwards with x
    rw [RCLike.im_to_complex, Complex.mul_im, Complex.exp_ofReal_mul_I_im]
    simp [mul_comm]

theorem Rapid.continuous_transform (hf : Rapid f) : Continuous (transform f) := by
  simpa only [show ⇑hf.spectrum = transform f from funext hf.spectrum_apply]
    using hf.spectrum.continuous

theorem Rapid.moments (hf : Rapid f) : Moments f := by
  intro n
  rw [← show ⇑hf.spectrum = transform f from funext hf.spectrum_apply]
  have h₁ : Integrable (fun k => ‖hf.spectrum k‖) := hf.spectrum.integrable.norm
  have h₂ := hf.spectrum.integrable_pow_mul volume n
  refine ((h₁.add h₂).const_mul ((2:ℝ) ^ (n - 1))).mono' ?_ ?_
  · fun_prop
  · filter_upwards with k
    rw [Real.norm_of_nonneg (by positivity)]
    simpa only [Pi.add_apply, one_pow, mul_assoc, add_mul, one_mul] using
      mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg k) n)
        (norm_nonneg (hf.spectrum k))

end LogEuler.Plane
