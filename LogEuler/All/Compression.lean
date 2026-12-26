/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Cross
public import LogEuler.Differentiation
import LogEuler.Pairing

/-! The horizontal strain at the origin as an integral of mixed heat profiles. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter
namespace LogEuler.Plane.Higher

variable {m : ℝ → ℝ} {n : ℕ} {μ : Measure ℝ} {f : Field} {u : Point → Point}

/-- Pair the inverse Fourier transform at a fixed positive heat time before
integrating against the possibly infinite heat measure. -/
theorem cross_pairing (n : ℕ) (hf : Integrable f) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z => f z * crossHeat n t z) ∧
      ((2*π)^2)⁻¹ * (∫ k : Point, -(k.1*k.2) * symbol n t k * (transform f k).1) =
        ∫ z, f z * crossHeat n t z := by
  have hg : Integrable (fun k : Point => -(k.1*k.2) * symbol n t k) := by
    simpa only [dot, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, cos_zero, mul_one]
      using cross_freq_integrable n ht 0
  obtain ⟨hi, he⟩ := cosine_pairing hf hg
  have hw : (fun z => f z * crossHeat n t z) = fun z =>
      ((2*π)^2)⁻¹ * (f z * ∫ k : Point, -(k.1*k.2) * symbol n t k * cos (dot k z)) := by
    funext z
    rw [← (cross_fourier n ht z).2, mul_left_comm]
  rw [hw, integral_const_mul, he]
  exact ⟨hi.const_mul _, rfl⟩

private def crossSpectral (n : ℕ) (f : Field) (t : ℝ) (k : Point) : ℝ :=
  -(k.1*k.2) * symbol n t k * (transform f k).1

private def crossFull (m : ℝ → ℝ) (f : Field) (k : Point) : ℝ :=
  -(k.1*k.2) * potential m (√(sq k)) * (transform f k).1

private theorem origin_entry (m : ℝ → ℝ) (f : Field) (k : Point) :
    -(dot k (1,0) * ((transform f k).2 * sin (dot k 0) - (transform f k).1 * cos (dot k 0)) *
      ContinuousLinearMap.fst ℝ ℝ ℝ (drift m k)) = crossFull m f k := by
  simp [dot, drift, crossFull, sq]
  ring

private theorem full_strain (hm : SymbolBound m) (hf : Rapid f) (hv : Velocity m f u) :
    Integrable (crossFull m f) ∧
      -(fderiv ℝ u 0 (1,0)).1 = ((2*π)^2)⁻¹ * ∫ k, crossFull m f k := by
  constructor
  · have hi := hf.moments.integrable_fderiv_entry hm hf.integrable 0 (1,0)
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
    exact hi.neg.congr (Eventually.of_forall (origin_entry m f))
  · change -(ContinuousLinearMap.fst ℝ ℝ ℝ (fderiv ℝ u 0 (1,0))) = _
    rw [hv.fderiv_entry_of_bound hm hf.moments, ← mul_neg, ← integral_neg]
    exact congrArg (((2*π)^2)⁻¹ * ·) (integral_congr_ae (Eventually.of_forall (origin_entry m f)))

/-- At a fixed frequency the scalar coefficient has a fixed sign in heat time.
The zero mode vanishes identically, with no assumption on the total mass. -/
private theorem cross_frequency_law (h : Law n m μ) (f : Field) (k : Point) :
    Integrable (fun t => crossSpectral n f t k) μ ∧
    (∫ t, crossSpectral n f t k ∂μ) = crossFull m f k ∧
    (∫ t, ‖crossSpectral n f t k‖ ∂μ) = ‖crossFull m f k‖ := by
  rcases (sq_nn k).eq_or_lt with hk | hk
  · have hk₁ : k.1 = 0 := by unfold sq at hk; nlinarith [sq_nonneg k.2]
    simp [crossSpectral, crossFull, hk₁]
  have hi : Integrable (fun t => symbol n t k) μ := by
    simpa only [symbol, heatMultiplier, neg_mul] using (h.2 (sq k) hk).1
  have he : (∫ t, symbol n t k ∂μ) = potential m (√(sq k)) := by
    rw [potential, ite_eq_right (sqrt_pos.mpr hk).ne', sq_sqrt hk.le]
    simpa only [symbol, heatMultiplier, neg_mul] using (h.2 (sq k) hk).2
  have hw : (∫ t, crossSpectral n f t k ∂μ) = crossFull m f k := by
    unfold crossSpectral crossFull
    rw [integral_mul_const, integral_const_mul, he]
  have hn : ∀ᵐ t ∂μ, 0 ≤ symbol n t k := by
    filter_upwards [h.1] with t ht
    exact mul_nonneg (pow_nonneg (mul_nonneg ht.le hk.le) _) (exp_pos _).le
  refine ⟨(hi.const_mul _).mul_const _, hw, ?_⟩
  rw [← hw]
  unfold crossSpectral
  rw [integral_mul_const, integral_const_mul, norm_mul, norm_mul,
    Real.norm_of_nonneg (integral_nonneg_of_ae hn), ← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hn] with t ht
  rw [norm_mul, norm_mul, Real.norm_of_nonneg ht]

/-- The spectral product is absolutely integrable because its time integral
of the absolute value is exactly the norm of the Fourier derivative entry. -/
private theorem cross_joint [SFinite μ] (h : Law n m μ) (hf : Rapid f)
    (hi : Integrable (crossFull m f)) :
    Integrable (Function.uncurry (crossSpectral n f)) (μ.prod volume) := by
  have hc : Continuous (Function.uncurry (crossSpectral n f)) := by
    have ht : Continuous (fun p : ℝ × Point => (transform f p.2).1) :=
      (continuous_real_transform hf.integrable).comp continuous_snd
    change Continuous (fun p : ℝ × Point => crossSpectral n f p.1 p.2)
    unfold crossSpectral symbol heatMultiplier sq
    exact Continuous.mul (by fun_prop) ht
  refine (integrable_prod_iff' hc.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact Eventually.of_forall fun k => (cross_frequency_law h f k).1
  · exact hi.norm.congr (Eventually.of_forall fun k => (cross_frequency_law h f k).2.2.symm)

/-- Exact compression at the origin for a polynomial heat law. The outer
integrability concerns the signed spatial pairing at each heat time. -/
theorem Law.cross_strain {m : ℝ → ℝ} {n : ℕ} {μ : Measure ℝ} [SFinite μ]
    (h : Law n m μ) (hm : SymbolBound m) {f : Field} {u : Point → Point}
    (hf : Rapid f) (hv : Velocity m f u) :
    Integrable (fun t => ∫ z, f z * crossHeat n t z) μ ∧
      -(fderiv ℝ u 0 (1,0)).1 = ∫ t, (∫ z, f z * crossHeat n t z) ∂μ := by
  obtain ⟨hi, he⟩ := full_strain hm hf hv
  have hj := cross_joint h hf hi
  have hw : (fun t => ((2*π)^2)⁻¹ * ∫ k, crossSpectral n f t k) =ᵐ[μ]
      (fun t => ∫ z, f z * crossHeat n t z) := by
    filter_upwards [h.1] with t ht
    exact (cross_pairing n hf.integrable ht).2
  refine ⟨(hj.integral_prod_left.const_mul ((2*π)^2)⁻¹).congr hw, ?_⟩
  rw [he, ← integral_congr_ae hw, integral_const_mul, integral_integral_swap hj]
  exact congrArg (((2*π)^2)⁻¹ * ·) (integral_congr_ae (Eventually.of_forall fun k =>
    (cross_frequency_law h f k).2.1.symm))

end LogEuler.Plane.Higher
