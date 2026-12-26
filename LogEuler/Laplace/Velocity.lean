/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Laplace.Core
public import LogEuler.HeatLipschitz

/-! Reconstruct the Fourier velocity by integrating heat slices against a positive
measure. No finite total mass or moment assumption is used. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter
namespace LogEuler.Plane

variable {m : ℝ → ℝ} {μ : Measure ℝ} {f : Field} {u : Point → Point}

private def velocitySliceFreq (f : Field) (x : Point) (t : ℝ) (k : Point) : Point :=
  heatMultiplier t k • (sineFactor f x k • (k.2, -k.1))

/-- All heat times give nonnegative multiples of one fixed vector at each
frequency. The zero mode vanishes before any integration in time. -/
private theorem velocitySliceFreq_law (hm : HeatLaw m μ) (f : Field) (x k : Point) :
    Integrable (fun t => velocitySliceFreq f x t k) μ ∧
    (∫ t, velocitySliceFreq f x t k ∂μ) = wave m f x k ∧
    (∫ t, ‖velocitySliceFreq f x t k‖ ∂μ) = ‖wave m f x k‖ := by
  rcases (sq_nn k).eq_or_lt with hk | hk
  · have hk₁ : k.1 = 0 := by unfold sq at hk; nlinarith [sq_nonneg k.2]
    have hk₂ : k.2 = 0 := by unfold sq at hk; nlinarith [sq_nonneg k.1]
    simp [velocitySliceFreq, wave, drift, hk₁, hk₂]
    change Integrable (fun _ : ℝ => (0 : Point)) μ
    simp
  have hi : Integrable (fun t => heatMultiplier t k) μ := by
    simpa only [heatMultiplier, neg_mul] using (hm.2 (sq k) hk).1
  have he : (∫ t, heatMultiplier t k ∂μ) = potential m (√(sq k)) := by
    rw [potential, ite_eq_right (sqrt_pos.2 hk).ne', sq_sqrt hk.le]
    simpa only [heatMultiplier, neg_mul] using (hm.2 (sq k) hk).2
  have hw : (∫ t, velocitySliceFreq f x t k ∂μ) = wave m f x k := by
    unfold velocitySliceFreq
    rw [integral_smul_const, he]
    symm
    change (-sineFactor f x k) • (potential m (√(sq k)) • (-k.2, k.1)) = _
    rw [smul_comm (-sineFactor f x k), neg_smul, ← smul_neg]
    simp
  refine ⟨hi.smul_const _, hw, ?_⟩
  have hn (t : ℝ) : 0 ≤ heatMultiplier t k := (exp_pos _).le
  rw [← hw]
  unfold velocitySliceFreq
  simp_rw [norm_smul, Real.norm_of_nonneg (hn _)]
  rw [integral_mul_const, integral_smul_const, norm_smul,
    Real.norm_of_nonneg (integral_nonneg hn), norm_smul]

private theorem velocitySliceFreq_integrable [SFinite μ] (hv : Velocity m f u)
    (hf : Rapid f) (hm : HeatLaw m μ) (x : Point) :
    Integrable (Function.uncurry (velocitySliceFreq f x)) (μ.prod volume) := by
  have hc : Continuous (Function.uncurry (velocitySliceFreq f x)) := by
    have ht : Continuous (fun p : ℝ × Point => transform f p.2) :=
      hf.continuous_transform.comp continuous_snd
    have hs : Continuous (fun p : ℝ × Point => sineFactor f x p.2) := by
      unfold sineFactor dot
      exact (ht.fst.mul (by fun_prop)).add (ht.snd.mul (by fun_prop))
    have hH : Continuous (fun p : ℝ × Point => heatMultiplier p.1 p.2) := by
      unfold heatMultiplier sq
      fun_prop
    exact hH.smul (hs.smul (show Continuous (fun p : ℝ × Point => (p.2.2, -p.2.1)) by fun_prop))
  refine (integrable_prod_iff' hc.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · exact Eventually.of_forall fun k => (velocitySliceFreq_law hm f x k).1
  · exact (hv.2.2 x).1.norm.congr (Eventually.of_forall fun k =>
      (velocitySliceFreq_law hm f x k).2.2.symm)

/-- A positive Laplace law for the potential gives an absolutely convergent
superposition of the physical heat velocities. The Fourier integrability in
`Velocity` supplies the joint integrability needed to exchange the two integrals. -/
theorem Velocity.heat_law {m : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ]
    {f : Field} {u : Point → Point} (hv : Velocity m f u) (hf : Rapid f)
    (hm : HeatLaw m μ) (x : Point) :
    Integrable (fun t => sliceV f t x) μ ∧ u x = ∫ t, sliceV f t x ∂μ := by
  have hi := velocitySliceFreq_integrable hv hf hm x
  have he : (fun t => ((2 * π)^2)⁻¹ • ∫ k, velocitySliceFreq f x t k) =ᵐ[μ]
      (fun t => sliceV f t x) := by
    filter_upwards [hm.1] with t ht
    exact (sine_pair hv.1 x ht).2
  refine ⟨(hi.integral_prod_left.smul ((2 * π)^2)⁻¹).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_smul, integral_integral_swap hi, (hv.2.2 x).2]
  exact congrArg (((2 * π)^2)⁻¹ • ·) (integral_congr_ae (Eventually.of_forall fun k =>
    (velocitySliceFreq_law hm f x k).2.1.symm))

end LogEuler.Plane
