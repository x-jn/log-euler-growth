/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Higher.Core
import LogEuler.Higher.Frequency

/-! Polynomially weighted heat slices reconstruct the prescribed velocity.
The integrability of the frequency integral follows from positivity along
each fixed nonzero frequency, independently of the total heat mass. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter
namespace LogEuler.Plane.Higher

variable {m : ℝ → ℝ} {μ : Measure ℝ} {n : ℕ} {f : Field} {u : Point → Point}

private theorem translated_sine (hv : Velocity m f u) (x k : Point) :
    sineFactor f x k = ∫ z : Point, f z * sin (dot k (x-z)) := by
  obtain ⟨hc,hs⟩ := hv.2.1 k
  change (∫ z : Point, f z * cos (dot k z)) * sin (dot k x) +
    (∫ z : Point, -(f z * sin (dot k z))) * cos (dot k x) = _
  rw [← integral_mul_const, ← integral_mul_const,
    ← integral_add (hc.mul_const _) (hs.mul_const _)]
  apply integral_congr_ae
  filter_upwards with z
  rw [show dot k (x-z) = dot k x - dot k z by
    simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring, sin_sub]
  ring

private def freq (n : ℕ) (f : Field) (x : Point) (h : ℝ) (k : Point) : Point :=
  symbol n h k • (sineFactor f x k • (k.2,-k.1))

/-- Pair the spatial sine integral against the data before mixing in heat time. -/
private theorem slice_pair (hv : Velocity m f u) (x : Point) {h : ℝ} (hh : 0 < h) :
    Integrable (fun z => f z • profile n h (x-z)) ∧
    ((2*π)^2)⁻¹ • (∫ k, freq n f x h k) = slice n f h x := by
  let F := fun k : Point => symbol n h k • (k.2,-k.1)
  let H := fun z k : Point => (f z * sin (dot k (x-z))) • F k
  have hr : Integrable F := rotated_integrable n hh
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    refine (hv.1.norm.mul_prod hr.norm).mono' ?_ ?_
    · have hs : Continuous (fun p : Point × Point => sin (dot p.2 (x - p.1))) := by
        unfold dot
        fun_prop
      exact (hv.1.aestronglyMeasurable.comp_fst.mul hs.aestronglyMeasurable).smul
        hr.aestronglyMeasurable.comp_snd
    · filter_upwards with p
      change ‖(f p.1 * sin (dot p.2 (x-p.1))) • F p.2‖ ≤ ‖f p.1‖ * ‖F p.2‖
      rw [norm_smul, norm_mul, Real.norm_eq_abs (sin _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)) (norm_nonneg _)
  have he : (fun z => f z • profile n h (x-z)) =
      fun z => ((2*π)^2)⁻¹ • ∫ k, H z k := by
    funext z
    rw [profile, smul_comm (f z), ← integral_smul]
    congr 1
    apply integral_congr_ae
    filter_upwards with k
    simp only [H, F, smul_smul]
    congr 1
    ring
  rw [slice, he, integral_smul, integral_integral_swap hi]
  refine ⟨hi.integral_prod_left.smul ((2*π)^2)⁻¹, ?_⟩
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  unfold freq H F
  rw [integral_smul_const, ← translated_sine hv, smul_comm]

/-- At every positive heat time the spatial integral defining the slice is
absolutely convergent. -/
theorem profile_pair_integrable (hv : Velocity m f u) (n : ℕ)
    {h : ℝ} (hh : 0 < h) (x : Point) :
    Integrable (fun z => f z • profile n h (x-z)) :=
  (slice_pair hv x hh).1

/-- At the zero mode the rotated vector is identically zero, including
when `n = 0`. At a nonzero mode the law has a nonnegative density almost
everywhere, so integrating the norm gives exactly the norm of the wave. -/
private theorem freq_law (hm : Law n m μ) (f : Field) (x k : Point) :
    Integrable (fun t => freq n f x t k) μ ∧
    (∫ t, freq n f x t k ∂μ) = wave m f x k ∧
    (∫ t, ‖freq n f x t k‖ ∂μ) = ‖wave m f x k‖ := by
  rcases (sq_nn k).eq_or_lt with hk | hk
  · have hk₁ : k.1 = 0 := by unfold sq at hk; nlinarith [sq_nonneg k.2]
    have hk₂ : k.2 = 0 := by unfold sq at hk; nlinarith [sq_nonneg k.1]
    simp [freq, wave, drift, hk₁, hk₂]
    change Integrable (fun _ : ℝ => (0 : Point)) μ
    simp
  have hi : Integrable (fun t => symbol n t k) μ := by
    simpa only [symbol, heatMultiplier, neg_mul] using (hm.2 (sq k) hk).1
  have he : (∫ t, symbol n t k ∂μ) = potential m (√(sq k)) := by
    rw [potential, ite_eq_right (sqrt_pos.mpr hk).ne', sq_sqrt hk.le]
    simpa only [symbol, heatMultiplier, neg_mul] using (hm.2 (sq k) hk).2
  have hw : (∫ t, freq n f x t k ∂μ) = wave m f x k := by
    unfold freq
    rw [integral_smul_const, he]
    symm
    change (-sineFactor f x k) • (potential m (√(sq k)) • (-k.2, k.1)) = _
    rw [smul_comm (-sineFactor f x k), neg_smul, ← smul_neg]
    simp
  refine ⟨hi.smul_const _, hw, ?_⟩
  have hn : ∀ᵐ t ∂μ, 0 ≤ symbol n t k := by
    filter_upwards [hm.1] with t ht
    exact mul_nonneg (pow_nonneg (mul_nonneg ht.le hk.le) _) (exp_pos _).le
  rw [← hw]
  unfold freq
  rw [integral_smul_const, norm_smul, Real.norm_of_nonneg (integral_nonneg_of_ae hn),
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hn] with t ht
  rw [norm_smul, Real.norm_of_nonneg ht]

private theorem freq_joint [SFinite μ] (hv : Velocity m f u) (hf : Rapid f)
    (hm : Law n m μ) (x : Point) :
    Integrable (Function.uncurry (freq n f x)) (μ.prod volume) := by
  have hc : Continuous (Function.uncurry (freq n f x)) := by
    have ht : Continuous (fun p : ℝ × Point => transform f p.2) :=
      hf.continuous_transform.comp continuous_snd
    have hs : Continuous (fun p : ℝ × Point => sineFactor f x p.2) := by
      unfold sineFactor dot
      exact (ht.fst.mul (by fun_prop)).add (ht.snd.mul (by fun_prop))
    have hH : Continuous (fun p : ℝ × Point => symbol n p.1 p.2) := by
      unfold symbol heatMultiplier sq
      fun_prop
    exact hH.smul (hs.smul (show Continuous (fun p : ℝ × Point => (p.2.2, -p.2.1)) by fun_prop))
  refine (integrable_prod_iff' hc.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact Eventually.of_forall fun k => (freq_law hm f x k).1
  · exact (hv.2.2 x).1.norm.congr (Eventually.of_forall fun k =>
      (freq_law hm f x k).2.2.symm)

/-- The velocity is an absolutely convergent superposition of the prescribed
polynomial heat slices, with the original angular frequency normalization. -/
theorem velocity {m : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ] {n : ℕ}
    {f : Field} {u : Point → Point} (hv : Velocity m f u) (hf : Rapid f)
    (hm : Law n m μ) (x : Point) :
    Integrable (fun t => slice n f t x) μ ∧ u x = ∫ t, slice n f t x ∂μ := by
  have hi := freq_joint hv hf hm x
  have he : (fun t => ((2*π)^2)⁻¹ • ∫ k, freq n f x t k) =ᵐ[μ]
      (fun t => slice n f t x) := by
    filter_upwards [hm.1] with t ht
    exact (slice_pair hv x ht).2
  refine ⟨(hi.integral_prod_left.smul ((2*π)^2)⁻¹).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_smul, integral_integral_swap hi, (hv.2.2 x).2]
  exact congrArg (((2*π)^2)⁻¹ • ·) (integral_congr_ae (Eventually.of_forall fun k =>
    (freq_law hm f x k).2.1.symm))

end LogEuler.Plane.Higher
