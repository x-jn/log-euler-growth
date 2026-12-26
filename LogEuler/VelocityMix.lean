/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Moments
public import LogEuler.Mixture
public import LogEuler.Pairing
public import LogEuler.Gaussian

/-!
# The single-logarithmic velocity as a positive heat mixture

For each positive heat time, the sine formula pairs the real Fourier
transform with a translated derivative of the heat kernel. The integral
over heat parameters is justified on the Fourier side by the first
absolute moment. At frequency zero the rotated vector vanishes.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace LogEuler.Plane

/-- The rotated heat gradient in angular frequency normalization. -/
def heatVector (h : ℝ) (z : Point) : Point :=
  ((2 * π)^2)⁻¹ • ∫ k : Point, (heatMultiplier h k * sin (dot k z)) • (k.2, -k.1)

variable {f : Field} {u : Point → Point}

def sineFactor (f : Field) (x k : Point) : ℝ :=
  (transform f k).1 * sin (dot k x) + (transform f k).2 * cos (dot k x)

private theorem sineFactor_eq (hf : Integrable f) (x k : Point) :
    sineFactor f x k = ∫ z : Point, f z * sin (dot k (x - z)) := by
  have hc := hf.mul_bdd (g := fun z => cos (dot k z)) (c := 1)
    (by unfold dot; fun_prop) (ae_of_all _ fun z => by
      simpa only [Real.norm_eq_abs] using abs_cos_le_one (dot k z))
  have hs := hf.mul_bdd (g := fun z => sin (dot k z)) (c := 1)
    (by unfold dot; fun_prop) (ae_of_all _ fun z => by
      simpa only [Real.norm_eq_abs] using abs_sin_le_one (dot k z))
  have hn : Integrable (fun z => -(f z * sin (dot k z))) := hs.neg
  change (∫ z : Point, f z * cos (dot k z)) * sin (dot k x) +
    (∫ z : Point, -(f z * sin (dot k z))) * cos (dot k x) = _
  rw [← integral_mul_const, ← integral_mul_const,
    ← integral_add (hc.mul_const _) (hn.mul_const _)]
  apply integral_congr_ae
  filter_upwards with z
  rw [show dot k (x - z) = dot k x - dot k z by
    simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring, sin_sub]
  ring

private theorem sineFactor_bound (f : Field) (x k : Point) :
    ‖sineFactor f x k‖ ≤ 2 * ‖transform f k‖ := by
  rw [two_mul]
  unfold sineFactor
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · rw [norm_mul, Real.norm_eq_abs (sin _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)).trans (norm_fst_le _)
  · rw [norm_mul, Real.norm_eq_abs (cos _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)).trans (norm_snd_le _)

private theorem rotated_freq_integrable {h : ℝ} (hh : 0 < h) :
    Integrable (fun k : Point => heatMultiplier h k • (k.2, -k.1)) := by
  have he := integrable_exp_neg_mul_sq hh
  have hx := integrable_mul_exp_neg_mul_sq hh
  refine ((he.mul_prod hx).prodMk (hx.mul_prod he).neg).congr ?_
  filter_upwards with k
  rw [heatMultiplier, sq, mul_add, exp_add]
  apply Prod.ext <;> simp only [Pi.neg_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- Absolute convergence before evaluating the two coordinate Gaussians. -/
theorem heatVector_freq_integrable {h : ℝ} (hh : 0 < h) (z : Point) :
    Integrable (fun k : Point => (heatMultiplier h k * sin (dot k z)) • (k.2, -k.1)) := by
  refine (rotated_freq_integrable hh).norm.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold heatMultiplier sq dot
    fun_prop
  · filter_upwards with k
    rw [norm_smul, norm_mul, norm_smul, Real.norm_eq_abs (sin _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)) (norm_nonneg _)

theorem sine_pair (hf : Integrable f) (x : Point) {h : ℝ} (hh : 0 < h) :
    Integrable (fun z : Point => f z • heatVector h (x - z)) ∧
    ((2 * π)^2)⁻¹ • (∫ k : Point, heatMultiplier h k • (sineFactor f x k • (k.2, -k.1))) =
      ∫ z : Point, f z • heatVector h (x - z) := by
  let H := fun z k : Point =>
    (f z * sin (dot k (x - z))) • (heatMultiplier h k • (k.2, -k.1))
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    refine (hf.norm.mul_prod (rotated_freq_integrable hh).norm).mono' ?_ ?_
    · have hs : Continuous (fun p : Point × Point => sin (dot p.2 (x - p.1))) :=
        by unfold dot; fun_prop
      have hg : Continuous (fun k : Point => heatMultiplier h k • (k.2, -k.1)) :=
        by unfold heatMultiplier sq; fun_prop
      exact (hf.aestronglyMeasurable.comp_fst.mul hs.aestronglyMeasurable).smul
        hg.aestronglyMeasurable.comp_snd
    · filter_upwards with p
      obtain ⟨z,k⟩ := p
      change ‖(f z * sin (dot k (x - z))) • (heatMultiplier h k • (k.2, -k.1))‖ ≤
        ‖f z‖ * ‖heatMultiplier h k • (k.2, -k.1)‖
      rw [norm_smul, norm_mul, Real.norm_eq_abs (sin _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)) (norm_nonneg _)
  have he : (fun z => f z • heatVector h (x - z)) =
      fun z => ((2 * π)^2)⁻¹ • ∫ k, H z k := by
    funext z
    rw [heatVector, smul_comm (f z), ← integral_smul]
    congr 1
    apply integral_congr_ae
    filter_upwards with k
    simp only [H, smul_smul]
    congr 1
    ring
  rw [he, integral_smul, integral_integral_swap hi]
  refine ⟨hi.integral_prod_left.smul ((2 * π)^2)⁻¹, ?_⟩
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  unfold H
  rw [integral_smul_const, ← sineFactor_eq hf, smul_comm]

/-- Absolute convergence in the spatial variable at every positive heat time. -/
theorem heatVector_pair_integrable (hf : Integrable f) (x : Point) {h : ℝ} (hh : 0 < h) :
    Integrable (fun z : Point => f z • heatVector h (x - z)) :=
  (sine_pair hf x hh).1

private def velocitySpectrum (f : Field) (x p k : Point) : Point :=
  (exp (-p.2) * heatMultiplier (p.1*p.2) k) • (sineFactor f x k • (k.2, -k.1))

private theorem velocitySpectrum_integrable (hf : Rapid f) (x : Point) :
    Integrable (Function.uncurry (velocitySpectrum f x))
      ((volume.restrict mixDomain).prod volume) := by
  refine (mix_integrable.integrable.mul_prod ((hf.moments 1).const_mul 2)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    change Continuous (fun p : Point × Point => velocitySpectrum f x p.1 p.2)
    have ht : Continuous (fun p : Point × Point => transform f p.2) :=
      hf.continuous_transform.comp continuous_snd
    have hs : Continuous (fun p : Point × Point => sineFactor f x p.2) := by
      unfold sineFactor dot
      exact (ht.fst.mul (by fun_prop)).add (ht.snd.mul (by fun_prop))
    have hv : Continuous (fun p : Point × Point => (p.2.2, -p.2.1)) := by fun_prop
    have hw : Continuous (fun p : Point × Point =>
        exp (-p.1.2) * heatMultiplier (p.1.1 * p.1.2) p.2) := by
      unfold heatMultiplier sq
      fun_prop
    exact hw.smul (hs.smul hv)
  · have hp : ∀ᵐ t : Point × Point ∂(volume.restrict mixDomain).prod volume, t.1 ∈ mixDomain :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_mixDomain)
    filter_upwards [hp] with t ht
    obtain ⟨p,k⟩ := t
    change ‖velocitySpectrum f x p k‖ ≤ exp (-p.2) * (2 * ((1 + ‖k‖)^1 * ‖transform f k‖))
    have hH : 0 ≤ heatMultiplier (p.1 * p.2) k := (exp_pos _).le
    have hrot : ‖(k.2, -k.1)‖ = ‖k‖ := by
      rw [Prod.norm_mk, norm_neg, max_comm, Prod.norm_def]
    unfold velocitySpectrum
    rw [norm_smul, norm_smul, hrot, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (exp_pos _).le hH), pow_one]
    calc
      _ ≤ exp (-p.2) * (2 * ‖transform f k‖ * (1 + ‖k‖)) := by
        exact mul_le_mul
          (mul_le_of_le_one_right (exp_pos _).le (heat_multiplier_le_one ht k))
          (mul_le_mul (sineFactor_bound f x k) (le_add_of_nonneg_left zero_le_one)
            (norm_nonneg _) (by positivity)) (by positivity) (exp_pos _).le
      _ = _ := by ring

private theorem single_wave_integral (f : Field) (x k : Point) :
    wave single f x k = ∫ p in mixDomain, velocitySpectrum f x p k := by
  unfold velocitySpectrum
  rw [integral_smul_const]
  rcases (sq_nn k).eq_or_lt with hk | hk
  · have hk₁ : k.1 = 0 := by unfold sq at hk; nlinarith [sq_nonneg k.2]
    have hk₂ : k.2 = 0 := by unfold sq at hk; nlinarith [sq_nonneg k.1]
    simp [wave, drift, hk₁, hk₂]
  rw [mix_positive_frequency hk]
  change (-sineFactor f x k) • (potential single (√(sq k)) • (-k.2, k.1)) = _
  rw [smul_comm (-sineFactor f x k), neg_smul, ← smul_neg]
  simp

private theorem heat_slice_eq (hf : Rapid f) (x : Point) {p : Point} (hp : p ∈ mixDomain) :
    ((2 * π)^2)⁻¹ • (∫ k, velocitySpectrum f x p k) =
      exp (-p.2) • ∫ z, f z • heatVector (p.1 * p.2) (x - z) := by
  have hh := mul_pos hp.1.1 hp.2
  rw [← (sine_pair hf.integrable x hh).2, smul_comm (exp _), ← integral_smul (exp (-p.2))]
  simp only [velocitySpectrum, smul_smul, mul_assoc]

/-- The planar velocity for the exact single logarithm, at an arbitrary spatial point.
Only the original velocity relation and rapid decay of the scalar are needed. -/
theorem Velocity.single_heat (hv : Velocity single f u) (hf : Rapid f) (x : Point) :
    IntegrableOn (fun p : Point => exp (-p.2) •
      ∫ z, f z • heatVector (p.1*p.2) (x-z)) mixDomain ∧
    u x = ∫ p in mixDomain, exp (-p.2) •
      ∫ z, f z • heatVector (p.1*p.2) (x-z) := by
  have hi := velocitySpectrum_integrable hf x
  have hs : IntegrableOn (fun p => ((2 * π)^2)⁻¹ • ∫ k, velocitySpectrum f x p k)
      mixDomain := by
    unfold IntegrableOn
    refine (hi.integral_prod_left.smul ((2 * π)^2)⁻¹).congr ?_
    exact Filter.Eventually.of_forall fun _ => rfl
  have he : EqOn (fun p => ((2 * π)^2)⁻¹ • ∫ k, velocitySpectrum f x p k)
      (fun p => exp (-p.2) • ∫ z, f z • heatVector (p.1*p.2) (x-z)) mixDomain :=
    fun _ hp => heat_slice_eq hf x hp
  refine ⟨hs.congr_fun he measurableSet_mixDomain, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_mixDomain he, integral_smul,
    integral_integral_swap hi, (hv.2.2 x).2]
  simp_rw [single_wave_integral]

end LogEuler.Plane
