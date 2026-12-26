/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Mixture

/-! Two applications of Fubini, each with explicit absolute convergence. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace LogEuler.Plane

theorem continuous_real_transform {f : Field} (hf : Integrable f) :
    Continuous (fun k => (transform f k).1) := by
  change Continuous (fun k => ∫ z, f z * cos (dot k z))
  apply continuous_of_dominated (bound := fun z => ‖f z‖)
  · intro k
    exact hf.aestronglyMeasurable.mul
      (show Continuous (fun z => cos (dot k z)) by unfold dot; fun_prop).aestronglyMeasurable
  · intro k
    exact Filter.Eventually.of_forall fun z => by
      rw [norm_mul, Real.norm_eq_abs (cos _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  · exact hf.norm
  · exact Filter.Eventually.of_forall fun z => by unfold dot; fun_prop

def spectralIntegrand (f : Field) (p k : Point) : ℝ :=
  exp (-p.2) * (-(k.1 * k.2) * heatMultiplier (p.1 * p.2) k) * (transform f k).1

theorem spectral_integrable {f : Field} (hf : Integrable f) (hm : Moments f) :
    Integrable (Function.uncurry (spectralIntegrand f))
      ((volume.restrict mixDomain).prod volume) := by
  refine (mix_integrable.integrable.mul_prod (hm 2)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    change Continuous (fun t : Point × Point => spectralIntegrand f t.1 t.2)
    have ht : Continuous (fun t : Point × Point => (transform f t.2).1) :=
      (continuous_real_transform hf).comp continuous_snd
    unfold spectralIntegrand heatMultiplier sq
    exact Continuous.mul (by fun_prop) ht
  · have hp : ∀ᵐ t : Point × Point ∂(volume.restrict mixDomain).prod volume, t.1 ∈ mixDomain :=
      by
        have he : (volume.restrict mixDomain).prod (volume : Measure Point) =
            ((volume : Measure Point).prod (volume : Measure Point)).restrict
              (mixDomain ×ˢ (univ : Set Point)) := by
          rw [← Measure.prod_restrict, Measure.restrict_univ]
        rw [he]
        filter_upwards [ae_restrict_mem (measurableSet_mixDomain.prod MeasurableSet.univ)]
          with p hp using hp.1
    filter_upwards [hp] with t ht
    obtain ⟨p,k⟩ := t
    change ‖spectralIntegrand f p k‖ ≤ exp (-p.2) * ((1 + ‖k‖)^2 * ‖transform f k‖)
    have hH : 0 ≤ heatMultiplier (p.1 * p.2) k := (exp_pos _).le
    have hs : ‖k.1 * k.2‖ ≤ (1 + ‖k‖) ^ 2 := by
      rw [norm_mul, pow_two]
      exact mul_le_mul ((norm_fst_le k).trans (le_add_of_nonneg_left zero_le_one))
        ((norm_snd_le k).trans (le_add_of_nonneg_left zero_le_one))
        (norm_nonneg _) (by positivity)
    unfold spectralIntegrand
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Real.norm_eq_abs (exp _),
        abs_of_pos (exp_pos _), Real.norm_eq_abs (heatMultiplier _ _), abs_of_nonneg hH, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      ((mul_le_of_le_one_right (norm_nonneg _) (heat_multiplier_le_one ht k)).trans hs)
      (norm_fst_le _) (norm_nonneg _) (by positivity)) (exp_pos _).le

def spectralSlice (f : Field) (h : ℝ) : ℝ :=
  ((2 * π) ^ 2)⁻¹ * ∫ k : Point,
    -(k.1 * k.2) * heatMultiplier h k * (transform f k).1

theorem spectral_mixture {f : Field} (hf : Integrable f) (hm : Moments f) :
    IntegrableOn (fun p : Point => exp (-p.2) * spectralSlice f (p.1*p.2)) mixDomain ∧
    compression f = ∫ p in mixDomain, exp (-p.2) * spectralSlice f (p.1*p.2) := by
  have hi := spectral_integrable hf hm
  have hg : (fun p : Point => exp (-p.2) * spectralSlice f (p.1*p.2)) =
      fun p => ((2 * π) ^ 2)⁻¹ * ∫ k : Point, spectralIntegrand f p k := by
    funext p
    unfold spectralSlice spectralIntegrand
    simp_rw [mul_assoc (exp _), integral_const_mul]
    ring
  rw [hg, integral_const_mul, integral_integral_swap hi]
  refine ⟨hi.integral_prod_left.const_mul _, ?_⟩
  unfold compression spectralIntegrand
  simp_rw [integral_mul_const, ← mixedFreq_eq]

theorem cosine_pairing {f g : Field} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun z => f z * ∫ k, g k * cos (dot k z)) ∧
    (∫ k, g k * (transform f k).1) = ∫ z, f z * ∫ k, g k * cos (dot k z) := by
  let H := fun (z k : Point) => f z * (g k * cos (dot k z))
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    refine (hf.norm.mul_prod hg.norm).mono' ?_ ?_
    · have hc : Continuous (fun t : Point × Point => cos (dot t.2 t.1)) := by unfold dot; fun_prop
      exact hf.aestronglyMeasurable.comp_fst.mul
        (hg.aestronglyMeasurable.comp_snd.mul hc.aestronglyMeasurable)
    · exact Filter.Eventually.of_forall fun ⟨z,k⟩ => by
        change ‖f z * (g k * cos (dot k z))‖ ≤ ‖f z‖ * ‖g k‖
        rw [norm_mul, norm_mul, Real.norm_eq_abs (cos _)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)) (norm_nonneg _)
  have he : (fun z => f z * ∫ k, g k * cos (dot k z)) = fun z => ∫ k, H z k := by
    funext z
    exact (integral_const_mul _ _).symm
  rw [he, integral_integral_swap hi]
  refine ⟨hi.integral_prod_left, ?_⟩
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  change g k * (∫ z, f z * cos (dot k z)) = ∫ z, H z k
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_left_comm _ _ _)

end LogEuler.Plane
