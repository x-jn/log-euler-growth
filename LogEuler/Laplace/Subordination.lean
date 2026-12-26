/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Laplace.Core
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Gamma subordination of positive-ray Laplace laws, allowing infinite total mass. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Real Filter
namespace LogEuler.Plane

/-- The shape-`b+1` gamma density on the relevant quadrant. The absolute value
in the denominator extends the normalizer measurably to negative parameters. -/
def gammaWeight (p : ℝ × ℝ) : ENNReal :=
  ENNReal.ofReal (exp (-p.2) * p.2 ^ p.1 / Gamma (|p.1| + 1))

/-- Mix over the shape parameter and retain the positive heat time. -/
def gammaMixture (μ : Measure ℝ) : Measure ℝ :=
  ((μ.prod (volume.restrict (Ioi (0 : ℝ)))).withDensity gammaWeight).map Prod.snd

instance gammaMixture_sfinite (μ : Measure ℝ) [SFinite μ] : SFinite (gammaMixture μ) := by
  unfold gammaMixture
  infer_instance

theorem measurable_gammaWeight : Measurable gammaWeight := by
  have hc : Continuous (fun b : ℝ => Gamma (|b| + 1)) := by
    apply continuousOn_univ.mp
    exact differentiableOn_Gamma_Ioi.continuousOn.comp
      (f := fun b : ℝ => |b| + 1) (by fun_prop) (fun b _ => by
        change 0 < |b| + 1
        positivity)
  exact ((measurable_snd.neg.exp.mul (measurable_snd.pow measurable_fst)).div
    (hc.measurable.comp measurable_fst)).ennreal_ofReal

private theorem gammaWeight_lt_top (ρ : Measure (ℝ × ℝ)) :
    ∀ᵐ p ∂ρ, gammaWeight p < ⊤ :=
  Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

theorem gammaMixture_positive (μ : Measure ℝ) : ∀ᵐ t ∂gammaMixture μ, 0 < t := by
  unfold gammaMixture
  apply (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioi).mpr
  apply (ae_withDensity_iff measurable_gammaWeight).mpr
  have h : ∀ᵐ p ∂μ.prod (volume.restrict (Ioi (0 : ℝ))), 0 < p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).mpr
    exact Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi
  exact h.mono fun _ hp _ => hp

private def weightedExp (q : ℝ) (p : ℝ × ℝ) : ℝ :=
  (gammaWeight p).toReal * exp (-(p.2 * q))

private theorem weightedExp_measurable (q : ℝ) : Measurable (weightedExp q) :=
  measurable_gammaWeight.ennreal_toReal.mul (measurable_snd.mul measurable_const).neg.exp

private theorem weightedExp_nonneg (q : ℝ) (p : ℝ × ℝ) : 0 ≤ weightedExp q p :=
  mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le

private theorem weightedExp_eq {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (q : ℝ) :
    weightedExp q (b,t) = exp (-t) * t ^ b / Gamma (b + 1) * exp (-(t * q)) := by
  simp only [weightedExp, gammaWeight, abs_of_nonneg hb]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- The Laplace integral of a single gamma probability density. The direct
integrability estimate precedes evaluation by the scaled gamma formula. -/
private theorem weightedExp_slice {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) :
    IntegrableOn (fun t : ℝ => weightedExp q (b,t)) (Ioi 0) ∧
      (∫ t in Ioi 0, weightedExp q (b,t)) = exp (-(b * log (1+q))) / (1+q) := by
  have hshape : 0 < b + 1 := by positivity
  have hr : 0 < 1 + q := by positivity
  have hΓ := Gamma_pos_of_pos hshape
  constructor
  · have hbase : IntegrableOn (fun t : ℝ => exp (-t) * t ^ b / Gamma (b+1)) (Ioi 0) := by
      simpa only [IntegrableOn, add_sub_cancel_right] using
        (GammaIntegral_convergent hshape).integrable.div_const (Gamma (b+1))
    apply hbase.integrable.mono' ((weightedExp_measurable q).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    dsimp only [Function.comp_apply, id_eq]
    rw [Real.norm_eq_abs, abs_of_nonneg (weightedExp_nonneg _ _), weightedExp_eq hb ht']
    exact mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht'.le hq)))
  · calc
      _ = ∫ t : ℝ in Ioi 0, (t ^ (b + 1 - 1) * exp (-((1+q) * t))) / Gamma (b+1) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        rw [weightedExp_eq hb ht, add_sub_cancel_right, show -((1+q)*t) = -t + -(t*q) by ring,
          exp_add]
        ring
      _ = (1 / (1+q)) ^ (b+1) := by
        rw [integral_div, integral_rpow_mul_exp_neg_mul_Ioi hshape hr,
          mul_div_cancel_right₀ _ hΓ.ne']
      _ = _ := by
        rw [rpow_add (by positivity), rpow_one, rpow_def_of_pos (by positivity),
          log_div one_ne_zero hr.ne', log_one, zero_sub, neg_mul, mul_comm (log _), mul_one_div]

/-- Each gamma slice has total mass one, including the shape-one endpoint. -/
theorem gammaWeight_integral {b : ℝ} (hb : 0 ≤ b) :
    (∫⁻ t in Ioi (0 : ℝ), gammaWeight (b,t)) = 1 := by
  obtain ⟨hi, he⟩ := weightedExp_slice hb (q := 0) le_rfl
  have hc := ofReal_integral_eq_lintegral_ofReal hi.integrable
    (Eventually.of_forall fun _ => weightedExp_nonneg _ _)
  have hfin (t : ℝ) : gammaWeight (b,t) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [he] at hc
  simpa only [weightedExp, mul_zero, neg_zero, exp_zero, mul_one, add_zero, log_one, div_one,
    ENNReal.ofReal_one, ENNReal.ofReal_toReal (hfin _)] using hc.symm

/-- Subordination preserves total mass as an extended nonnegative real, even for
laws with a singular low-frequency limit. -/
theorem gammaMixture_mass {μ : Measure ℝ} (hp : ∀ᵐ b ∂μ, 0 ≤ b) : gammaMixture μ univ = μ univ := by
  have hm : (fun b : ℝ => ∫⁻ t in Ioi (0 : ℝ), gammaWeight (b,t)) =ᵐ[μ] (fun _ => 1) :=
    hp.mono fun _ hb => gammaWeight_integral hb
  rw [gammaMixture, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_prod _ measurable_gammaWeight.aemeasurable, lintegral_congr_ae hm,
    lintegral_const, one_mul]

variable {μ : Measure ℝ} [SFinite μ] {F : ℝ → ℝ}

/-- Absolute convergence in both variables uses the input law only at
`log (1+q) > 0`, so no integrability at zero frequency is imposed. -/
private theorem weightedExp_prod (hf : LaplaceLaw μ F) (hp : ∀ᵐ b ∂μ, 0 ≤ b)
    {q : ℝ} (hq : 0 < q) :
    Integrable (weightedExp q) (μ.prod (volume.restrict (Ioi (0 : ℝ)))) ∧
      (∫ p, weightedExp q p ∂μ.prod (volume.restrict (Ioi (0 : ℝ)))) = subordinated F q := by
  obtain ⟨hi, he⟩ := hf _ (log_pos (lt_add_of_pos_right 1 hq))
  have hs : (fun b : ℝ => ∫ t in Ioi 0, weightedExp q (b,t)) =ᵐ[μ]
      (fun b => exp (-(b * log (1+q))) / (1+q)) :=
    hp.mono fun _ hb => (weightedExp_slice hb hq.le).2
  have hj : Integrable (weightedExp q) (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    apply (integrable_prod_iff (weightedExp_measurable q).aestronglyMeasurable).mpr
    refine ⟨hp.mono (fun _ hb => (weightedExp_slice hb hq.le).1), ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (weightedExp_nonneg _ _)]
    exact (hi.div_const (1+q)).congr hs.symm
  refine ⟨hj, ?_⟩
  rw [integral_prod _ hj, integral_congr_ae hs, integral_div, he]
  rfl

/-- The concrete heat-time law for one logarithmic substitution. -/
theorem LaplaceLaw.gamma_mixture (hf : LaplaceLaw μ F) (hp : ∀ᵐ b ∂μ, 0 ≤ b) :
    LaplaceLaw (gammaMixture μ) (subordinated F) := by
  intro q hq
  obtain ⟨hi, he⟩ := weightedExp_prod hf hp hq
  have hm : Measurable (fun t : ℝ => exp (-(t*q))) :=
    (measurable_id.mul measurable_const).neg.exp
  unfold gammaMixture
  constructor
  · apply (integrable_map_measure hm.aestronglyMeasurable measurable_snd.aemeasurable).mpr
    exact (integrable_withDensity_iff_integrable_smul' measurable_gammaWeight
      (gammaWeight_lt_top _)).mpr hi
  · rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul measurable_gammaWeight (gammaWeight_lt_top _)]
    exact he

theorem LaplaceLaw.subordinate (hf : LaplaceLaw μ F) (hp : ∀ᵐ b ∂μ, 0 ≤ b) :
    ∃ ν : Measure ℝ, SFinite ν ∧ (∀ᵐ t ∂ν, 0 < t) ∧ LaplaceLaw ν (subordinated F) :=
  ⟨gammaMixture μ, inferInstance, gammaMixture_positive μ, hf.gamma_mixture hp⟩

end LogEuler.Plane
