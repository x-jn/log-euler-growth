/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Laplace.Core
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Laplace representation of the derivative of a fractional power

The measure for exponents below one lives on the open positive ray. At
exponent one the required mass is concentrated at zero. The primitive
identities are separate and hold for every positive exponent.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace LogEuler.Plane

private theorem scaled_gamma_integrable {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    IntegrableOn (fun b : ℝ => b ^ (a - 1) * exp (-(q * b))) (Ioi 0) := by
  have hi := (integrableOn_Ioi_comp_mul_left_iff
    (fun b : ℝ => exp (-b) * b ^ (a - 1)) 0 hq).mpr (by simpa using GammaIntegral_convergent ha)
  apply (integrable_mul_const_iff (isUnit_iff_ne_zero.mpr (rpow_pos_of_pos hq (a - 1)).ne') _).mp
  apply hi.integrable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
  rw [mul_rpow hq.le (mem_Ioi.mp hb).le]
  ring

/-- Density on the open ray, with the normalization for differentiating `q^p`. -/
def fractionalSeed (p : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun b => ENNReal.ofReal (p / Gamma (1 - p) * b ^ ((1 - p) - 1)))

theorem fractionalSeed_law {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    SFinite (fractionalSeed p) ∧ (∀ᵐ b ∂fractionalSeed p, 0 < b) ∧
      LaplaceLaw (fractionalSeed p) (derivativeLaw p) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let w := fun b : ℝ => ENNReal.ofReal (p / Gamma (1 - p) * b ^ ((1 - p) - 1))
  have ha := sub_pos.mpr hp1
  have hg := Gamma_pos_of_pos ha
  have hw : Measurable w := by unfold w; fun_prop
  have hf : ∀ᵐ b ∂ν, w b < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  change SFinite (ν.withDensity w) ∧ (∀ᵐ b ∂ν.withDensity w, 0 < b) ∧
    LaplaceLaw (ν.withDensity w) (derivativeLaw p)
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [ae_withDensity_iff hw]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    exact fun _ => hb
  intro q hq
  have he : (fun b : ℝ => (w b).toReal • exp (-(b * q))) =ᵐ[ν]
      (fun b : ℝ => p / Gamma (1 - p) * (b ^ ((1 - p) - 1) * exp (-(q * b)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    have hb' := mem_Ioi.mp hb
    unfold w
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm b q, mul_assoc]
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hw hf]
    exact ((scaled_gamma_integrable ha hq).integrable.const_mul _).congr he.symm
  · rw [integral_withDensity_eq_integral_toReal_smul hw hf, integral_congr_ae he,
      integral_const_mul]
    unfold ν
    rw [integral_rpow_mul_exp_neg_mul_Ioi ha hq, one_div, inv_rpow hq.le,
      ← rpow_neg hq.le, neg_sub, derivativeLaw]
    field_simp

theorem power_seed {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ μ : Measure ℝ, SFinite μ ∧ (∀ᵐ b ∂μ, 0 ≤ b) ∧ LaplaceLaw μ (derivativeLaw p) := by
  rcases hp1.eq_or_lt with he | hlt
  · subst p
    refine ⟨Measure.dirac 0, inferInstance, ?_, ?_⟩
    · exact (ae_dirac_iff measurableSet_Ici).mpr le_rfl
    intro q _
    refine ⟨integrable_dirac (by finiteness), ?_⟩
    simp [integral_dirac, derivativeLaw]
  obtain ⟨hμ,hae,hL⟩ := fractionalSeed_law hp hlt
  exact ⟨fractionalSeed p, hμ, hae.mono (fun _ hb => hb.le), hL⟩

/-- Sharp range for this positive-measure representation. The restriction
on the exponent is a fact about the seed, without any dynamical conclusion. -/
theorem power_seed_iff {p : ℝ} (hp : 0 < p) :
    (∃ μ : Measure ℝ, SFinite μ ∧ (∀ᵐ b ∂μ, 0 ≤ b) ∧ LaplaceLaw μ (derivativeLaw p)) ↔ p ≤ 1 := by
  refine ⟨?_, power_seed hp⟩
  rintro ⟨μ, _, hμ, hL⟩
  obtain ⟨h₁, e₁⟩ := hL 1 one_pos
  obtain ⟨h₂, e₂⟩ := hL 2 two_pos
  have hm : derivativeLaw p 2 ≤ derivativeLaw p 1 := by
    rw [← e₂, ← e₁]
    refine integral_mono_ae h₂ h₁ ?_
    filter_upwards [hμ] with b hb
    exact exp_le_exp.mpr (by linarith)
  unfold derivativeLaw at hm
  rw [one_rpow, mul_le_mul_iff_right₀ hp] at hm
  by_contra! h
  exact hm.not_gt (one_lt_rpow one_lt_two (sub_pos.mpr h))

private theorem sq_log_continuous :
    Continuous (fun q : ℝ => single (√q)) := by
  unfold single
  exact (show Continuous (fun q : ℝ => 1 + (√q) ^ 2) by fun_prop).log (fun _ => by positivity)

private theorem sq_log_value {q : ℝ} (hq : 0 ≤ q) :
    single (√q) = log (1 + q) := by rw [single, sq_sqrt hq]

private theorem sq_log_deriv {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun r : ℝ => single (√r)) (1 / (1 + q)) q := by
  have hd : HasDerivAt (fun r : ℝ => log (1 + r)) (1 / (1 + q)) q :=
    ((hasDerivAt_id' q).const_add 1).log (by positivity)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hq] with r hr
  exact sq_log_value (mem_Ioi.mp hr).le

theorem logPower_primitive {p : ℝ} (hp : 0 < p) :
    Continuous (fun q => logPower p (√q)) ∧ logPower p 0 = 0 ∧
    ∀ q : ℝ, 0 < q →
      HasDerivAt (fun r => logPower p (√r)) (subordinated (derivativeLaw p) q) q := by
  refine ⟨sq_log_continuous.rpow_const (fun _ => Or.inr hp.le), ?_, ?_⟩
  · simp [logPower, single, zero_rpow hp.ne']
  intro q hq
  have hs : 0 < single (√q) := by rw [sq_log_value hq.le]; exact log_pos (by linarith)
  apply ((sq_log_deriv hq).rpow_const (p := p) (Or.inl hs.ne')).congr_deriv
  rw [sq_log_value hq.le, subordinated, derivativeLaw]
  ring

theorem doublePower_primitive {p : ℝ} (hp : 0 < p) :
    Continuous (fun q => doublePower p (√q)) ∧ doublePower p 0 = 0 ∧
    ∀ q : ℝ, 0 < q → HasDerivAt (fun r => doublePower p (√r))
      (subordinated (subordinated (derivativeLaw p)) q) q := by
  have hc : Continuous (fun q : ℝ => log (1 + single (√q))) := by
    apply Continuous.log (continuous_const.add sq_log_continuous)
    intro q
    change 1 + single (√q) ≠ 0
    have hs : 0 ≤ single (√q) := log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
    positivity
  refine ⟨hc.rpow_const (fun _ => Or.inr hp.le), ?_, ?_⟩
  · simp [doublePower, single, zero_rpow hp.ne']
  intro q hq
  have hs : 0 < single (√q) := by rw [sq_log_value hq.le]; exact log_pos (by linarith)
  have hs' : 0 < log (1 + single (√q)) := log_pos (by linarith)
  have hd := ((sq_log_deriv hq).const_add 1).log
    (show 1 + single (√q) ≠ 0 by positivity)
  apply (hd.rpow_const (p := p) (Or.inl hs'.ne')).congr_deriv
  rw [sq_log_value hq.le, subordinated, subordinated, derivativeLaw]
  ring

end LogEuler.Plane
