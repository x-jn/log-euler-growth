/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Laplace.Core

/-!
# Mellin moments of a positive heat law

The heat measure need not be finite. All identities are confined to positive
heat times and positive squared frequencies. Product integrability is proved
before exchanging the two integrals.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace LogEuler.Plane

variable {m : ℝ → ℝ} {μ : Measure ℝ}

private def joint (s : ℝ) (p : ℝ × ℝ) : ℝ := p.1 ^ (s-1) * exp (-(p.2 * p.1))

private theorem joint_measurable (s : ℝ) : Measurable (joint s) := by
  unfold joint
  fun_prop

private theorem joint_norm {q : ℝ} (hq : 0 < q) (s h : ℝ) :
    ‖joint s (q,h)‖ = joint s (q,h) :=
  Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hq.le _) (exp_pos _).le)

private theorem joint_heat (hm : HeatLaw m μ) {q : ℝ} (hq : 0 < q) (s : ℝ) :
    (∫ h, joint s (q,h) ∂μ) = q ^ (s-1) * (m (√q) / q) := by
  dsimp only [joint]
  rw [integral_const_mul, (hm.2 q hq).2]

private theorem joint_frequency {s : ℝ} (hs : 0 < s) {h : ℝ} (hh : 0 < h) :
    (∫ q in Ioi (0 : ℝ), joint s (q,h)) = h ^ (-s) * Real.Gamma s := by
  dsimp only [joint]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs hh, one_div, inv_rpow hh.le, rpow_neg hh.le]

variable [SFinite μ]

/-- The negative heat-time moment of order s is the Mellin integral of the
Laplace transform divided by Γ(s). -/
theorem HeatLaw.mellin (hm : HeatLaw m μ) {s : ℝ} (hs : 0 < s)
    (hint : IntegrableOn (fun q : ℝ => q ^ (s-1) * (m (Real.sqrt q) / q)) (Ioi 0)) :
    Integrable (fun h : ℝ => h ^ (-s)) μ ∧
      (∫ h, h ^ (-s) ∂μ) =
        (∫ q in Ioi (0 : ℝ), q ^ (s-1) * (m (Real.sqrt q) / q)) / Real.Gamma s := by
  have hg := (Real.Gamma_pos_of_pos hs).ne'
  have hi : Integrable (joint s) ((volume.restrict (Ioi 0)).prod μ) := by
    refine (integrable_prod_iff (joint_measurable s).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      exact (hm.2 q hq).1.const_mul (q ^ (s-1))
    · refine hint.integrable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      rw [← joint_heat hm hq s]
      exact integral_congr_ae (ae_of_all _ fun h => (joint_norm hq s h).symm)
  have he : (fun h => ∫ q in Ioi (0 : ℝ), joint s (q,h)) =ᵐ[μ]
      (fun h => h ^ (-s) * Real.Gamma s) := hm.1.mono fun _ hh => joint_frequency hs hh
  have hprod := hi.integral_prod_right.congr he
  constructor
  · exact (hprod.div_const (Real.Gamma s)).congr
      (ae_of_all _ fun _ => mul_div_cancel_right₀ _ hg)
  · apply (eq_div_iff hg).mpr
    rw [← integral_mul_const, ← integral_congr_ae he, ← integral_prod_symm _ hi, integral_prod _ hi]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hq => joint_heat hm hq s

/-- Finiteness of the Mellin integral is also necessary. -/
theorem HeatLaw.mellin_iff (hm : HeatLaw m μ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun q : ℝ => q ^ (s-1) * (m (Real.sqrt q) / q)) (Ioi 0) ↔
      Integrable (fun h : ℝ => h ^ (-s)) μ := by
  refine ⟨fun hint => (hm.mellin hs hint).1, fun h => ?_⟩
  have hi : Integrable (joint s) ((volume.restrict (Ioi 0)).prod μ) := by
    refine (integrable_prod_iff' (joint_measurable s).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hm.1] with r hr
      by_contra hn
      have he := joint_frequency hs hr
      rw [integral_undef hn] at he
      exact (mul_pos (rpow_pos_of_pos hr _) (Gamma_pos_of_pos hs)).ne he
    · refine (h.mul_const (Gamma s)).congr ?_
      filter_upwards [hm.1] with r hr
      rw [← joint_frequency hs hr]
      exact setIntegral_congr_fun measurableSet_Ioi (fun q hq => (joint_norm hq s r).symm)
  refine hi.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
  exact joint_heat hm hq s

private theorem half_power {r : ℝ} (hr : 0 < r) :
    2 * r ^ (-(1/2 : ℝ)) = 2 / Real.sqrt r := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hr.le, div_eq_mul_inv (2 : ℝ)]

/-- The half-order moment controls the L¹ velocity kernel. -/
theorem HeatLaw.mass (hm : HeatLaw m μ)
    (hint : IntegrableOn (fun q : ℝ => q ^ ((1:ℝ)/2-1) * (m (Real.sqrt q) / q)) (Ioi 0)) :
    Integrable (fun h : ℝ => 2 / Real.sqrt h) μ := by
  have h := (hm.mellin (s := 1/2) (by norm_num) hint).1
  refine (h.const_mul 2).congr ?_
  exact hm.1.mono fun _ hr => half_power hr

/-- The half-order frequency criterion characterizes absolute finiteness,
including for measures of infinite total mass. -/
theorem HeatLaw.mass_iff (hm : HeatLaw m μ) :
    Integrable (fun h : ℝ => 2 / Real.sqrt h) μ ↔
      IntegrableOn (fun q : ℝ => q ^ ((1:ℝ)/2-1) * (m (Real.sqrt q) / q)) (Ioi 0) := by
  refine ⟨fun h => (hm.mellin_iff (s := 1/2) (by norm_num)).mpr ?_, hm.mass⟩
  refine (h.div_const (2 : ℝ)).congr ?_
  filter_upwards [hm.1] with r hr
  rw [← half_power hr, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]

/-- Exact value of the heat mass in terms of the given multiplier. -/
theorem HeatLaw.heatMass_eq (hm : HeatLaw m μ)
    (hint : IntegrableOn (fun q : ℝ => q ^ ((1:ℝ)/2-1) * (m (Real.sqrt q) / q)) (Ioi 0)) :
    heatMass μ = 2 * ((∫ q in Ioi (0 : ℝ),
      q ^ ((1:ℝ)/2-1) * (m (Real.sqrt q) / q)) / Real.Gamma (1/2)) := by
  have he : (fun h : ℝ => 2 * h ^ (-(1/2 : ℝ))) =ᵐ[μ] (fun h => 2 / Real.sqrt h) :=
    hm.1.mono fun _ hr => half_power hr
  rw [heatMass, ← integral_congr_ae he, integral_const_mul,
    (hm.mellin (s := 1/2) (by norm_num) hint).2]

end LogEuler.Plane
