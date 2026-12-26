/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Heat
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A positive mixture over an open strip. The mixed frequency identity
also holds at zero, even though the potential was assigned zero there. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace LogEuler.Plane

theorem measurableSet_mixDomain : MeasurableSet mixDomain :=
  measurableSet_Ioo.prod measurableSet_Ioi

theorem sq_nn (k : Point) : 0 ≤ sq k :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem mix_integrable : IntegrableOn (fun p : Point => exp (-p.2)) mixDomain := by
  have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo 0 1) :=
    ((continuous_const (y := (1:ℝ))).integrableOn_Icc (μ := volume) (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
  have h := h1.integrable.mul_prod (integrableOn_exp_neg_Ioi 0).integrable
  rw [Measure.prod_restrict] at h
  simpa only [IntegrableOn, mixDomain, Measure.volume_eq_prod ℝ ℝ, one_mul] using h

theorem heat_multiplier_le_one {p : Point} (hp : p ∈ mixDomain) (k : Point) :
    heatMultiplier (p.1 * p.2) k ≤ 1 := by
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg hp.1.1.le hp.2.le)) (sq_nn k)

theorem mix_exp_integrable (k : Point) :
    IntegrableOn (fun p : Point => exp (-p.2) * heatMultiplier (p.1 * p.2) k)
      mixDomain := by
  apply mix_integrable.integrable.mono'
  · unfold heatMultiplier
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
  have he : 0 ≤ heatMultiplier (p.1 * p.2) k := (exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le he)]
  exact mul_le_of_le_one_right (exp_pos _).le (heat_multiplier_le_one hp k)

theorem integral_reciprocal_linear {v : ℝ} (hv : 0 < v) :
    ∫ a in Ioo (0:ℝ) 1, 1 / (1 + a * v) = log (1 + v) / v := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  have ha : ∀ a ∈ uIcc (0:ℝ) 1, 0 < 1 + a * v := by
    intro a ha
    rw [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at ha
    have := ha.1
    positivity
  have hc : ContinuousOn (fun a => 1 / (1 + a * v)) (uIcc (0:ℝ) 1) :=
    continuousOn_const.div (by fun_prop) (fun a h => (ha a h).ne')
  have hd : ∀ a ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun r => log (1 + r * v) / v) (1 / (1 + a * v)) a := by
    intro a han
    have hh := ha a han
    convert ((((hasDerivAt_id' a).mul_const v).const_add (1:ℝ)).log hh.ne').div_const v using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp

theorem mix_positive_frequency {k : Point} (hk : 0 < sq k) :
    (∫ p in mixDomain, exp (-p.2) * heatMultiplier (p.1 * p.2) k) =
      potential single (√(sq k)) := by
  rw [potential, ite_eq_right (Real.sqrt_pos.mpr hk).ne', single, Real.sq_sqrt hk.le,
    ← integral_reciprocal_linear hk]
  unfold mixDomain
  rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ (mix_exp_integrable k)]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro a ha
  have he : -(1 + a * sq k) < 0 := neg_lt_zero.mpr
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha.1.le hk.le))
  simp only [heatMultiplier, ← Real.exp_add,
    show ∀ b : ℝ, -b + -(a * b) * sq k = -(1 + a * sq k) * b by intro; ring]
  rw [integral_exp_mul_Ioi he, mul_zero, Real.exp_zero, neg_div_neg_eq]

theorem mixedFreq_eq (k : Point) :
    mixedFreq k = ∫ p in mixDomain,
      exp (-p.2) * (-(k.1 * k.2) * heatMultiplier (p.1 * p.2) k) := by
  simp_rw [mul_left_comm (exp _) (-(k.1 * k.2)), integral_const_mul]
  rcases (sq_nn k).eq_or_lt with hk | hk
  · have h0 : k.1 = 0 := by unfold sq at hk; nlinarith [sq_nonneg k.2]
    simp [mixedFreq, h0]
  rw [mix_positive_frequency hk]
  rfl

end LogEuler.Plane
