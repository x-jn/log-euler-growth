/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Mixture
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Exact moments of the time parameter in the single-log heat mixture. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace LogEuler.Plane

private theorem mix_moment_factor (s : ℝ) :
    EqOn (fun p : Point => exp (-p.2) * (p.1 * p.2) ^ (s - 1))
      (fun p : Point => p.1 ^ (s - 1) * (exp (-p.2) * p.2 ^ (s - 1))) mixDomain := by
  intro p hp
  dsimp only
  rw [mul_rpow hp.1.1.le hp.2.le]
  ring

/-- The sharp range of absolute convergence, including the open endpoint at zero. -/
theorem mix_moment_integrable_iff (s : ℝ) :
    IntegrableOn (fun p : Point => exp (-p.2) * (p.1 * p.2) ^ (s - 1)) mixDomain ↔ 0 < s := by
  rw [integrableOn_congr_fun (mix_moment_factor s) measurableSet_mixDomain, IntegrableOn,
    mixDomain, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  have ha : IntegrableOn (fun a : ℝ => a ^ (s - 1)) (Ioo 0 1) ↔ 0 < s := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have : NeZero (volume.restrict (Ioi (0 : ℝ))) := by
      constructor
      intro hz
      have hu : volume.restrict (Ioi (0 : ℝ)) univ = 0 := by rw [hz]; rfl
      rw [Measure.restrict_apply_univ] at hu
      exact (isOpen_Ioi.measure_pos volume nonempty_Ioi).ne' hu
    obtain ⟨b,hb,hb'⟩ := (h.prod_left_ae.and (ae_restrict_mem measurableSet_Ioi)).exists
    have hpos : 0 < exp (-b) * b ^ (s - 1) := mul_pos (exp_pos _) (rpow_pos_of_pos hb' _)
    exact ha.mp ((integrable_mul_const_iff (isUnit_iff_ne_zero.mpr hpos.ne')
      (fun a : ℝ => a ^ (s - 1))).mp hb)
  · intro hs
    exact (ha.mpr hs).integrable.mul_prod (GammaIntegral_convergent hs).integrable

/-- Mellin integral of the time parameter `a b` against `da exp(-b) db`. -/
theorem mix_moment_eq {s : ℝ} (hs : 0 < s) :
    (∫ p in mixDomain, exp (-p.2) * (p.1 * p.2) ^ (s - 1)) = Gamma s / s := by
  have ha : (∫ a in Ioo (0 : ℝ) 1, a ^ (s - 1)) = 1 / s := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, one_rpow, zero_rpow hs.ne', sub_zero]
  rw [setIntegral_congr_fun measurableSet_mixDomain (mix_moment_factor s), mixDomain,
    Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul (fun a : ℝ => a ^ (s - 1))
      (fun b : ℝ => exp (-b) * b ^ (s - 1)), ha, ← Gamma_eq_integral hs]
  ring

private theorem mix_norm_factor :
    EqOn (fun p : Point => exp (-p.2) * (2 / sqrt (p.1 * p.2)))
      (fun p : Point => 2 * (exp (-p.2) * (p.1 * p.2) ^ ((1 : ℝ) / 2 - 1))) mixDomain := by
  intro p hp
  dsimp only
  rw [sqrt_eq_rpow, show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num,
    rpow_neg (mul_nonneg hp.1.1.le hp.2.le), div_eq_mul_inv]
  ring

theorem mix_norm_integrable :
    IntegrableOn (fun p : Point => exp (-p.2) * (2 / sqrt (p.1 * p.2))) mixDomain := by
  rw [integrableOn_congr_fun mix_norm_factor measurableSet_mixDomain]
  exact ((mix_moment_integrable_iff _).mpr one_half_pos).integrable.const_mul 2

theorem mix_norm_eq :
    (∫ p in mixDomain, exp (-p.2) * (2 / sqrt (p.1 * p.2))) = 4 * sqrt π := by
  rw [setIntegral_congr_fun measurableSet_mixDomain mix_norm_factor, integral_const_mul,
    mix_moment_eq one_half_pos, Gamma_one_half_eq]
  ring

end LogEuler.Plane
