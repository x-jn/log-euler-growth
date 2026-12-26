/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.MixNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Interpolation of two heat bounds

The interpolation exponent depends only on the gradient scale. The factor
multiplying the power of the heat time is uniform in both variables.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace LogEuler.Plane

/-- The two estimates are compared at `M * sqrt h = 1`. -/
theorem heat_min_le_power {h M s : ℝ} (hh : 0 < h) (hM : 0 < M)
    (hs : 0 ≤ s) (hs' : 2 * s ≤ 1) :
    min (2 * M / √h) (100 / h) ≤ 100 * M ^ (2 * s) * h ^ (s - 1) := by
  have hk : 0 < M * √h := mul_pos hM (sqrt_pos_of_pos hh)
  have hid : (M * √h) ^ (2 * s) = M ^ (2 * s) * h ^ s := by
    rw [mul_rpow hM.le (sqrt_nonneg _), sqrt_eq_rpow, ← rpow_mul hh.le,
      show (1 : ℝ) / 2 * (2 * s) = s by ring]
  rw [rpow_sub_one hh.ne', ← mul_div_assoc, mul_assoc (100 : ℝ), ← hid]
  rcases le_total (M * √h) 1 with hx | hx
  · have hpow := rpow_le_rpow_of_exponent_ge hk hx hs'
    rw [rpow_one] at hpow
    refine (min_le_left _ _).trans ?_
    calc
      2 * M / √h = 2 * M * √h / (√h * √h) :=
        (mul_div_mul_right _ _ (sqrt_pos_of_pos hh).ne').symm
      _ ≤ _ := by
        rw [mul_self_sqrt hh.le]
        exact div_le_div_of_nonneg_right (by linarith) hh.le
  · exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (by linarith [one_le_rpow hx (show 0 ≤ 2 * s by positivity)]) hh.le)

/-- Convexity between `Gamma 1 = Gamma 2 = 1` controls the pole at zero. -/
theorem heat_gamma_bound {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    Gamma s / s ≤ 1 / s ^ 2 := by
  have hconv := convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 from one_pos)
    (show (2 : ℝ) ∈ Ioi 0 from two_pos) (sub_nonneg.mpr hs') hs.le (by ring)
  have htwo : Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one, one_mul]
  simp only [smul_eq_mul, Gamma_one, htwo, mul_one, sub_add_cancel] at hconv
  rw [show (1 - s) + s * 2 = s + 1 by ring, Gamma_add_one hs.ne'] at hconv
  calc
    Gamma s / s = s * Gamma s / s ^ 2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hconv (sq_nonneg _)

/-- Concrete witnesses for the scale-dependent Mellin estimate. -/
theorem heat_interpolation_at {M : ℝ} (hM : 1 ≤ M) :
    let s := (2 + 2 * log M)⁻¹
    0 < s ∧ (∀ h : ℝ, 0 < h →
      min (2 * M / √h) (100 / h) ≤ 100 * exp 1 * h ^ (s - 1)) ∧
    100 * exp 1 * (Gamma s / s) ≤ 400 * exp 1 * (1 + log M) ^ 2 := by
  let s := (2 + 2 * log M)⁻¹
  have hl := log_nonneg hM
  have hp : 0 < 2 + 2 * log M := by linarith
  have hs : 0 < s := inv_pos.mpr hp
  have hs' : 2 * s ≤ 1 := by
    unfold s
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    linarith
  have hpow : M ^ (2 * s) ≤ exp 1 := by
    rw [rpow_def_of_pos (zero_lt_one.trans_le hM), exp_le_exp]
    unfold s
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hp]
    linarith
  refine ⟨hs, fun h hh => ?_, ?_⟩
  · exact (heat_min_le_power hh (zero_lt_one.trans_le hM) hs.le hs').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
        (rpow_nonneg hh.le _))
  · have hg := heat_gamma_bound hs (by linarith : s ≤ 1)
    calc
      _ ≤ 100 * exp 1 * (1 / s ^ 2) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by
        simp only [s, inv_pow, one_div, inv_inv]
        ring

theorem heat_interpolation : ∃ C : ℝ, 1 ≤ C ∧ ∀ M : ℝ, 1 ≤ M →
    ∃ s : ℝ, 0 < s ∧ ∃ A : ℝ, 0 ≤ A ∧
    (∀ h : ℝ, 0 < h → min (2 * M / √h) (100 / h) ≤ A * h ^ (s - 1)) ∧
    A * (Gamma s / s) ≤ C * (1 + log M) ^ 2 := by
  refine ⟨400 * exp 1, by linarith [one_le_exp (zero_le_one : (0 : ℝ) ≤ 1)], fun M hM => ?_⟩
  obtain ⟨hs,hb,hg⟩ := heat_interpolation_at hM
  exact ⟨_, hs, 100 * exp 1, by positivity, hb, hg⟩

/-- Integrating the minimum against the exact heat mixture costs at most
two logarithms. Integrability is established before evaluating the integral. -/
theorem heat_min_mixture {M : ℝ} (hM : 1 ≤ M) :
    IntegrableOn (fun p : Point => exp (-p.2) *
      min (2 * M / √(p.1 * p.2)) (100 / (p.1 * p.2))) mixDomain ∧
    (∫ p in mixDomain, exp (-p.2) * min (2 * M / √(p.1 * p.2)) (100 / (p.1 * p.2))) ≤
      400 * exp 1 * (1 + log M) ^ 2 := by
  let s := (2 + 2 * log M)⁻¹
  let F (p : Point) := exp (-p.2) * min (2 * M / √(p.1 * p.2)) (100 / (p.1 * p.2))
  let G (p : Point) := 100 * exp 1 * (exp (-p.2) * (p.1 * p.2) ^ (s - 1))
  obtain ⟨hs,hb,hg⟩ := heat_interpolation_at hM
  have hi : IntegrableOn G mixDomain :=
    ((mix_moment_integrable_iff _).mpr hs).integrable.const_mul (100 * exp 1)
  have hle (p : Point) (hp : p ∈ mixDomain) : F p ≤ G p := by
    unfold F G
    rw [mul_left_comm (100 * exp 1)]
    exact mul_le_mul_of_nonneg_left (hb _ (mul_pos hp.1.1 hp.2)) (exp_pos _).le
  have hf : IntegrableOn F mixDomain := by
    have hm : Measurable F := by unfold F; fun_prop
    apply hi.integrable.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
    have hpos : 0 < p.1 * p.2 := mul_pos hp.1.1 hp.2
    have hn : 0 ≤ F p := by unfold F; positivity
    rw [Real.norm_of_nonneg hn]
    exact hle p hp
  refine ⟨hf, (setIntegral_mono_on hf hi measurableSet_mixDomain hle).trans ?_⟩
  unfold G
  rw [integral_const_mul, mix_moment_eq hs]
  exact hg

end LogEuler.Plane
