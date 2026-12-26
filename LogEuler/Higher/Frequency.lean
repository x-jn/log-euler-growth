/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Higher.Core

/-! Absolute convergence of the polynomially weighted rotated heat multiplier. -/
@[expose] public section
noncomputable section
open Real MeasureTheory
namespace LogEuler.Plane.Higher

/-- Half of the Gaussian absorbs the polynomial, uniformly in the time scale. -/
theorem symbol_le_half (n : ℕ) {h : ℝ} (hh : 0 < h) (k : Point) :
    symbol n h k ≤ (2 : ℝ)^n * n.factorial * heatMultiplier (h/2) k := by
  have hx := sq_nn k
  have hp := Real.pow_div_factorial_le_exp (h * sq k / 2) (by positivity) n
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  unfold symbol heatMultiplier
  calc
    _ = (2 : ℝ)^n * (h * sq k / 2)^n * exp (-h * sq k) := by
      rw [← mul_pow, show 2 * (h * sq k / 2) = h * sq k by ring]
    _ ≤ (2 : ℝ)^n * (exp (h * sq k / 2) * n.factorial) * exp (-h * sq k) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ hfac).mp hp) (by positivity)) (exp_pos _).le
    _ = _ := by
      rw [mul_comm (exp _) (n.factorial : ℝ), ← mul_assoc, mul_assoc _ (exp _), ← exp_add,
        show h * sq k / 2 + -h * sq k = -(h / 2) * sq k by ring]

theorem rotated_integrable (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun k : Point => symbol n h k • (k.2,-k.1)) := by
  have hi : Integrable (fun k : Point => heatMultiplier (h/2) k • (k.2,-k.1)) := by
    refine ((heat_freq_first_integrable (half_pos hh)).prodMk
      (heat_freq_second_integrable (half_pos hh))).congr ?_
    filter_upwards with k
    apply Prod.ext <;> simp [smul_eq_mul, mul_comm]
  refine (hi.norm.const_mul ((2 : ℝ)^n * n.factorial)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold symbol heatMultiplier sq
    fun_prop
  · filter_upwards with k
    have hx := sq_nn k
    have hp : 0 ≤ symbol n h k := by unfold symbol heatMultiplier; positivity
    have he : 0 ≤ heatMultiplier (h/2) k := (exp_pos _).le
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (symbol_le_half n hh k) (norm_nonneg _)

/-- Absolute convergence of the sine profile at each positive time and each point. -/
theorem profile_integrable_freq (n : ℕ) {h : ℝ} (hh : 0 < h) (z : Point) :
    Integrable (fun k : Point => symbol n h k • (sin (dot k z) • (k.2,-k.1))) := by
  refine (rotated_integrable n hh).norm.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold symbol heatMultiplier sq dot
    fun_prop
  · filter_upwards with k
    rw [smul_comm (symbol n h k), norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)

/-- Measurability in both the heat time and the spatial variable. -/
theorem profile_measurable (n : ℕ) : Measurable (Function.uncurry (profile n)) := by
  have hm : Continuous (fun p : (ℝ × Point) × Point =>
      symbol n p.1.1 p.2 • (sin (dot p.2 p.1.2) • (p.2.2, -p.2.1))) := by
    unfold symbol heatMultiplier sq dot
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.const_smul ((2 * π)^2)⁻¹

end LogEuler.Plane.Higher
