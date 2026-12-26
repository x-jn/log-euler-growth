/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Heat
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section
open Real MeasureTheory Filter
namespace LogEuler.Plane

/-- Real cosine transform at angular frequency z. -/
theorem gaussian_cos {h : ℝ} (hh : 0 < h) (z : ℝ) :
    (∫ x : ℝ, exp (-h * x ^ 2) * cos (x * z)) = √(π / h) * exp (-z ^ 2 / (4 * h)) := by
  have hh' : 0 < (h : ℂ).re := hh
  have hi : Integrable (fun x : ℝ =>
      Complex.exp (Complex.I * z * x) * Complex.exp (-(h : ℂ) * x ^ 2)) := by
    simp_rw [← Complex.exp_add, add_comm (Complex.I * (z : ℂ) * _)]
    simpa using (integrable_cexp_quadratic hh' (Complex.I * z) 0)
  have hm : ((π : ℂ) / h) ^ (1 / 2 : ℂ) =
      (↑(√(π / h)) : ℂ) := by
    rw [sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have hw := integral_re hi
  change (∫ x : ℝ, (Complex.exp (Complex.I * z * x) *
    Complex.exp (-(h : ℂ) * x ^ 2)).re) = _ at hw
  rw [fourierIntegral_gaussian hh' (z : ℂ), hm] at hw
  have hr : -(z : ℂ) ^ 2 / (4 * h) = ↑(-z ^ 2 / (4 * h) : ℝ) := by
    push_cast
    rfl
  rw [hr, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at hw
  refine Eq.trans ?_ hw
  apply integral_congr_ae
  filter_upwards with x
  rw [← Complex.exp_add, Complex.exp_re, ← Complex.ofReal_pow]
  simp [-Complex.ofReal_pow, Complex.mul_re, Complex.mul_im, mul_comm x z]

/-- The first cosine moment is absolutely integrable and vanishes by reflection. -/
theorem gaussian_x_cos {h : ℝ} (hh : 0 < h) (z : ℝ) :
    Integrable (fun x : ℝ => x * exp (-h * x ^ 2) * cos (x * z)) ∧
    (∫ x : ℝ, x * exp (-h * x ^ 2) * cos (x * z)) = 0 := by
  constructor
  · exact (integrable_mul_exp_neg_mul_sq hh).mul_bdd (g := fun x => cos (x * z)) (c := 1)
      (by fun_prop) (ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs] using abs_cos_le_one (x * z))
  have hn := integral_neg_eq_self (fun x : ℝ => x * exp (-h * x ^ 2) * cos (x * z)) volume
  simp only [neg_sq, neg_mul, Real.cos_neg, integral_neg] at hn
  simp only [neg_mul]
  linarith only [hn]

/-- Differentiate the angular frequency in the cosine transform.
The derivative is dominated by the integrable first absolute moment. -/
theorem gaussian_x_sin {h : ℝ} (hh : 0 < h) (z : ℝ) :
    (∫ x : ℝ, x * exp (-h * x ^ 2) * sin (x * z)) =
    √(π / h) * exp (-z ^ 2 / (4 * h)) * (z / (2 * h)) := by
  have hcos := (integrable_exp_neg_mul_sq hh).mul_bdd
    (g := fun x => cos (x * z)) (c := 1) (by fun_prop)
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using abs_cos_le_one (x * z))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (x₀ := z) (F := fun t x : ℝ => exp (-h * x ^ 2) * cos (x * t))
    (F' := fun t x : ℝ => -(x * exp (-h * x ^ 2) * sin (x * t)))
    (s := Set.univ) univ_mem (Eventually.of_forall fun _ => by fun_prop)
    hcos (by fun_prop)
    (ae_of_all _ fun x t _ => by
      rw [norm_neg, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by
        simpa only [Real.norm_eq_abs] using abs_sin_le_one (x * t)))
    (integrable_mul_exp_neg_mul_sq hh).norm
    (ae_of_all _ fun x t _ => by
      convert! (((hasDerivAt_id' t).const_mul x).cos).const_mul (exp (-h * x ^ 2)) using 1
      ring)
  have hd := hmain.2
  simp_rw [gaussian_cos hh, integral_neg] at hd
  have he := (((((hasDerivAt_id' z).pow 2).neg).div_const (4 * h)).exp).const_mul (√(π / h))
  have heq := hd.unique he
  norm_num at heq ⊢
  rw [← neg_inj, heq]
  ring

private theorem freq_split (h : ℝ) (k : Point) :
    -(k.1 * k.2) * heatMultiplier h k =
      -((k.1 * exp (-h * k.1 ^ 2)) * (k.2 * exp (-h * k.2 ^ 2))) := by
  rw [heatMultiplier, sq, mul_add, exp_add]
  ring

/-- Mixed frequency moments are absolutely integrable at any positive heat time. -/
theorem heat_freq_integrable {h : ℝ} (hh : 0 < h) :
    Integrable (fun k : Point => -(k.1 * k.2) * heatMultiplier h k) := by
  simp_rw [freq_split]
  exact ((integrable_mul_exp_neg_mul_sq hh).mul_prod
    (integrable_mul_exp_neg_mul_sq hh)).neg

/-- Absolute convergence in the mixed inverse transform. -/
theorem heat_freq_cos_integrable {h : ℝ} (hh : 0 < h) (z : Point) :
    Integrable (fun k : Point => -(k.1 * k.2) * heatMultiplier h k * cos (dot k z)) := by
  exact (heat_freq_integrable hh).mul_bdd (g := fun k => cos (dot k z)) (c := 1)
    (by unfold dot; fun_prop) (ae_of_all _ fun k => by
      simpa only [Real.norm_eq_abs] using abs_cos_le_one (dot k z))

/-- With angular Fourier variables and inverse normalization `(2π)⁻²`,
the mixed derivative multiplier is `-k₁ k₂`. -/
theorem heat_fourier_mixed {h : ℝ} (hh : 0 < h) (z : Point) :
    ((2 * π)^2)⁻¹ * (∫ k : Point, -(k.1 * k.2) * heatMultiplier h k * cos (dot k z)) =
      mixedHeat h z := by
  let S := fun a x : ℝ => x * exp (-h * x ^ 2) * sin (x * a)
  let C := fun a x : ℝ => x * exp (-h * x ^ 2) * cos (x * a)
  have hS (a : ℝ) : Integrable (S a) :=
    (integrable_mul_exp_neg_mul_sq hh).mul_bdd (g := fun x => sin (x * a)) (c := 1)
      (by fun_prop) (ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs] using abs_sin_le_one (x * a))
  have hC (a : ℝ) : Integrable (C a) := (gaussian_x_cos hh a).1
  have hsplit (k : Point) :
      -(k.1 * k.2) * heatMultiplier h k * cos (dot k z) =
        S z.1 k.1 * S z.2 k.2 - C z.1 k.1 * C z.2 k.2 := by
    rw [freq_split, dot, cos_add]
    dsimp [S, C]
    ring
  simp_rw [hsplit]
  rw [show (volume : Measure Point) = (volume : Measure ℝ).prod volume from rfl,
      integral_sub ((hS _).mul_prod (hS _)) ((hC _).mul_prod (hC _)),
      integral_prod_mul (S z.1) (S z.2), integral_prod_mul (C z.1) (C z.2)]
  dsimp [S, C]
  rw [(gaussian_x_cos hh z.1).2, zero_mul, sub_zero,
    gaussian_x_sin hh, gaussian_x_sin hh, mixedHeat, sq,
    show -(z.1 ^ 2 + z.2 ^ 2) / (4 * h) =
      -z.1 ^ 2 / (4 * h) + -z.2 ^ 2 / (4 * h) by ring, exp_add]
  have hsq := Real.sq_sqrt (show 0 ≤ π / h by positivity)
  field_simp
  ring_nf at hsq ⊢
  rw [hsq]
  field_simp

/-- Absolute convergence in the spatial variable for each positive heat time. -/
theorem mixedHeat_integrable {h : ℝ} (hh : 0 < h) : Integrable (mixedHeat h) := by
  have hi := heat_freq_integrable (h := 1 / (4 * h)) (by positivity)
  refine (hi.neg.div_const (16 * π * h ^ 3)).congr ?_
  filter_upwards with k
  dsimp only [mixedHeat, heatMultiplier, Pi.neg_apply]
  rw [show -(1 / (4 * h)) * sq k = -sq k / (4 * h) by ring]
  ring

end LogEuler.Plane

