/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.HeatShift

/-! The mixed derivative is a product of components of the rotated heat
gradient at twice the heat time. This transfers its L¹ translation estimate. -/

@[expose] public section
noncomputable section
open MeasureTheory Real
namespace LogEuler.Plane

/-- Exact same-point factorization with the two velocity signs accounted for. -/
theorem mixedHeat_factor (h : ℝ) (z : Point) :
    mixedHeat h z =
      -(64 * π * h) * ((velocityHeat (2 * h) z).1 * (velocityHeat (2 * h) z).2) := by
  simp only [mixedHeat, velocityHeat, Nat.cast_ofNat, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have he : exp (-sq z / (4 * h)) = exp (-sq z / (4 * (2 * h))) ^ 2 := by
    rw [pow_two, ← exp_add]
    congr 1
    ring
  rw [he]
  by_cases hh : h = 0
  · simp [hh]
  · field_simp
    ring

private theorem radial_weight {h : ℝ} (hh : 0 < h) (z : Point) :
    ‖z‖ * exp (-sq z / (8 * h)) ≤ 4 * √h := by
  have hs : ‖z‖ ^ 2 ≤ sq z := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, sq]
    rcases le_total |z.1| |z.2| with h | h
    · rw [max_eq_right h, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hx := Real.sqrt_pos_of_pos hh
  have hy := Real.sq_sqrt hh.le
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  apply (mul_le_mul_iff_left₀ hx).mp
  calc
    _ ≤ (sq z + 8 * h) / 2 := by nlinarith [sq_nonneg (‖z‖ - √h)]
    _ = 4 * √h * (sq z / (8 * h) + 1) * √h := by
      field_simp
      nlinarith

/-- Uniform spatial bound at the time appearing in the product formula. -/
theorem velocityHeat_double_sup {h : ℝ} (hh : 0 < h) (z : Point) :
    ‖velocityHeat (2 * h) z‖ ≤ 1 / (8 * π * h * √h) := by
  have hx := Real.sqrt_pos_of_pos hh
  rw [velocityHeat, norm_smul, Real.norm_of_nonneg (by positivity),
    show ‖(z.2, -z.1)‖ = ‖z‖ by simp [Prod.norm_def, max_comm]]
  simp only [Nat.cast_ofNat]
  rw [show (4:ℝ) * (2 * h) = 8 * h by ring]
  calc
    _ = ‖z‖ * exp (-sq z / (8 * h)) / (32 * π * h ^ 2) := by ring
    _ ≤ 4 * √h / (32 * π * h ^ 2) :=
      div_le_div_of_nonneg_right (radial_weight hh z) (by positivity)
    _ = _ := by field_simp; rw [Real.sq_sqrt hh.le]; ring

private theorem product_difference {R : ℝ} {u v : Point} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    |u.1 * u.2 - v.1 * v.2| ≤ 2 * R * ‖u - v‖ := by
  have hr : 0 ≤ R := (norm_nonneg _).trans hu
  rw [show u.1 * u.2 - v.1 * v.2 = u.2 * (u.1 - v.1) + v.1 * (u.2 - v.2) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs,
    ← Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul ((norm_snd_le u).trans hu) (norm_fst_le (u - v))
    (norm_nonneg _) hr) (mul_le_mul ((norm_fst_le v).trans hv) (norm_snd_le (u - v))
    (norm_nonneg _) hr)).trans_eq ?_
  ring

theorem mixedHeat_sub_le_velocity {h : ℝ} (hh : 0 < h) (z w : Point) :
    |mixedHeat h z - mixedHeat h w| ≤
      (16 / √h) * ‖velocityHeat (2 * h) z - velocityHeat (2 * h) w‖ := by
  rw [mixedHeat_factor, mixedHeat_factor, ← mul_sub, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ 64 * π * h)]
  have hp := product_difference (velocityHeat_double_sup hh z) (velocityHeat_double_sup hh w)
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 64 * π * h)).trans_eq ?_
  field_simp
  ring

private theorem mixedHeat_sub_comm (h : ℝ) (z x : Point) :
    mixedHeat h (z - x) = mixedHeat h (x - z) := by
  rw [← neg_sub x z]
  simp only [mixedHeat, sq, Prod.fst_neg, Prod.snd_neg, neg_mul_neg, neg_sq]

theorem mixedHeat_shift_integrable {h : ℝ} (hh : 0 < h) (x y : Point) :
    Integrable (fun z => |mixedHeat h (z - x) - mixedHeat h (z - y)|) := by
  have hi := mixedHeat_integrable hh
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  exact ((hi.comp_sub_right x).sub (hi.comp_sub_right y)).abs

/-- The mixed derivative has L¹ translation modulus at most
`192 * ‖x-y‖ / h^(3/2)`. -/
theorem mixedHeat_shift_le {h : ℝ} (hh : 0 < h) (x y : Point) :
    (∫ z, |mixedHeat h (z - x) - mixedHeat h (z - y)|) ≤
      (192 / (h * √h)) * ‖x - y‖ := by
  have hh' : 0 < 2 * h := by positivity
  have h₂ := (velocityHeat_shift_integrable hh' x y).norm.const_mul (16 / √h)
  refine (integral_mono (mixedHeat_shift_integrable hh x y) h₂ (fun z => ?_)).trans ?_
  · rw [mixedHeat_sub_comm h z x, mixedHeat_sub_comm h z y]
    exact mixedHeat_sub_le_velocity hh _ _
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (velocityHeat_shift_le hh' x y)
      (by positivity : 0 ≤ 16 / √h)).trans_eq ?_
    ring

theorem mixedHeat_shift {h : ℝ} (hh : 0 < h) (x y : Point) :
    (∫ z, |mixedHeat h (z - x) - mixedHeat h (z - y)|) ≤
      (10000 / (h * √h)) * ‖x - y‖ :=
  (mixedHeat_shift_le hh x y).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (norm_nonneg _))

end LogEuler.Plane
