/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.VelocityHeat

/-! Cancellation and absolute moments for the mixed derivative of the planar
heat kernel. We use the coordinate maximum norm in the first moment. -/

@[expose] public section
noncomputable section
open Real MeasureTheory
namespace LogEuler.Plane

private theorem mixedHeat_factor (h : ℝ) (z : Point) :
    let q := 1 / (4 * h)
    mixedHeat h z = (z.1 * exp (-q * z.1 ^ 2)) * (z.2 * exp (-q * z.2 ^ 2)) /
      (16 * π * h ^ 3) := by
  dsimp only [mixedHeat, sq]
  rw [show -(z.1 ^ 2 + z.2 ^ 2) / (4 * h) =
    -(1 / (4 * h)) * z.1 ^ 2 + -(1 / (4 * h)) * z.2 ^ 2 by ring, exp_add]
  ring

/-- Cancellation by oddness of either coordinate factor. -/
theorem mixedHeat_mean_zero {h : ℝ} (hh : 0 < h) : (∫ z, mixedHeat h z) = 0 := by
  let q := 1 / (4 * h)
  let B := fun x : ℝ => x * exp (-q * x ^ 2)
  have hq : 0 < q := by unfold q; positivity
  have hB : (∫ x, B x) = 0 := by
    simpa only [mul_zero, cos_zero, mul_one, B] using (gaussian_x_cos hq 0).2
  have he : mixedHeat h = fun z : Point => B z.1 * B z.2 / (16 * π * h ^ 3) :=
    funext (mixedHeat_factor h)
  rw [he, integral_div, Measure.volume_eq_prod ℝ ℝ, integral_prod_mul B B, hB, zero_mul, zero_div]

/-- The first absolute moment of the one-dimensional Gaussian. -/
private theorem absolute_gaussian {q : ℝ} (hq : 0 < q) :
    (∫ x : ℝ, |x * exp (-q * x ^ 2)|) = q⁻¹ := by
  have hpos : (∫ x : ℝ in Set.Ioi 0, x * exp (-q * x ^ 2)) = (2 * q)⁻¹ := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    push_cast
    exact integral_mul_cexp_neg_mul_sq (b := q) hq
  have ha : (∫ x : ℝ in Set.Ioi 0, |x * exp (-q * x ^ 2)|) = (2 * q)⁻¹ := by
    refine Eq.trans ?_ hpos
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact abs_of_nonneg (mul_nonneg (Set.mem_Ioi.mp hx).le (exp_pos _).le)
  have hr := integral_comp_neg_Ioi 0 (fun x => |x * exp (-q * x ^ 2)|)
  simp only [neg_zero, neg_sq, neg_mul, abs_neg] at hr
  rw [← integral_add_compl (s := Set.Ioi 0) measurableSet_Ioi
    (integrable_mul_exp_neg_mul_sq hq).abs, Set.compl_Ioi]
  simp only [neg_mul] at ha ⊢
  rw [← hr, ha]
  ring

/-- Exact L¹ mass with the normalization of `mixedHeat`. -/
theorem mixedHeat_mass {h : ℝ} (hh : 0 < h) :
    (∫ z, |mixedHeat h z|) = 1 / (π * h) := by
  let q := 1 / (4 * h)
  let B := fun x : ℝ => |x * exp (-q * x ^ 2)|
  have hq : 0 < q := by unfold q; positivity
  have he (z : Point) : |mixedHeat h z| = B z.1 * B z.2 / (16 * π * h ^ 3) := by
    rw [mixedHeat_factor, abs_div, abs_of_pos (by positivity : 0 < 16 * π * h ^ 3), abs_mul]
  simp_rw [he]
  rw [integral_div, Measure.volume_eq_prod ℝ ℝ, integral_prod_mul B B]
  dsimp only [B]
  rw [absolute_gaussian hq]
  unfold q
  field_simp
  norm_num

private theorem coord_square (z : Point) : ‖z‖ ^ 2 ≤ sq z := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, sq]
  rcases le_total |z.1| |z.2| with h | h
  · rw [max_eq_right h, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Widening the Gaussian by a factor two absorbs the mixed monomial. -/
theorem mixedHeat_gaussian_le {h : ℝ} (hh : 0 < h) (z : Point) :
    |mixedHeat h z| ≤ 1 / (4 * π * h ^ 2) * exp (-sq z / (8 * h)) := by
  have hxy : |z.1 * z.2| ≤ sq z / 2 := by
    rw [abs_le, sq]
    constructor
    · nlinarith [sq_nonneg (z.1 + z.2)]
    · nlinarith [sq_nonneg (z.1 - z.2)]
  have hs : sq z / (8 * h) ≤ exp (sq z / (8 * h)) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  rw [mixedHeat, abs_mul, abs_div, abs_of_pos (exp_pos _),
    abs_of_pos (by positivity : 0 < 16 * π * h ^ 3)]
  calc
    _ ≤ sq z / 2 / (16 * π * h ^ 3) * exp (-sq z / (4 * h)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hxy (by positivity)) (exp_pos _).le
    _ = 1 / (4 * π * h ^ 2) * (sq z / (8 * h) * exp (-sq z / (4 * h))) := by
      field_simp
      ring
    _ ≤ 1 / (4 * π * h ^ 2) * (exp (sq z / (8 * h)) * exp (-sq z / (4 * h))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (exp_pos _).le) (by positivity)
    _ = _ := by
      rw [← exp_add, show sq z / (8 * h) + -sq z / (4 * h) = -sq z / (8 * h) by ring]

/-- Widen once more to absorb the norm. -/
theorem mixedHeat_weighted_gaussian_le {h : ℝ} (hh : 0 < h) (z : Point) :
    ‖z‖ * |mixedHeat h z| ≤ (√h / (2 * π * h ^ 2)) * exp (-sq z / (16 * h)) := by
  have hp := sqrt_pos.mpr hh
  have h₀ : ‖z‖ ≤ 2 * √h * (sq z / (16 * h) + 1) := by
    have ht : 8 * √h * ‖z‖ ≤ sq z + 16 * h := by
      nlinarith [coord_square z, sq_nonneg (‖z‖ - 4 * √h), Real.sq_sqrt hh.le]
    have hl := mul_le_mul_of_nonneg_left ht hp.le
    rw [← mul_assoc, ← mul_assoc, mul_comm (√h) 8, mul_assoc 8, Real.mul_self_sqrt hh.le] at hl
    field_simp
    linarith
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  calc
    _ ≤ 2 * √h * exp (sq z / (16 * h)) *
        (1 / (4 * π * h ^ 2) * exp (-sq z / (8 * h))) :=
      mul_le_mul h₁ (mixedHeat_gaussian_le hh z) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm, ← exp_add, show sq z / (16 * h) + -sq z / (8 * h) =
        -sq z / (16 * h) by ring]
      ring

/-- Integrable first absolute moment in the coordinate maximum norm. -/
theorem mixedHeat_weighted_l1 {h : ℝ} (hh : 0 < h) :
    Integrable (fun z => ‖z‖ * |mixedHeat h z|) ∧
    (∫ z, ‖z‖ * |mixedHeat h z|) ≤ 8 / √h := by
  let q := 1 / (16 * h)
  let A := fun x : ℝ => exp (-q * x ^ 2)
  let G := fun z : Point => A z.1 * A z.2
  let C := √h / (2 * π * h ^ 2)
  have hq : 0 < q := by unfold q; positivity
  have hA : Integrable A := integrable_exp_neg_mul_sq hq
  have hG : Integrable G := hA.mul_prod hA
  have hmass : (∫ z, G z) = 16 * π * h := by
    dsimp only [G]
    rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_mul A A]
    dsimp only [A]
    rw [integral_gaussian, Real.mul_self_sqrt (by positivity)]
    unfold q
    field_simp
  have hb (z : Point) : ‖z‖ * |mixedHeat h z| ≤ C * G z := by
    have he : exp (-sq z / (16 * h)) = G z := by
      dsimp only [G, A, q, sq]
      rw [← exp_add]
      congr 1
      ring
    rw [← he]
    exact mixedHeat_weighted_gaussian_le hh z
  have hm := hG.const_mul C
  have hi : Integrable (fun z => ‖z‖ * |mixedHeat h z|) := by
    refine hm.mono' (by unfold mixedHeat sq; fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
    exact hb z
  refine ⟨hi, (integral_mono hi hm hb).trans_eq ?_⟩
  rw [integral_const_mul, hmass]
  unfold C
  field_simp
  rw [Real.sq_sqrt hh.le]
  ring

/-- The common numerical constant is independent of the heat time. -/
theorem mixedHeat_bounds {h : ℝ} (hh : 0 < h) :
    (∫ z, mixedHeat h z) = 0 ∧ (∫ z, |mixedHeat h z|) ≤ 100 / h ∧
    Integrable (fun z => ‖z‖ * |mixedHeat h z|) ∧
    (∫ z, ‖z‖ * |mixedHeat h z|) ≤ 100 / Real.sqrt h := by
  obtain ⟨hi, hb⟩ := mixedHeat_weighted_l1 hh
  refine ⟨mixedHeat_mean_zero hh, ?_, hi, hb.trans
    (div_le_div_of_nonneg_right (by norm_num) (sqrt_nonneg _))⟩
  rw [mixedHeat_mass hh, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ pi_pos).mpr (by linarith [two_le_pi])) hh.le

end LogEuler.Plane
