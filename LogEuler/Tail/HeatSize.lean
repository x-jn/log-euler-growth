/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Tail.Core
public import LogEuler.VelocityHeat
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Uniform weighted estimates for the velocity heat kernel. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real Module
namespace LogEuler.Plane.Picard.Tail

private theorem norm_square_le (z : Point) : ‖z‖^2 ≤ sq z := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, sq]
  rcases le_total |z.1| |z.2| with hz | hz
  · rw [max_eq_right hz, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left hz, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Uniform spatial estimate at a fixed positive heat time. -/
theorem velocityHeat_sup {h : ℝ} (hh : 0 < h) (z : Point) :
    ‖velocityHeat h z‖ ≤ 1 / (h * √h) := by
  have hp := sqrt_pos.mpr hh
  have hz : ‖z‖ * √h ≤ sq z / 4 + h := by
    nlinarith [norm_square_le z, sq_nonneg (‖z‖ - 2*√h), sq_sqrt hh.le]
  have hrad : ‖z‖ ≤ √h * exp (sq z / (4*h)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hp.le)
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_comm (√h) ‖z‖, ← mul_assoc, ← pow_two, sq_sqrt hh.le]
    convert hz using 1
    field_simp
  have hn : ‖(z.2, -z.1)‖ = ‖z‖ := by simp [Prod.norm_def, max_comm]
  rw [velocityHeat, norm_smul, Real.norm_of_nonneg (by positivity), hn]
  calc
    _ ≤ exp (-sq z / (4*h)) / (8*π*h^2) * (√h * exp (sq z / (4*h))) :=
      mul_le_mul_of_nonneg_left hrad (by positivity)
    _ = 1 / (8*π*(h * √h)) := by
      rw [neg_div, exp_neg]
      field_simp
      rw [sq_sqrt hh.le]
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_left (by positivity) (by linarith [Real.two_le_pi]))

private theorem plane_rank : finrank ℝ Point = 2 := by simp [Point, finrank_prod]

private theorem unit_weight_integrable : Integrable weight := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  have hw := integrable_one_add_norm (E := Point) (μ := (volume : Measure ℝ).prod volume)
    (r := ((4:ℕ) : ℝ)) (by norm_num [plane_rank])
  refine hw.congr (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [rpow_neg (by positivity), rpow_natCast, weight_eq]

/-- The mass of the translated test weight scales exactly as area. -/
theorem heat_weight_scale {R : ℝ} (hR : 0 < R) (x : Point) :
    Integrable (fun z => weightR R (x-z)) ∧
      (∫ z, weightR R (x-z)) = R^2 * ∫ z, weight z := by
  have hw : weightR R = fun z => weight (R⁻¹ • z) := by
    funext z
    rw [weight_eq, weightR, norm_smul, Real.norm_of_nonneg (by positivity),
      ← div_eq_inv_mul]
  have hi := unit_weight_integrable
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  rw [hw]
  refine ⟨(hi.comp_smul (inv_ne_zero hR.ne')).comp_sub_left x, ?_⟩
  rw [integral_sub_left_eq_self (fun z => weight (R⁻¹ • z)),
    Measure.integral_comp_inv_smul_of_nonneg _ weight hR.le, plane_rank, smul_eq_mul]

def heatWeightConstant : ℝ := 2 + ∫ z, weight z

theorem heatWeightConstant_ge : 2 ≤ heatWeightConstant :=
  le_add_of_nonneg_right (integral_nonneg fun z => (weight_pos z).le)

private theorem weight_constant_bound : (∫ z, weight z) ≤ heatWeightConstant :=
  le_add_of_nonneg_left zero_le_two

private theorem heat_weight_pos {R : ℝ} (hR : 0 < R) (z : Point) : 0 < weightR R z := by
  unfold weightR
  positivity

private theorem heat_weight_le_one {R : ℝ} (hR : 0 < R) (z : Point) : weightR R z ≤ 1 :=
  inv_le_one_of_one_le₀
    (one_le_pow₀ (le_add_of_nonneg_right (div_nonneg (norm_nonneg z) hR.le)))

/-- The two estimates use unit supremum of the weight and its total mass,
respectively. Both estimates are independent of the centre. -/
theorem weighted_heat_two_bounds {h R : ℝ} (hh : 0 < h) (hR : 0 < R) (x : Point) :
    Integrable (fun z => weightR R (x-z) * ‖velocityHeat h z‖) ∧
    (∫ z, weightR R (x-z) * ‖velocityHeat h z‖) ≤ 2 / √h ∧
    (∫ z, weightR R (x-z) * ‖velocityHeat h z‖) ≤
      (∫ z, weight z) * R^2 / (h * √h) := by
  obtain ⟨hw, hmass⟩ := heat_weight_scale hR x
  obtain ⟨hv, hv'⟩ := velocityHeat_l1 hh
  have hl (z : Point) : weightR R (x-z) * ‖velocityHeat h z‖ ≤ ‖velocityHeat h z‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (heat_weight_le_one hR _)
  have hi : Integrable (fun z => weightR R (x-z) * ‖velocityHeat h z‖) := by
    refine hv.norm.mono' (hw.aestronglyMeasurable.mul hv.norm.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (mul_nonneg (heat_weight_pos hR _).le (norm_nonneg _))]
    exact hl z
  refine ⟨hi, (integral_mono hi hv.norm hl).trans hv', ?_⟩
  calc
    _ ≤ ∫ z, weightR R (x-z) * (1 / (h * √h)) :=
      integral_mono hi (hw.mul_const _)
        (fun z => mul_le_mul_of_nonneg_left (velocityHeat_sup hh z) (heat_weight_pos hR _).le)
    _ = _ := by rw [integral_mul_const, hmass]; ring

/-- Interpolating across the two scales `1` and `R²` loses only one power of
`R`, for every moment in the entire interval `[1/2,1]`. -/
theorem weighted_heat_size {h R s : ℝ} (hh : 0 < h) (hR : 1 ≤ R)
    (hs : 1/2 ≤ s) (hs' : s ≤ 1) (x : Point) :
    Integrable (fun z => weightR R (x-z) * ‖velocityHeat h z‖) ∧
      (∫ z, weightR R (x-z) * ‖velocityHeat h z‖) ≤ heatWeightConstant * R * h^(-s) := by
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨hi, h₁, h₂⟩ := weighted_heat_two_bounds hh hR' x
  have hC : 0 ≤ heatWeightConstant := zero_le_two.trans heatWeightConstant_ge
  refine ⟨hi, ?_⟩
  rcases le_total h 1 with hh' | hh'
  · have he : (√h)⁻¹ ≤ h^(-s) := by
      rw [sqrt_eq_rpow, ← rpow_neg hh.le]
      exact rpow_le_rpow_of_exponent_ge hh hh' (neg_le_neg hs)
    rw [div_eq_mul_inv] at h₁
    exact h₁.trans (mul_le_mul
      (heatWeightConstant_ge.trans (le_mul_of_one_le_right hC hR)) he
      (by positivity) (by positivity))
  have he : 1 / h ≤ h^(-s) := by
    rw [one_div, ← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hh' (neg_le_neg hs')
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (mul_nonneg hC hR'.le))
  rcases le_total (√h) R with hq | hq
  · refine h₁.trans ?_
    calc
      _ = 2 * √h / h := by field_simp; rw [sq_sqrt hh.le]
      _ ≤ heatWeightConstant * R / h := div_le_div_of_nonneg_right
        (mul_le_mul heatWeightConstant_ge hq (sqrt_nonneg _) hC) hh.le
      _ = _ := by ring
  · have hw : 0 ≤ ∫ z, weight z := integral_nonneg fun z => (weight_pos z).le
    refine h₂.trans ?_
    calc
      _ = ((∫ z, weight z) * R / h) * (R / √h) := by ring
      _ ≤ (∫ z, weight z) * R / h :=
        mul_le_of_le_one_right (by positivity) ((div_le_one (sqrt_pos.mpr hh)).mpr hq)
      _ ≤ heatWeightConstant * R / h := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right weight_constant_bound hR'.le) hh.le
      _ = _ := by ring

end LogEuler.Plane.Picard.Tail
