/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Precision.Core
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! A smooth compact marker attaining its exact global slope on an axis. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology ContDiff
namespace LogEuler.Plane.Precision
open Steady
namespace Pin

/- The rational profile satisfies a² + (a')² ≤ 1 everywhere. It attains
value 1 at t = 2 and derivative 1 at t = 0. Both are small in the tail. -/
private def a (t : ℝ) := 4 * t / (4 + t^2)
private def c (t : ℝ) := (4 - t^2) / (4 + t^2)
private def d (t : ℝ) := 4 * (4 - t^2) / (4 + t^2)^2

private theorem a_deriv (t : ℝ) : HasDerivAt a (d t) t := by
  have h := ((hasDerivAt_id' t).const_mul 4).fun_div
    (((hasDerivAt_id' t).fun_pow 2).const_add 4) (by positivity)
  convert h using 1
  · rfl
  unfold d
  ring

private theorem a_smooth : ContDiff ℝ ∞ a := by
  unfold a
  fun_prop (disch := intro t; positivity)

private theorem circle (t : ℝ) : a t ^ 2 + c t ^ 2 = 1 := by
  unfold a c
  field_simp
  ring

private theorem d_abs (t : ℝ) : |d t| = |c t| * (4 / (4 + t^2)) := by
  have h : d t = c t * (4 / (4 + t^2)) := by
    unfold d c
    field_simp
  rw [h, abs_mul, abs_of_pos (show 0 < 4 / (4 + t^2) by positivity)]

private theorem disk (t : ℝ) : a t ^ 2 + d t ^ 2 ≤ 1 := by
  have hd : |d t| ≤ |c t| := by
    rw [d_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((div_le_one (by positivity)).mpr (by linarith [sq_nonneg t]))
  exact (add_le_add_right (sq_le_sq.mpr hd) _).trans_eq (circle t)

private theorem unit (t : ℝ) : |a t| ≤ 1 ∧ |d t| ≤ 1 := by
  constructor
  · nlinarith [disk t, sq_abs (a t), sq_nonneg (d t)]
  · nlinarith [disk t, sq_abs (d t), sq_nonneg (a t)]

private theorem tail {t : ℝ} (ht : 16 ≤ |t|) : |a t| ≤ 1 / 4 ∧ |d t| ≤ 1 / 4 := by
  have hb : 16 * |t| ≤ t^2 := (mul_le_mul_of_nonneg_right ht (abs_nonneg t)).trans_eq
    (by rw [← pow_two, sq_abs])
  constructor
  · rw [a, abs_div, abs_mul, abs_of_pos (show 0 < (4:ℝ) by norm_num),
      abs_of_pos (show 0 < 4 + t^2 by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · have hc : |c t| ≤ 1 := by nlinarith [circle t, sq_abs (c t), sq_nonneg (a t)]
    rw [d_abs]
    refine (mul_le_of_le_one_left (by positivity) hc).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

private def raw (z : Point) : ℝ := a z.1 * a z.2

private theorem raw_smooth : ContDiff ℝ ∞ raw :=
  (a_smooth.comp contDiff_fst).mul (a_smooth.comp contDiff_snd)

private theorem raw_deriv (z v : Point) :
    fderiv ℝ raw z v = a z.1 * (d z.2 * v.2) + a z.2 * (d z.1 * v.1) := by
  have h₁ := (a_deriv z.1).comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ))
  have h₂ := (a_deriv z.2).comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ))
  exact DFunLike.congr_fun (h₁.mul h₂).fderiv v

private theorem raw_bound (z : Point) :
    ‖fderiv ℝ raw z‖ ≤ |a z.1| * |d z.2| + |a z.2| * |d z.1| := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro v hv
  rw [Real.norm_eq_abs, raw_deriv]
  refine (abs_add_le _ _).trans ?_
  have h₁ : |v.1| ≤ 1 := (norm_fst_le v).trans_eq hv
  have h₂ : |v.2| ≤ 1 := (norm_snd_le v).trans_eq hv
  simp only [abs_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) h₂) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) h₁) (abs_nonneg _))

private theorem raw_one (z : Point) : ‖fderiv ℝ raw z‖ ≤ 1 := by
  have aux (x y : ℝ) : 2 * (|x| * |y|) ≤ x^2 + y^2 := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  refine (raw_bound z).trans ?_
  linarith [aux (a z.1) (d z.2), aux (a z.2) (d z.1), disk z.1, disk z.2]

private theorem raw_tail {z : Point} (hz : 16 ≤ ‖z‖) : ‖fderiv ℝ raw z‖ ≤ 1 / 2 := by
  refine (raw_bound z).trans ?_
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, le_max_iff] at hz
  rcases hz with hz | hz
  · exact (add_le_add
      (mul_le_mul (tail hz).1 (unit z.2).2 (abs_nonneg _) (by norm_num))
      (mul_le_mul (unit z.2).1 (tail hz).2 (abs_nonneg _) zero_le_one)).trans_eq (by norm_num)
  · exact (add_le_add
      (mul_le_mul (unit z.1).1 (tail hz).2 (abs_nonneg _) zero_le_one)
      (mul_le_mul (tail hz).1 (unit z.1).2 (abs_nonneg _) (by norm_num))).trans_eq (by norm_num)

private def shrink := (1 / 16 : ℝ) • (1 : Point →L[ℝ] Point)

private theorem shrink_small : ‖shrink‖ ≤ 1 / 16 := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) ?_
  intro v hv
  change ‖(1 / 16 : ℝ) • v‖ ≤ 1 / 16
  rw [norm_smul, Real.norm_of_nonneg (by norm_num), hv, mul_one]

private def mask (t : ℝ) : Field := cut t ∘ shrink

private theorem mask_smooth (t : ℝ) : ContDiff ℝ ∞ (mask t) :=
  (cut_smooth t).comp shrink.contDiff

private theorem mask_range (t : ℝ) (z : Point) : mask t z ∈ Icc (0:ℝ) 1 :=
  cut_range _ _

private theorem mask_small {t : ℝ} (hd : ∀ x, ‖fderiv ℝ (cut t) x‖ ≤ 1) (z : Point) :
    ‖fderiv ℝ (mask t) z‖ ≤ 1 / 16 := by
  have h := ((cut_smooth t).differentiable (by simp) (shrink z)).hasFDerivAt.comp z
    shrink.hasFDerivAt
  rw [mask, h.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (hd _) shrink_small (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

private theorem interior {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) {z : Point} (hz : ‖z‖ < 16) :
    fderiv ℝ (raw * mask t) z = fderiv ℝ raw z := by
  apply EventuallyEq.fderiv_eq
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with v hv
  have h : mask t v = 1 := by
    apply cut_one ht
    change ‖(1 / 16 : ℝ) • v‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    change ‖v‖ < 16 at hv
    linarith
  rw [Pi.mul_apply, h, mul_one]

private theorem exterior {t : ℝ} (hd : ∀ x, ‖fderiv ℝ (cut t) x‖ ≤ 1)
    {z : Point} (hz : 16 ≤ ‖z‖) : ‖fderiv ℝ (raw * mask t) z‖ ≤ 1 := by
  have hr : |raw z| ≤ 1 := by
    rw [raw, abs_mul]
    exact (mul_le_mul (unit z.1).1 (unit z.2).1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [fderiv_mul (raw_smooth.differentiable (by simp) z)
    ((mask_smooth t).differentiable (by simp) z)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (mask_range t z).1]
  exact (add_le_add
    (mul_le_mul hr (mask_small hd z) (norm_nonneg _) zero_le_one)
    (mul_le_mul (mask_range t z).2 (raw_tail hz) (norm_nonneg _) zero_le_one)).trans (by norm_num)

private theorem odd (t : ℝ) : OddOdd (raw * mask t) := by
  intro x y
  have h (z : Point) : mask t z = cut t ((1 / 16 : ℝ) • z) := rfl
  simp [h, raw, a, cut, base, sq, neg_div]

private theorem sign (t : ℝ) : agrees (raw * mask t) := by
  have hp (x : ℝ) : 0 ≤ x * a x := by
    rw [a, ← mul_div_assoc, show x * (4 * x) = 4 * x^2 by ring]
    positivity
  intro z
  rw [Pi.mul_apply, raw, ← mul_assoc, mul_mul_mul_comm]
  exact mul_nonneg (mul_nonneg (hp z.1) (hp z.2)) (mask_range t z).1

private theorem compact {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : HasCompactSupport (raw * mask t) := by
  have h : HasCompactSupport (cut t) := base_compact.comp_smul ht.1.ne'
  have hm : mask t = fun z => cut t ((1 / 16 : ℝ) • z) := by
    funext z
    rfl
  rw [hm]
  exact (h.comp_smul (show (1 / 16 : ℝ) ≠ 0 by norm_num)).mul_left (f := raw)

private theorem attained {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    fderiv ℝ (raw * mask t) (0, 2) (1, 0) = 1 := by
  have hz : ‖((0, 2) : Point)‖ < 16 := by norm_num [Prod.norm_def]
  rw [Pin.interior ht hz, raw_deriv]
  norm_num [a, d]

end Pin
open Pin

/-- A compact smooth marker whose maximum slope is attained on the positive vertical axis. -/
theorem pin : ∃ w : Field, Marker w := by
  obtain ⟨t, ht, hd⟩ := small_cut zero_lt_one
  have hw := Pin.compact ht
  have hs : ContDiff ℝ ∞ (raw * mask t) := raw_smooth.mul (mask_smooth t)
  refine ⟨raw * mask t, rapid_of_smooth_compact hs hw, hw, Pin.odd t, Pin.sign t,
    slope_le ?_, 2, by norm_num, attained ht⟩
  intro z
  rcases lt_or_ge ‖z‖ 16 with h | h
  · rw [Pin.interior ht h]
    exact raw_one z
  · exact exterior hd h

end LogEuler.Plane.Precision
