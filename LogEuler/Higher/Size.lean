/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Higher.Nested

/-!
# Higher heat profiles retain the two translation estimates

The dot product is bounded in the maximum norm on the plane. Two integrations
against heat velocities cost at most a constant times the reciprocal heat time.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real
namespace LogEuler.Plane.Higher

private theorem neg_dot_le (x y : Point) :
    |-dot x y| ≤ 2 * ‖x‖ * ‖y‖ := by
  rw [abs_neg, dot]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs,
    ← Real.norm_eq_abs, mul_assoc, two_mul]
  exact add_le_add
    (mul_le_mul (norm_fst_le x) (norm_fst_le y) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le x) (norm_snd_le y) (norm_nonneg _) (norm_nonneg _))

private theorem nested_bounds {h C : ℝ} (hh : 0 < h) {F : Point → Point}
    (hm : Measurable F) (hf : Size F (h/2) C) :
    let V := ∫ z, ‖velocityHeat (h/4) z‖
    Size (nested h F) (h/2) (2 * V * V * C) := by
  let U := velocityHeat (h/4)
  let G (a b z : Point) := (-dot (U a) (U b)) • F (z-a-b)
  have hu : Integrable U := (velocityHeat_l1 (show 0 < h/4 by positivity)).1
  have hum : Measurable U := by unfold U velocityHeat sq; fun_prop
  have hg (a : Point) : Measurable (Function.uncurry (G a)) := by
    change Measurable fun p : Point × Point => (-dot (U a) (U p.1)) • F (p.2-a-p.1)
    unfold dot
    fun_prop
  have hga (a b : Point) : Size (G a b) (h/2) (2 * ‖U a‖ * ‖U b‖ * C) := by
    simpa only [G, sub_add_eq_sub_sub] using
      (hf.translate (a+b)).smul_le (neg_dot_le (U a) (U b))
  let V := ∫ b, ‖U b‖
  have hinner (a : Point) :
      Size (fun z => ∫ b, G a b z) (h/2) (2 * ‖U a‖ * V * C) := by
    have hb := Size.integral (hg a) ((hu.norm.const_mul (2 * ‖U a‖)).mul_const C) (hga a)
    rw [integral_mul_const, integral_const_mul] at hb
    exact hb
  have hout : Measurable (Function.uncurry (fun a z => ∫ b, G a b z)) := by
    have hmg : Measurable (fun p : (Point × Point) × Point => G p.1.1 p.2 p.1.2) := by
      unfold G dot
      fun_prop
    exact (hmg.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have ha := Size.integral hout (((hu.norm.const_mul 2).mul_const V).mul_const C) hinner
  rw [integral_mul_const, integral_mul_const, integral_const_mul] at ha
  exact ha

private theorem Size.double_time {h C D : ℝ} {F : Point → Point}
    (hf : Size F (h/2) C) (hh : 0 < h) (hc : 0 ≤ C) (hd : 2 * C ≤ D) :
    Size F h D := by
  refine ⟨hf.1, hf.2.1.trans ?_, fun x y => (hf.2.2 x y).trans ?_⟩
  · have htwo : √2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [Real.sqrt_div hh.le, show C / (√h / √2) = √2 * C / √h by field_simp]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right htwo hc).trans hd) (sqrt_nonneg _)
  · rw [show C / (h/2) = 2 * C / h by field_simp]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd hh.le) (norm_nonneg _)

/-- Two heat-velocity convolutions at time `h/4`, normalized by `h * 2^n`,
preserve the size class with an explicit constant independent of heat time. -/
theorem size_succ_bound (n : ℕ) {C : ℝ} (hC : 0 ≤ C) {h : ℝ} (hh : 0 < h)
    {F : Point → Point} (hm : Measurable F) (hf : Size F (h/2) C) :
    Size (fun z => (h * (2:ℝ)^n) • nested h F z) h (64 * 2^n * C) := by
  let V := ∫ z, ‖velocityHeat (h/4) z‖
  have hV : 0 ≤ V := integral_nonneg fun _ => norm_nonneg _
  have hV' : V ≤ 2 / √(h/4) := (velocityHeat_l1 (by positivity : 0 < h/4)).2
  have hv : h * V^2 ≤ 16 := by
    calc
      _ ≤ h * (2 / √(h/4))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV hV' _) hh.le
      _ = 16 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
        field_simp
        norm_num
  have ht : |h * (2:ℝ)^n| ≤ h * 2^n := (abs_of_pos (by positivity)).le
  have hN : Size (nested h F) (h/2) (2 * V * V * C) := nested_bounds hh hm hf
  refine (hN.smul_le ht).double_time hh (by positivity) ?_
  calc
    _ = (4 * 2^n * C) * (h * V^2) := by ring
    _ ≤ (4 * 2^n * C) * 16 := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by ring

theorem size_succ (n : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ h : ℝ, 0 < h → ∀ F : Point → Point,
      Measurable F → Size F (h/2) C →
      Size (fun z => (h * (2:ℝ)^n) • nested h F z) h D := by
  refine ⟨64 * 2^n * C, ?_, fun _ hh _ hm hf =>
    size_succ_bound n (zero_le_one.trans hC) hh hm hf⟩
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))) hC

end LogEuler.Plane.Higher
