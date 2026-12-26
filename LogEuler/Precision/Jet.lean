/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Precision.Core

/-! Quantitative first and second derivative bounds for saturated equilibria. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Precision

open Steady

variable {g : Field} {ε M A B : ℝ}

private theorem velocity_lip (hg : Bdd g) (hd : Differentiable ℝ g)
    (hb : ∀ x, ‖fderiv ℝ g x‖ ≤ M) (x y : Point) :
    ‖vel g x - vel g y‖ ≤ M * ‖x-y‖ * (4 * √π) := by
  have hm : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  rw [vel, vel, ← integral_sub (vel_convolution_integrable hg x) (vel_convolution_integrable hg y)]
  refine (norm_integral_le_of_norm_le (singleKernel_integrable.norm.const_mul (M * ‖x-y‖)) ?_).trans ?_
  swap
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left singleKernel_l1 (by positivity)
  filter_upwards with z
  rw [← sub_smul, norm_smul]
  have h := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hd p) (fun p _ => hb p) (mem_univ (y-z)) (mem_univ (x-z))
  rw [sub_sub_sub_cancel_right] at h
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

private def J : ℝ := ‖unrot‖ * (4 * √π)

private theorem stream_bound (hg : Bdd g) (x : Point) : ‖unrot (vel g x)‖ ≤ J :=
  (unrot.le_opNorm _).trans (mul_le_mul_of_nonneg_left (vel_bound hg x) (norm_nonneg _))

private theorem stream_lip (hg : Bdd g) (x y : Point) :
    ‖stream g x - stream g y‖ ≤ J * ‖x-y‖ := by
  obtain ⟨hd, hr⟩ := stream_deriv hg
  apply (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hd p) _ (mem_univ y) (mem_univ x)
  intro p _
  rw [← unrot_rot, hr]
  exact stream_bound hg p

private theorem jet_bound (hg : Bdd g) (hd : Differentiable ℝ g) (hu : g = Update ε g)
    (ha : ∀ t, ‖deriv sigmoid t‖ ≤ A) (hb : ∀ t, ‖deriv (deriv sigmoid) t‖ ≤ B)
    (x y : Point) :
    ‖fderiv ℝ g x‖ ≤ A * ‖ε⁻¹‖ * J ∧
    ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ (A^2+B) * (‖ε⁻¹‖*J)^2 * ‖x-y‖ := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (ha 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  let a := fun z => deriv sigmoid (stream g z / ε) * ε⁻¹
  let H := fun z => unrot (vel g z)
  have h₁ (z : Point) : ‖a z‖ ≤ A * ‖ε⁻¹‖ := by
    dsimp only [a]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ha _) (norm_nonneg _)
  have hm (z : Point) : ‖fderiv ℝ g z‖ ≤ A * ‖ε⁻¹‖ * J := by
    rw [fixed_derivative hg hu, norm_smul]
    exact mul_le_mul (h₁ z) (stream_bound hg z) (norm_nonneg _) (by positivity)
  have hv : ‖H x - H y‖ ≤ ‖unrot‖ * (A * ‖ε⁻¹‖ * J * ‖x-y‖ * (4 * √π)) := by
    dsimp [H]
    rw [← map_sub]
    exact (unrot.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (velocity_lip hg hd hm x y) (norm_nonneg _))
  have hs : ContDiff ℝ ∞ sigmoid := by unfold sigmoid; fun_prop
  have hs' := (contDiff_infty_iff_deriv.mp hs).2.differentiable (by simp)
  have h₂ : ‖a x - a y‖ ≤ B * (J * ‖x-y‖ * ‖ε⁻¹‖) * ‖ε⁻¹‖ := by
    dsimp only [a]
    rw [← sub_mul, norm_mul]
    have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun p _ => hs' p) (fun p _ => hb p)
      (mem_univ (stream g y / ε)) (mem_univ (stream g x / ε))
    rw [← sub_div, div_eq_mul_inv (stream g x - stream g y), norm_mul] at h
    exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (stream_lip hg x y) (norm_nonneg _)) hB)) (norm_nonneg _)
  refine ⟨hm x, ?_⟩
  rw [fixed_derivative hg hu, fixed_derivative hg hu]
  change ‖a x • H x - a y • H y‖ ≤ _
  rw [show a x • H x - a y • H y = (a x-a y) • H x + a y • (H x-H y) by
    apply ContinuousLinearMap.ext
    intro v
    change a x * H x v - a y * H y v = (a x-a y) * H x v + a y * (H x v-H y v)
    ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h₃ : 0 ≤ J := (norm_nonneg _).trans (stream_bound hg x)
  refine (add_le_add (mul_le_mul h₂ (stream_bound hg x) (norm_nonneg _) (by positivity))
    (mul_le_mul (h₁ y) hv (norm_nonneg _) (by positivity))).trans_eq ?_
  unfold J
  ring

/-- The Lipschitz constant of the first derivative can be chosen uniformly of
order at most the inverse fourth power of the plateau radius. -/
theorem quantitative_equilibria :
    ∃ C D : ℝ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∃ g : Field,
      Profile g ∧ ContDiff ℝ ∞ g ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ C / r^2) ∧
      (∀ x, fderiv ℝ g x (vel g x) = 0) ∧
      (∀ z : Point, r ≤ z.1 → r ≤ z.2 → g z = 1) ∧
      ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ D / r^4 * ‖x-y‖ := by
  obtain ⟨b, hb, hq⟩ := fixed_of_lower green_lower
  have hs : ContDiff ℝ ∞ sigmoid := by unfold sigmoid; fun_prop
  have hs' := (contDiff_infty_iff_deriv.mp hs).2
  have hc : HasCompactSupport (deriv sigmoid) := by
    simpa only [div_one] using sigmoid_tail zero_lt_one
  obtain ⟨A, ha⟩ := hc.exists_bound_of_continuous hs'.continuous
  obtain ⟨B, hB⟩ := hc.deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.mp hs').2.continuous
  let C := A / b * J
  let D := (A^2+B) * (J / b)^2
  refine ⟨max 1 C, max 1 D, le_max_left _ _, le_max_left _ _, fun r hr => ?_⟩
  obtain ⟨g, hg, hu, hp⟩ := hq r hr
  obtain ⟨hd, hv⟩ := stream_deriv hg.1
  have he := mul_pos hb (pow_pos hr.1 2)
  have hsm := bootstrap he hg.1 hu hd hv
  have hj := jet_bound hg.1 (hsm.differentiable (by simp)) hu ha hB
  refine ⟨g, hg, hsm, fun x => (hj x x).1.trans ?_, ?_, hp, fun x y => (hj x y).2.trans ?_⟩
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right 1 C) (sq_nonneg _))
    unfold C
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos he, mul_inv]
    exact le_of_eq (by ring)
  · intro x
    rw [fixed_derivative hg.1 hu]
    change _ * unrot (vel g x) (vel g x) = 0
    rw [unrot_apply, mul_comm (vel g x).2, sub_self, mul_zero]
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right 1 D) (by positivity))
    unfold D
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos he, mul_inv]
    exact le_of_eq (by ring)

theorem smooth_equilibria :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∃ g : Field,
      Profile g ∧ ContDiff ℝ ∞ g ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ C / r^2) ∧
      (∀ x, fderiv ℝ g x (vel g x) = 0) ∧
      (∀ z : Point, r ≤ z.1 → r ≤ z.2 → g z = 1) ∧
      ∃ H : ℝ, 1 ≤ H ∧ ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ H * ‖x-y‖ := by
  obtain ⟨C, D, hC, _, h⟩ := quantitative_equilibria
  refine ⟨C, hC, fun r hr => ?_⟩
  obtain ⟨g, hg, hs, hm, ha, hp, hj⟩ := h r hr
  refine ⟨g, hg, hs, hm, ha, hp, max 1 (D/r^4), le_max_left _ _, fun x y => (hj x y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end LogEuler.Plane.Precision
