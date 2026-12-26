/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Steady.Core

/-! Unit Gaussian mass and heat averaging of bounded measurable fields. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
namespace LogEuler.Plane.Steady

/-- The planar heat kernel at positive time is an integrable probability density. -/
theorem green_mass {h : ℝ} (hh : 0 < h) :
    Integrable (green h) ∧ (∫ z, green h z) = 1 := by
  let q := 1 / (4 * h)
  have hq : 0 < q := by unfold q; positivity
  let G := fun x : ℝ => exp (-q * x^2)
  have hi : Integrable G := integrable_exp_neg_mul_sq hq
  have he : green h = fun z : Point => G z.1 * G z.2 / (4 * π * h) := by
    funext z
    unfold green G q sq
    rw [← exp_add]
    congr 2
    ring
  rw [he]
  refine ⟨(hi.mul_prod hi).div_const _, ?_⟩
  rw [integral_div, Measure.volume_eq_prod ℝ ℝ, integral_prod_mul G G]
  unfold G
  rw [integral_gaussian, Real.mul_self_sqrt (by positivity)]
  unfold q
  field_simp

private theorem shifted_green {h : ℝ} (hh : 0 < h) (x : Point) :
    Integrable (fun y => green h (x-y)) ∧ (∫ y, green h (x-y)) = 1 := by
  obtain ⟨hi, he⟩ := green_mass hh
  rw [Measure.volume_eq_prod ℝ ℝ] at hi he ⊢
  exact ⟨hi.comp_sub_left x, (integral_sub_left_eq_self (green h) _ x).trans he⟩

private theorem warm_majorant {g : Field} (hg : Bdd g) {h : ℝ} (hh : 0 < h)
    (x y : Point) : ‖g y * green h (x-y)‖ ≤ green h (x-y) := by
  have hp : 0 ≤ green h (x-y) := by unfold green; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  exact mul_le_of_le_one_left hp (hg.2 _)

theorem warm_integrable {g : Field} (hg : Bdd g) {h : ℝ} (hh : 0 < h) (x : Point) :
    Integrable (fun y => g y * green h (x - y)) := by
  have hi := (shifted_green hh x).1
  exact hi.mono' (hg.1.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (Eventually.of_forall (warm_majorant hg hh x))

theorem warm_abs {g : Field} (hg : Bdd g) {h : ℝ} (hh : 0 < h) (x : Point) :
    |warm h g x| ≤ 1 := by
  obtain ⟨hi, he⟩ := shifted_green hh x
  rw [warm, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono (warm_integrable hg hh x).norm hi (warm_majorant hg hh x)).trans_eq he)

theorem warm_measurable {g : Field} (hg : Bdd g) :
    Measurable (fun p : ℝ × Point => warm p.1 g p.2) := by
  have hm : Measurable (fun q : (ℝ × Point) × Point =>
      g q.2 * green q.1.1 (q.1.2 - q.2)) :=
    (hg.1.comp measurable_snd).mul (by unfold green sq; fun_prop)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Both heat times are positive on the mixture domain, so the scalar
heat average is bounded there by one. -/
theorem stream_integrable {g : Field} (hg : Bdd g) (x : Point) :
    IntegrableOn (fun p : Point => exp (-p.2) * warm (p.1 * p.2) g x) mixDomain := by
  have hp : Measurable (fun p : Point => (p.1 * p.2, x)) := by fun_prop
  have hm := (warm_measurable hg).comp hp
  simp only [Function.comp_def] at hm
  have hi := mix_integrable.integrable
  refine hi.mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (warm_abs hg (mul_pos hp.1.1 hp.2) x)

end LogEuler.Plane.Steady
