/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Core
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Order.ExtendFrom

/-! Approximation on the positive heat-time ray through the compact coordinate
`x = exp (-t)`. Limits are taken at the two open ends, so no value of the
quotient at `t = 0` is used. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace LogEuler.Plane.Higher

private theorem negLog_left_one :
    Tendsto (fun x : ℝ => -log x) (𝓝[<] 1) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : ContinuousAt (fun x : ℝ => -log x) 1 :=
      (continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).neg
    simpa only [log_one, neg_zero] using (h.continuousWithinAt (s := Iio 1)).tendsto
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
    exact neg_pos.mpr (log_neg hx.1 hx.2)

private theorem exponential_approx {g : ℝ → ℝ} {a b ε : ℝ}
    (hc : ContinuousOn g (Ioi 0))
    (hl : Tendsto g (𝓝[>] 0) (𝓝 a)) (hr : Tendsto g atTop (𝓝 b)) (he : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, 0 < t → |g t - p.eval (exp (-t))| ≤ ε := by
  let F := fun x => g (-log x)
  have hF : ContinuousOn F (Ioo (0:ℝ) 1) := by
    apply hc.comp' (f := fun x => -log x)
    · have hlog : ContinuousOn log (Ioo (0:ℝ) 1) :=
        continuousOn_log.mono (fun x hx => (show x ≠ 0 from hx.1.ne'))
      exact hlog.neg
    · exact fun _ hx => neg_pos.mpr (log_neg hx.1 hx.2)
  have h₀ : Tendsto F (𝓝[>] 0) (𝓝 b) :=
    hr.comp (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  have h₁ : Tendsto F (𝓝[<] 1) (𝓝 a) := hl.comp negLog_left_one
  have hG := continuousOn_Icc_extendFrom_Ioo hF h₀ h₁
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hG ε he
  refine ⟨p, fun t ht => ?_⟩
  have hx : exp (-t) ∈ Ioo (0:ℝ) 1 :=
    ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  have hh := hp _ (Ioo_subset_Icc_self hx)
  rw [extendFrom_extends hF _ hx, abs_sub_comm] at hh
  simpa only [F, log_exp, neg_neg] using hh.le

private theorem eval_exponential (p : Polynomial ℝ) (t w : ℝ) :
    (∑ i ∈ p.support, p.coeff i * (w * exp (-((i:ℝ)*t)))) = p.eval (exp (-t)) * w := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Real.exp_natCast_mul, mul_neg]
  ring

/-- Finite limits of the normalized function suffice. The endpoint values
may be different. -/
theorem weighted_approx_of_tendsto (n : ℕ) {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (hl : Tendsto (fun t => f t / weight n t) (𝓝[>] 0) (𝓝 a))
    (hr : Tendsto (fun t => f t / weight n t) atTop (𝓝 b))
    {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset ℕ, ∃ c : ℕ → ℝ, ∀ t : ℝ, 0 < t →
      |f t - ∑ i ∈ s, c i * (weight n t * exp (-((i:ℝ)*t)))| ≤ ε * weight n t := by
  have hw (t : ℝ) (ht : 0 < t) : 0 < weight n t := by unfold weight; positivity
  have hcw : ContinuousOn (weight n) (Ioi 0) := by
    unfold weight
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    have := mem_Ioi.mp ht
    positivity
  obtain ⟨p,hp⟩ := exponential_approx (hc.div hcw (fun t ht => (hw t ht).ne')) hl hr he
  refine ⟨p.support, p.coeff, fun t ht => ?_⟩
  rw [eval_exponential]
  have hw' := hw t ht
  have h := mul_le_mul_of_nonneg_right (hp t ht) (abs_nonneg (weight n t))
  rw [← abs_mul, sub_mul, Pi.div_apply, div_mul_cancel₀ _ hw'.ne', abs_of_pos hw'] at h
  exact h

/-- A relative error estimate with the exact prescribed weight for every
positive heat time. -/
theorem weighted_approx (n : ℕ) {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0))
    (hl : Tendsto (fun t => f t / weight n t) (𝓝[>] 0) (𝓝 0))
    (hr : Tendsto (fun t => f t / weight n t) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset ℕ, ∃ a : ℕ → ℝ, ∀ t : ℝ, 0 < t →
      |f t - ∑ i ∈ s, a i * (weight n t * exp (-((i:ℝ)*t)))| ≤ ε * weight n t :=
  weighted_approx_of_tendsto n hc hl hr he

end LogEuler.Plane.Higher
