/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Core
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Polynomial structure, endpoint decay and signed mass of the radial profiles. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Polynomial
open scoped Topology ContDiff
namespace LogEuler.Plane.Higher

/-- Smoothness is needed only on the open positive ray. -/
theorem radial_smooth (n : ℕ) : ContDiffOn ℝ ∞ (radial n) (Ioi 0) := by
  induction n with
  | zero =>
    change ContDiffOn ℝ ∞ (fun t : ℝ => (t^3)⁻¹ * exp (-(1/t))) (Ioi 0)
    fun_prop (disch := intro t ht; have := mem_Ioi.mp ht; positivity)
  | succ n ih =>
    have hd : ContDiffOn ℝ ∞ (deriv (radial n)) (Ioi 0) :=
      ih.deriv_of_isOpen isOpen_Ioi (by simp)
    exact (contDiffOn_const.mul ih).sub (contDiffOn_id.mul hd)

/-- In the inverse variable `x = 1/t`, the common envelope is `x³ exp(-x)`.
The recurrence for the residual polynomial is
`P_{n+1} = (n+3-X) P_n + X P'_n`. -/
private theorem radial_poly (n : ℕ) :
    ∃ p : ℝ[X], ∀ t : ℝ, 0 < t →
      radial n t = (t⁻¹)^3 * p.eval t⁻¹ * exp (-t⁻¹) := by
  induction n with
  | zero =>
    refine ⟨1, fun t _ => ?_⟩
    simp [radial, one_div]
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨(C ((n:ℝ)+3) - X) * p + X * p.derivative, ?_⟩
    intro t ht
    have hq := hasDerivAt_inv ht.ne'
    have hd := (((hq.fun_pow 3).mul ((p.hasDerivAt t⁻¹).comp t hq)).mul hq.neg.exp)
    have he := hd.congr_of_eventuallyEq (f₁ := radial n)
      (eventuallyEq_of_mem (Ioi_mem_nhds ht) fun u hu => hp u hu)
    rw [radial, he.deriv, hp t ht]
    simp only [Pi.mul_apply, Pi.neg_apply, Nat.reduceSub, Function.comp_apply, eval_add, eval_mul, eval_sub, eval_C, eval_X]
    field_simp
    ring

private theorem eval_continuous (p : ℝ[X]) : Continuous (fun x : ℝ => p.eval x) :=
  continuous_iff_continuousAt.2 fun x => (p.hasDerivAt x).continuousAt

/-- Reserve half of the exponential to absorb an arbitrary fixed polynomial. -/
private theorem damped_poly (p : ℝ[X]) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 0 ≤ x → |p.eval (2*x)| ≤ D * exp x := by
  let q := p.comp (C 2 * X)
  let G := fun x : ℝ => q.eval x / exp x
  have ht : Tendsto G atTop (𝓝 0) := q.tendsto_div_exp_atTop
  obtain ⟨a, ha⟩ := eventually_atTop.1
    (ht.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  have hc : Continuous G := (eval_continuous q).div continuous_exp (fun x => (exp_pos x).ne')
  obtain ⟨B, hb⟩ := (isCompact_Icc (a := 0) (b := a)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro x hx
  have hG : ‖G x‖ ≤ max B 1 := by
    rcases le_total x a with h | h
    · exact (hb x ⟨hx, h⟩).trans (le_max_left _ _)
    · have hball := Metric.mem_ball.mp (ha x h)
      rw [dist_zero_right] at hball
      exact hball.le.trans (le_max_right _ _)
  simpa only [G, q, Real.norm_eq_abs, abs_div, abs_of_pos (exp_pos _), eval_comp,
    eval_mul, eval_C, eval_X, div_le_iff₀ (exp_pos _)] using hG

/-- The absolute value of every signed profile admits a positive heat majorant. -/
theorem radial_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
    |radial n t| ≤ C * radial 0 (2*t) := by
  obtain ⟨p, hp⟩ := radial_poly n
  obtain ⟨D, hD, hd⟩ := damped_poly p
  refine ⟨8 * D, by positivity, ?_⟩
  intro t ht
  have hb := hd (1/(2*t)) (by positivity)
  rw [show 2 * (1/(2*t)) = t⁻¹ by field_simp] at hb
  rw [hp t ht, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (by positivity : 0 < (t⁻¹)^3)]
  calc
    _ ≤ (t⁻¹)^3 * (D * exp (1 / (2*t))) * exp (-t⁻¹) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (exp_pos _).le
    _ = _ := by
      rw [radial, mul_assoc, mul_assoc, ← exp_add,
        show 1 / (2*t) + -t⁻¹ = -(1/(2*t)) by field_simp; ring]
      field_simp
      ring

private theorem damped_limits {F : ℝ → ℝ} (p : ℝ[X]) (hp : p.eval 0 = 0)
    (hF : ∀ t : ℝ, 0 < t → F t = p.eval t⁻¹ / exp t⁻¹) :
    Tendsto F (𝓝[>] 0) (𝓝 0) ∧ Tendsto F atTop (𝓝 0) := by
  constructor
  · refine (p.tendsto_div_exp_atTop.comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hF t ht).symm
  · have hc : Continuous (fun x : ℝ => p.eval x / exp x) :=
      (eval_continuous p).div continuous_exp (fun x => (exp_pos x).ne')
    have ht := (hc.tendsto 0).comp tendsto_inv_atTop_zero
    simp only [hp, zero_div] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (hF t ht).symm

/-- The normalized test function vanishes at both ends of the open ray.
The corresponding inverse-variable polynomial is `X (1+X)^(n+2) P_n`. -/
theorem radial_weight (n : ℕ) :
    Tendsto (fun t => radial n t / weight n t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => radial n t / weight n t) atTop (𝓝 0) := by
  obtain ⟨p, hp⟩ := radial_poly n
  refine damped_limits (X * (1+X)^(n+2) * p) (by simp) ?_
  intro t ht
  rw [hp t ht, weight, eval_mul, eval_mul, eval_X, eval_pow, eval_add, eval_one, eval_X,
    exp_neg, show 1 + t⁻¹ = (1+t) / t by field_simp; ring, div_pow, pow_add, pow_add]
  field_simp

private theorem radial_boundary (n : ℕ) :
    Tendsto (fun t => t * radial n t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => t * radial n t) atTop (𝓝 0) := by
  obtain ⟨p, hp⟩ := radial_poly n
  refine damped_limits (X^2 * p) (by simp) ?_
  intro t ht
  rw [hp t ht, eval_mul, eval_pow, eval_X, exp_neg]
  field_simp

/-- Inversion on the positive ray reduces the base integral to `Gamma 2`. -/
private theorem radial_zero_mass :
    IntegrableOn (radial 0) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), radial 0 t) = 1 := by
  let G := fun x : ℝ => exp (-x) * x
  have hi : IntegrableOn G (Ioi 0) := by
    simpa only [G, add_sub_cancel_right, rpow_one] using
      GammaIntegral_convergent (show 0 < (1:ℝ)+1 by norm_num)
  have he : (∫ x in Ioi (0:ℝ), G x) = 1 := by
    simpa only [G, add_sub_cancel_right, rpow_one, Gamma_add_one one_ne_zero, Gamma_one,
      one_mul] using (Gamma_eq_integral (show 0 < (1:ℝ)+1 by norm_num)).symm
  have hn : (-1:ℝ) ≠ 0 := by norm_num
  have hs : EqOn (fun t : ℝ => (|(-1:ℝ)| * t^((-1:ℝ)-1)) • G (t^(-1:ℝ)))
      (radial 0) (Ioi 0) := by
    intro t ht
    have ht' := mem_Ioi.mp ht
    dsimp only [G]
    rw [radial, abs_neg, abs_one, one_mul, rpow_neg_one, show (-1:ℝ)-1 = -2 by norm_num,
      rpow_neg ht'.le, rpow_two, smul_eq_mul, one_div]
    field_simp
  exact ⟨((integrableOn_Ioi_comp_rpow_iff G hn).mpr hi).congr_fun hs measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi hs.symm).trans ((integral_comp_rpow_Ioi G hn).trans he)⟩

private theorem radial_integrable (n : ℕ) : IntegrableOn (radial n) (Ioi 0) := by
  obtain ⟨D, _, hd⟩ := radial_bound n
  have hi : IntegrableOn (fun t : ℝ => radial 0 (2*t)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ _ zero_lt_two, mul_zero]
    exact radial_zero_mass.1
  refine (hi.integrable.const_mul D).mono'
    ((radial_smooth n).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]
  exact hd t ht

/-- The derivative of `t * radial n t` is the difference between the
two successive profiles with coefficient `n+1`. Both boundary terms vanish. -/
private theorem radial_parts (n : ℕ) :
    (∫ t in Ioi (0:ℝ), radial (n+1) t) = ((n:ℝ)+1) * ∫ t in Ioi (0:ℝ), radial n t := by
  obtain ⟨hzero, htop⟩ := radial_boundary n
  have hc : ContinuousWithinAt (fun t => t * radial n t) (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    unfold ContinuousWithinAt
    simpa only [zero_mul] using hzero
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivAt (fun r => r * radial n r)
      (((n:ℝ)+1) * radial n t - radial (n+1) t) t := by
    intro t ht
    have hh := ((radial_smooth n).contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by simp)
    rw [radial, show ((n:ℝ)+1) * radial n t - ((n:ℝ) * radial n t - t * deriv (radial n) t)
      = 1 * radial n t + t * deriv (radial n) t by ring]
    exact (hasDerivAt_id' t).mul hh.hasDerivAt
  have hi := (radial_integrable n).integrable.const_mul ((n:ℝ)+1)
  have hj := (radial_integrable (n+1)).integrable
  have he := integral_Ioi_of_hasDerivAt_of_tendsto hc hd (hi.sub hj) htop
  rw [integral_sub hi hj, integral_const_mul, zero_mul, sub_zero] at he
  exact (sub_eq_zero.mp he).symm

/-- Signed normalization, with absolute integrability established first. -/
theorem radial_mass (n : ℕ) :
    IntegrableOn (radial n) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), radial n t) = (n.factorial:ℝ) := by
  refine ⟨radial_integrable n, ?_⟩
  induction n with
  | zero => simpa using radial_zero_mass.2
  | succ n ih => rw [radial_parts, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

end LogEuler.Plane.Higher
