/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.WeightMoment

/-!
# Laplace transform after weighting the heat-time measure

The polynomial in the heat law is absorbed at squared frequency q(y+a).
An independent Gamma integral supplies the denominator (1+tq)^(n+2).
Product integrability follows from the uniform majorant on the frequency side.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace LogEuler.Plane.Higher

variable {m : ℝ → ℝ} {n : ℕ} {μ : Measure ℝ} {q a y t : ℝ}

private def weightedJoint (m : ℝ → ℝ) (n : ℕ) (q a : ℝ) (p : ℝ × ℝ) : ℝ :=
  (q / m (√q) * ((p.1/(p.1+a))^n * p.1 * exp (-p.1))) *
    ((p.2 * (q*(p.1+a)))^n * exp (-(p.2 * (q*(p.1+a)))))

private theorem weightedJoint_measurable (m : ℝ → ℝ) (n : ℕ) (q a : ℝ) :
    Measurable (weightedJoint m n q a) := by
  unfold weightedJoint
  fun_prop

private theorem weightedJoint_norm (hs : Slowly m) (hq : 0 < q) (ha : 0 ≤ a)
    (hy : 0 < y) (ht : 0 < t) (n : ℕ) :
    ‖weightedJoint m n q a (y,t)‖ = weightedJoint m n q a (y,t) := by
  have hp := hs.1 (√q) (by positivity)
  apply Real.norm_of_nonneg
  dsimp only [weightedJoint]
  positivity

private theorem weightedJoint_heat (h : Law n m μ) (hq : 0 < q) (ha : 0 ≤ a)
    (hy : 0 < y) :
    Integrable (fun t => weightedJoint m n q a (y,t)) μ ∧
    (∫ t, weightedJoint m n q a (y,t) ∂μ) =
      (y/(y+a))^(n+1) * exp (-y) * (m (√(q*(y+a))) / m (√q)) := by
  have hp : 0 < y+a := by positivity
  obtain ⟨hi,he⟩ := h.2 (q*(y+a)) (mul_pos hq hp)
  dsimp only [weightedJoint]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul, he, pow_succ]
  field_simp

private theorem gamma_moment (j : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ y in Ioi (0:ℝ), y^j * exp (-(r*y))) = (j.factorial:ℝ) / r^(j+1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < (j:ℝ)+1) hr
  simp only [add_sub_cancel_right, rpow_natCast, Gamma_nat_eq_factorial] at h
  rw [h, ← Nat.cast_succ, rpow_natCast, div_pow, one_pow, one_div, div_eq_mul_inv, mul_comm]

private theorem weightedJoint_frequency (m : ℝ → ℝ) (n : ℕ) (hq : 0 < q)
    (ha : 0 ≤ a) (ht : 0 < t) :
    (∫ y in Ioi (0:ℝ), weightedJoint m n q a (y,t)) =
      ((n+1).factorial:ℝ) * (q / m (√q)) * (weight n (t*q) * exp (-(a*(t*q)))) := by
  calc
    _ = ∫ y in Ioi (0:ℝ), (q / m (√q) * ((t*q)^n * exp (-(a*(t*q))))) *
        (y^(n+1) * exp (-((1+t*q)*y))) := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro y hy
      have hp : 0 < y+a := add_pos_of_pos_of_nonneg hy ha
      have he : exp (-y) * exp (-(t * (q*(y+a)))) =
          exp (-(a*(t*q))) * exp (-((1+t*q)*y)) := by
        rw [← exp_add, ← exp_add]
        congr 1
        ring
      have hw : (y/(y+a))^n * (t * (q*(y+a)))^n = y^n * (t*q)^n := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        field_simp
      dsimp only [weightedJoint]
      rw [pow_succ]
      calc
        _ = (q / m (√q)) * y * ((y/(y+a))^n * (t * (q*(y+a)))^n) *
            (exp (-y) * exp (-(t * (q*(y+a))))) := by ring
        _ = _ := by rw [hw,he]; ring
    _ = _ := by
      rw [integral_const_mul, gamma_moment _ (by positivity), weight]
      ring

/-- Normalized Laplace transform of the rescaled weighted measure.
Zero damping gives its total mass. -/
theorem Law.weighted [SFinite μ] (h : Law n m μ) (hs : Slowly m) {q : ℝ} (hq : 0 < q)
    (a : ℝ) (ha : 0 ≤ a) :
    Integrable (fun t => weight n (t*q) * exp (-(a*(t*q)))) μ ∧
    (q / m (√q)) * (∫ t, weight n (t*q) * exp (-(a*(t*q))) ∂μ) =
      ((n+1).factorial:ℝ)⁻¹ * ∫ y in Ioi (0:ℝ),
        (y/(y+a))^(n+1) * exp (-y) * (m (√(q*(y+a))) / m (√q)) := by
  have hi : Integrable (weightedJoint m n q a) ((volume.restrict (Ioi 0)).prod μ) := by
    refine (integrable_prod_iff
      (weightedJoint_measurable m n q a).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact (weightedJoint_heat h hq ha hy).1
    · refine (hs.weighted_integrable n hq ha).integrable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [← (weightedJoint_heat h hq ha hy).2]
      exact integral_congr_ae (h.1.mono fun _ ht =>
        (weightedJoint_norm hs hq ha hy ht n).symm)
  have he : (fun t => ∫ y in Ioi (0:ℝ), weightedJoint m n q a (y,t)) =ᵐ[μ]
      (fun t => ((n+1).factorial:ℝ) * (q / m (√q)) *
        (weight n (t*q) * exp (-(a*(t*q))))) :=
    h.1.mono fun _ ht => weightedJoint_frequency m n hq ha ht
  have hf : 0 < ((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
  have hd : 0 < m (√q) := hs.1 _ (by positivity)
  constructor
  · have hp : 0 < ((n+1).factorial:ℝ) * (q / m (√q)) := by positivity
    exact ((hi.integral_prod_right.congr he).div_const _).congr
      (ae_of_all _ fun _ => mul_div_cancel_left₀ _ hp.ne')
  · rw [mul_comm ((n+1).factorial:ℝ)⁻¹, ← div_eq_mul_inv, eq_div_iff hf.ne',
      mul_comm _ ((n+1).factorial:ℝ), ← mul_assoc, ← integral_const_mul, ← integral_congr_ae he,
      ← integral_prod_symm _ hi, integral_prod _ hi]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hy => (weightedJoint_heat h hq ha hy).2

open Filter
open scoped Topology

/-- The normalized Laplace moments converge for each nonnegative damping
parameter, including the total mass at a = 0. -/
theorem Law.weighted_tendsto_rhs [SFinite μ] (h : Law n m μ) (hs : Slowly m)
    (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun q : ℝ => (q / m (√q)) *
      ∫ t, weight n (t*q) * exp (-(a*(t*q))) ∂μ) atTop
      (𝓝 (((n+1).factorial:ℝ)⁻¹ * ∫ y in Ioi (0:ℝ), (y/(y+a))^(n+1) * exp (-y))) := by
  obtain ⟨k,hk⟩ := hs.weighted_dom
  let F := fun q y : ℝ => (y/(y+a))^(n+1) * exp (-y) *
    (m (√(q*(y+a))) / m (√q))
  have hh : Tendsto (fun q => ∫ y in Ioi (0:ℝ), F q y) atTop
      (𝓝 (∫ y in Ioi (0:ℝ), (y/(y+a))^(n+1) * exp (-y))) := by
    refine tendsto_integral_filter_of_dominated_convergence (weightBound k a) ?_ ?_
      (weightBound_integrable k ha) ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
      exact (hs.weighted_integrable n hq ha).integrable.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using hk n hq ha hy
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have he := hs.2.2.1 (y+a) (add_pos_of_pos_of_nonneg hy ha)
      simpa only [F,mul_one] using he.const_mul ((y/(y+a))^(n+1) * exp (-y))
  refine (hh.const_mul ((n+1).factorial:ℝ)⁻¹).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq using (h.weighted hs hq a ha).2.symm

/-- The unscaled Lebesgue measure corresponds to the constant multiplier n!. -/
theorem law_factorial (n : ℕ) :
    Law n (fun _ => (n.factorial:ℝ)) (volume.restrict (Ioi 0)) := by
  refine ⟨ae_restrict_mem measurableSet_Ioi, fun q hq => ?_⟩
  have he : (∫ t in Ioi (0:ℝ), (t*q)^n * exp (-(t*q))) = (n.factorial:ℝ) / q := by
    calc
      _ = ∫ t in Ioi (0:ℝ), q^n * (t^n * exp (-(q*t))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [mul_comm t q, mul_pow, mul_assoc]
      _ = _ := by
        rw [integral_const_mul, gamma_moment n hq, pow_succ]
        field_simp
  refine ⟨?_, he⟩
  by_contra hn
  rw [integral_undef hn] at he
  have hp : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact (div_pos hp hq).ne he

private theorem slowly_factorial (n : ℕ) : Slowly (fun _ => (n.factorial:ℝ)) := by
  have hp : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  refine ⟨fun _ _ => hp, fun _ _ _ _ => le_rfl, fun t ht => ?_, ⟨0,?_⟩, continuousOn_const⟩
  · simp only [div_self hp.ne']
    exact tendsto_const_nhds
  · intro q s hq hpos
    simp

/-- The limiting expression in the auxiliary variable y equals the
Laplace transform of a fixed absolutely continuous reference measure. -/
theorem weighted_reference (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => weight n t * exp (-(a*t))) (Ioi 0) ∧
    (n.factorial:ℝ)⁻¹ * (∫ t in Ioi (0:ℝ), weight n t * exp (-(a*t))) =
      ((n+1).factorial:ℝ)⁻¹ * ∫ y in Ioi (0:ℝ), (y/(y+a))^(n+1) * exp (-y) := by
  have hp : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  simpa only [mul_one, one_div, div_self hp.ne', IntegrableOn] using
    (law_factorial n).weighted (slowly_factorial n) zero_lt_one a ha

/-- Convergence of the Laplace transforms of the weighted heat measures. -/
theorem Law.weighted_tendsto [SFinite μ] (h : Law n m μ) (hs : Slowly m)
    (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun q : ℝ => (q / m (√q)) *
      ∫ t, weight n (t*q) * exp (-(a*(t*q))) ∂μ) atTop
      (𝓝 ((n.factorial:ℝ)⁻¹ * ∫ t in Ioi (0:ℝ), weight n t * exp (-(a*t)))) := by
  rw [(weighted_reference n a ha).2]
  exact h.weighted_tendsto_rhs hs a ha

private theorem reference_zero (n : ℕ) :
    (∫ y in Ioi (0:ℝ), (y/(y+0))^(n+1) * exp (-y)) = 1 := by
  calc
    _ = ∫ y in Ioi (0:ℝ), y^0 * exp (-(1*y)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      rw [add_zero, div_self (ne_of_gt hy), one_pow, pow_zero, one_mul (y:ℝ)]
    _ = 1 := by rw [gamma_moment 0 zero_lt_one]; norm_num

/-- The limiting measure has total mass 1/(n+1)!. -/
theorem Law.weighted_mass_tendsto [SFinite μ] (h : Law n m μ) (hs : Slowly m) :
    Tendsto (fun q : ℝ => (q / m (√q)) * ∫ t, weight n (t*q) ∂μ) atTop
      (𝓝 ((n+1).factorial:ℝ)⁻¹) := by
  have hh := h.weighted_tendsto_rhs hs 0 le_rfl
  rw [reference_zero n] at hh
  simpa only [zero_mul, neg_zero, exp_zero, mul_one] using hh

/-- Exact normalization of the rational reference density. -/
theorem weight_integral (n : ℕ) :
    IntegrableOn (weight n) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), weight n t) = 1 / ((n:ℝ)+1) := by
  obtain ⟨hi,he⟩ := weighted_reference n 0 le_rfl
  rw [reference_zero n] at he
  simp only [zero_mul, neg_zero, exp_zero, mul_one] at hi he
  refine ⟨hi, ?_⟩
  have hp : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at he
  field_simp at he
  exact (eq_div_iff (by positivity : (n:ℝ)+1 ≠ 0)).mpr (by linarith)

end LogEuler.Plane.Higher
