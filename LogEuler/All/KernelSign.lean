/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Tauberian

/-! Sign and far-field bounds for the averaged mixed strain. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace LogEuler.Plane.Higher

variable {n : ℕ} {m : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ]

private theorem weight_uniform (h : Law n m μ) (hs : Slowly m) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → rescaled m μ (weight n) q ≤ C := by
  obtain ⟨k,hk⟩ := hs.weighted_dom
  let A := (∫ y in Ioi (0:ℝ), weightBound k 0 y)
  let b := ((n+1).factorial:ℝ)⁻¹
  refine ⟨b * (|A| + 1), by unfold b; positivity, fun q hq => ?_⟩
  have he := (h.weighted hs hq 0 le_rfl).2
  simp only [zero_mul, neg_zero, exp_zero, mul_one] at he
  unfold rescaled
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (le_trans (le_abs_self _) ?_) ((le_abs_self A).trans
    (le_add_of_nonneg_right zero_le_one))
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (weightBound_integrable k (le_refl (0:ℝ))).integrable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact hk n hq le_rfl hy

theorem Law.radial_uniform (h : Law n m μ) (hs : Slowly m) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → |rescaled m μ (radial n) q| ≤ C := by
  obtain ⟨A,hA,ha⟩ := weight_uniform h hs
  obtain ⟨D,hD,hd⟩ := radial_weight_le n
  refine ⟨D*A, by positivity, fun q hq => ?_⟩
  have hp : 0 < m (√q) := hs.1 _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha q hq) hD.le)
  unfold rescaled
  rw [abs_mul, abs_of_pos (div_pos hq hp), mul_left_comm D, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((h.weight_integrable hs hq).const_mul D) ?_
  filter_upwards [h.1] with t ht
  rw [Real.norm_eq_abs]
  exact hd _ (mul_pos ht hq)

/-- The angular factor is exact, including its zeros. -/
theorem Law.crossKernel_eq (h : Law n m μ) (hs : Slowly m) {z : Point}
    (hq : 0 < scale z) :
    Integrable (fun t => crossHeat n t z) μ ∧ crossKernel n μ z =
    z.1*z.2 * (scale z)^2 / (16*π) * m (√(scale z)) * rescaled m μ (radial n) (scale z) := by
  have hm : 0 < m (√(scale z)) := hs.1 _ (by positivity)
  refine ⟨(h.integrable_radial hs hq).const_mul _, ?_⟩
  unfold crossKernel crossHeat rescaled
  rw [integral_const_mul]
  field_simp

private theorem coord_scale (z : Point) (h : 0 < scale z) : |z.1 * z.2| * scale z ≤ 2 := by
  have hsq : 0 < sq z := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (by intro hz; simp [scale, ← hz] at h)
  rw [scale, ← mul_div_assoc, div_le_iff₀ hsq, abs_mul]
  unfold sq
  nlinarith [sq_nonneg (|z.1| - |z.2|), sq_abs z.1, sq_abs z.2]

theorem Law.crossKernel_far (h : Law n m μ) (hs : Slowly m) {Q : ℝ} (hQ : 0 < Q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, scale z < Q → |crossKernel n μ z| ≤ B := by
  obtain ⟨D,hD,hd⟩ := h.radial_uniform hs
  have hp := hs.1 (√Q) (by positivity)
  refine ⟨2 * Q / (16 * π) * m (√Q) * D, by positivity, fun z hz => ?_⟩
  have hn : 0 ≤ scale z := by unfold scale sq; positivity
  rcases hn.eq_or_lt with h0 | hq
  · simp [crossKernel, crossHeat, ← h0]
    positivity
  have hf : 0 < m (√(scale z)) := hs.1 _ (by positivity)
  rw [(h.crossKernel_eq hs hq).2, abs_mul, abs_mul, abs_of_pos hf, abs_div, abs_of_pos (by positivity :
    0 < 16*π), abs_mul, abs_of_pos (by positivity : 0 < scale z ^ 2), pow_two, ← mul_assoc]
  gcongr
  · exact coord_scale z hq
  · exact hs.2.1 _ _ (by positivity) (sqrt_le_sqrt hz.le)
  · exact hd _ hq

/-- Uniform lower bound valid on every quadrant sufficiently near the origin. -/
theorem Law.crossKernel_near (h : Law n m μ) (hs : Slowly m) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ (z : Point) (a : ℝ), Q ≤ scale z → 0 ≤ z.1*z.2*a →
      z.1*z.2*a*(scale z)^2 / (32*π) * m (√(scale z)) ≤ a * crossKernel n μ z := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((tendsto_order.mp (h.radial_tendsto hs)).1
    (1/2) (by norm_num))
  refine ⟨max 1 b, by positivity, fun z a hz ha => ?_⟩
  have hq := zero_lt_one.trans_le ((le_max_left _ _).trans hz)
  have hf := hs.1 (√(scale z)) (by positivity)
  have hc := (hb _ ((le_max_right _ _).trans hz)).le
  rw [(h.crossKernel_eq hs hq).2]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hc
    (show 0 ≤ z.1*z.2*a * scale z ^ 2 / (16*π) * m (√(scale z)) by positivity)) ?_)
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

end LogEuler.Plane.Higher
