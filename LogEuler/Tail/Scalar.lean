/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Tail.Core
public import LogEuler.Gradient
public import LogEuler.Slope
import LogEuler.Tail.Weight

/-! Pointwise transport of the weighted scalar and its spatial differential. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace LogEuler.Plane.Picard.Tail

variable {f : Field} {S R A : ℝ} {m : ℝ → ℝ} {θ : History} {u : ℝ → Point → Point}

/-- The scalar keeps unit-scale decay in initial coordinates. On the scale
of the displacement the advected field has a bound independent of that scale. -/
theorem bounded_amplitude (h : Closed m f S θ u) (hA : 0 < A) (hf : FieldBound f A)
    (hR : 1 ≤ R) {t : ℝ} (ht : t ∈ Icc 0 S) {X : ℝ → Point}
    (hx : Characteristic u S X) (hd : ‖X t - X 0‖ ≤ R) :
    |θ t (X t)| ≤ 16 * A * weightR R (X t) := by
  have hR' := zero_lt_one.trans_le hR
  have hb : 1 + ‖X t‖ / R ≤ 2 * (1 + ‖X 0‖) := by
    rw [← le_sub_iff_add_le', div_le_iff₀ hR']
    have hl : ‖X t‖ ≤ ‖X t - X 0‖ + ‖X 0‖ := by
      simpa using norm_add_le (X t - X 0) (X 0)
    nlinarith [norm_nonneg (X 0), mul_le_mul_of_nonneg_right hR (norm_nonneg (X 0))]
  have hw : weight (X 0) ≤ 16 * weightR R (X t) := by
    rw [weight_eq, weightR, ← one_div, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    simpa only [mul_pow, show (2:ℝ)^4 = 16 by norm_num] using
      pow_le_pow_left₀ (by positivity) hb 4
  rw [h.conserved hx ht, mul_comm 16, mul_assoc]
  exact (hf.1 _).trans (mul_le_mul_of_nonneg_left hw hA.le)

/-- A Lipschitz family of inverse trajectories suffices for a pointwise
gradient inequality. No differentiability of the inverse map is needed. -/
theorem gradient_of_inverse (h : Closed m f S θ u) {t : ℝ} (ht : t ∈ Icc 0 S)
    {X : Point → ℝ → Point} (hx : ∀ x, Characteristic u S (X x) ∧ X x t = x)
    {B : ℝ} (hB : 0 ≤ B) (hl : ∀ y x, ‖X y 0 - X x 0‖ ≤ B * ‖y-x‖)
    (x : Point) : ‖fderiv ℝ (θ t) x‖ ≤ ‖fderiv ℝ f (X x 0)‖ * B := by
  have h0 : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl, h.1.le⟩
  have hf : Continuous (fun z => ‖fderiv ℝ f z‖) := by
    have hh := (h.2.2.2.2.2 0 h0).1
    rw [h.2.1] at hh
    exact (hh.continuous_fderiv (by simp)).norm
  have he (y : Point) : θ t y = f (X y 0) := by
    simpa only [(hx y).2] using h.conserved (hx y).1 ht
  let c := ‖fderiv ℝ f (X x 0)‖
  have hc : Tendsto (fun a : ℝ => a * B) (𝓝[>] c) (𝓝 (c * B)) :=
    (show Continuous (fun a : ℝ => a * B) by fun_prop).continuousWithinAt
  apply ge_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hca : c < a := ha
  have ha0 := (norm_nonneg _).trans hca.le
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp
    (hf.continuousAt.preimage_mem_nhds (Iio_mem_nhds hca))
  apply (((h.2.2.2.2.2 t ht).1.differentiable (by simp)) x).hasFDerivAt.le_of_lip'
    (mul_nonneg ha0 hB)
  have hnear : Tendsto (fun y : Point => B * ‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (fun y : Point => B * ‖y-x‖) by fun_prop).tendsto x
  filter_upwards [hnear.eventually (Iio_mem_nhds hδ)] with y hy
  have hy' : X y 0 ∈ Metric.ball (X x 0) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hl y x).trans_lt hy
  obtain ⟨z,hz,hb⟩ := h.segment_gradient (hx x).1 (hx y).1 h0
  rw [h.2.1] at hb
  have hz' : ‖fderiv ℝ f z‖ < a :=
    hs ((convex_ball (X x 0) δ).segment_subset (Metric.mem_ball_self hδ) hy' hz)
  rw [Real.norm_eq_abs, he y, he x, mul_assoc]
  exact hb.trans (mul_le_mul hz'.le (hl y x) (norm_nonneg _) ha0)

/-- Transport of both unit-scale bounds with a common factor. -/
theorem field_bound_of_flow_sharp (h : Closed m f S θ u) (hA : 0 < A)
    (hf : FieldBound f A) {t : ℝ} (ht : t ∈ Icc 0 S) {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 S, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x-y‖)
    (hd : ∀ X, Characteristic u S X → ‖X t-X 0‖ ≤ R) :
    FieldBound (θ t) (A * (1+R)^4 * Real.exp (L*t)) := by
  obtain ⟨Φ,hΦ,_,hl⟩ := h.bilipschitz_flow hL hu
  have hx := hΦ t ht
  have hinv (x y : Point) : ‖Φ t x 0 - Φ t y 0‖ ≤ Real.exp (L*t) * ‖x-y‖ := by
    simpa only [zero_sub, abs_neg, abs_of_nonneg ht.1] using
      hl t ht 0 ⟨le_rfl, h.1.le⟩ x y
  have hw (x : Point) : A * weight (Φ t x 0) ≤ A * (1+R)^4 * weight x := by
    have hb := hd _ (hx x).1
    rw [(hx x).2, norm_sub_rev] at hb
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (weight_shift hb) hA.le
  constructor
  · intro x
    have he := h.conserved (hx x).1 ht
    rw [(hx x).2] at he
    rw [he, mul_right_comm _ (Real.exp _)]
    exact ((hf.1 _).trans (hw x)).trans
      (le_mul_of_one_le_right (mul_nonneg (by positivity) (weight_pos x).le)
        (Real.one_le_exp (mul_nonneg hL ht.1)))
  · intro x
    rw [mul_right_comm _ (Real.exp _)]
    exact (gradient_of_inverse h ht hx (Real.exp_pos _).le hinv x).trans
      (mul_le_mul_of_nonneg_right ((hf.2 _).trans (hw x)) (Real.exp_pos _).le)

/-- A common enlarged bound in the displacement regime used for continuation. -/
theorem field_bound_of_flow (h : Closed m f S θ u) (hA : 0 < A)
    (hf : FieldBound f A) (hR : 1 ≤ R) {t : ℝ} (ht : t ∈ Icc 0 S)
    {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 S, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x-y‖)
    (hd : ∀ X, Characteristic u S X → ‖X t-X 0‖ ≤ R) :
    FieldBound (θ t) (256 * A * (1+R)^4 * Real.exp (L*t)) := by
  have hh := field_bound_of_flow_sharp h hA hf ht hL hu hd
  have hb : A * (1+R)^4 * Real.exp (L*t) ≤ 256 * A * (1+R)^4 * Real.exp (L*t) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hA.le (by norm_num))
      (pow_nonneg (add_nonneg zero_le_one (zero_le_one.trans hR)) _)) (Real.exp_pos _).le
  exact ⟨fun x => (hh.1 x).trans (mul_le_mul_of_nonneg_right hb (weight_pos x).le),
    fun x => (hh.2 x).trans (mul_le_mul_of_nonneg_right hb (weight_pos x).le)⟩

end LogEuler.Plane.Picard.Tail
