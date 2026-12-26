/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Core

/-! Cancellation of the mixed heat kernel in the longer coordinate. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Feed

/-- A bounded comparison field even in one coordinate pairs to zero.
Only inside the ball of radius ‖x‖ do we need an increment estimate. -/
theorem slice_subtract {f : Field} (hf : Rapid f) {K A : ℝ} (hK : 1 ≤ K)
    (hA : 1 ≤ A) (h0 : ∀ x, |f x| ≤ A) {h : ℝ} (hh : 0 < h)
    {x : Point} (hx : 0 < ‖x‖) (b : Bool) (g : Field) (hg : Continuous g)
    (he : ∀ z, g (axisFlip b z) = g z) (hb : ∀ z, |g z| ≤ A)
    (hd : ∀ z, ‖z‖ ≤ ‖x‖ → ‖x‖ * |f (x+z) - g z| ≤ K * ‖z‖) :
    |physicalSlice (fun z => f (x + z)) h| ≤ 64 * A * K / (‖x‖ * √h) := by
  have hi := (slice_identity (hf.translate x).integrable hh).1
  have hj : Integrable (fun z => g z * mixedHeat h z) :=
    (mixedHeat_integrable hh).bdd_smul A hg.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hk (z : Point) : mixedHeat h (axisFlip b z) = -mixedHeat h z := by
    cases b <;> simp [mixedHeat, sq, neg_div]
  have hz : (∫ z, g z * mixedHeat h z) = 0 := by
    have ht := (axisFlip_volume b).integral_comp (axisFlip b).toHomeomorph.measurableEmbedding
      (fun z => g z * mixedHeat h z)
    simp only [he, hk, mul_neg, integral_neg] at ht
    linarith
  have heq : physicalSlice (fun z => f (x + z)) h =
      ∫ z, (f (x + z) - g z) * mixedHeat h z := by
    simp_rw [sub_mul]
    rw [integral_sub hi hj, hz, sub_zero]
    rfl
  have hinc (z : Point) : |f (x+z) - g z| ≤ 8 * A * K / ‖x‖ * ‖z‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hx, mul_comm _ ‖x‖]
    rcases le_total ‖z‖ ‖x‖ with hle | hle
    · exact (hd z hle).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by linarith) (by linarith)) (norm_nonneg _))
    · have hdiff : |f (x+z) - g z| ≤ 2 * A :=
        (abs_sub _ _).trans ((add_le_add (h0 _) (hb z)).trans_eq (two_mul A).symm)
      rw [mul_comm ‖x‖]
      exact mul_le_mul (hdiff.trans (by nlinarith)) hle (norm_nonneg _) (by positivity)
  rw [heq, ← Real.norm_eq_abs]
  obtain ⟨hw, hm⟩ := mixedHeat_weighted_l1 hh
  refine (norm_integral_le_of_norm_le (hw.const_mul (8 * A * K / ‖x‖))
    (Eventually.of_forall fun z => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hinc z) (abs_nonneg _)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 8 * A * K / ‖x‖)).trans_eq
      (by ring)

/-- Freeze the longer coordinate of the evaluation point. The shorter coordinate
can move by at most ‖x‖ on the near ball, so it stays in the corresponding cone. -/
theorem tangent_slice {f : Field} (hf : Rapid f) {K A : ℝ} (hK : 1 ≤ K) (hA : 1 ≤ A)
    (h0 : ∀ x, |f x| ≤ A) (ht : Tangent f K)
    {h : ℝ} (hh : 0 < h) {x : Point} (hx : 0 < ‖x‖) :
    |physicalSlice (fun z => f (x + z)) h| ≤ 64 * A * K / (‖x‖ * √h) := by
  have h₁ (z : Point) : |z.1| ≤ ‖z‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact le_max_left _ _
  have h₂ (z : Point) : |z.2| ≤ ‖z‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_max_right _ _
  rcases le_total |x.2| |x.1| with hx₁ | hx₂
  · have hn : ‖x‖ = |x.1| := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_eq_left hx₁]
    refine slice_subtract hf hK hA h0 hh hx true (fun z => f (x.1, x.2+z.2))
      (hf.1.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_snd)))
      (fun _ => rfl) (fun _ => h0 _) ?_
    intro z hz
    have hs : |x.2 + z.2| ≤ 2 * |x.1| := by
      linarith only [abs_add_le x.2 z.2, hx₁, h₂ z, hz, hn]
    rw [hn]
    exact (ht.1 x.1 (x.2+z.2) z.1 hs).trans
      (mul_le_mul_of_nonneg_left (h₁ z) (zero_le_one.trans hK))
  · have hn : ‖x‖ = |x.2| := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_eq_right hx₂]
    refine slice_subtract hf hK hA h0 hh hx false (fun z => f (x.1+z.1, x.2))
      (hf.1.continuous.comp ((continuous_const.add continuous_fst).prodMk continuous_const))
      (fun _ => rfl) (fun _ => h0 _) ?_
    intro z hz
    have hs : |x.1 + z.1| ≤ 2 * |x.2| := by
      linarith only [abs_add_le x.1 z.1, hx₂, h₁ z, hz, hn]
    rw [hn]
    exact (ht.2 (x.1+z.1) x.2 z.2 hs).trans
      (mul_le_mul_of_nonneg_left (h₂ z) (zero_le_one.trans hK))

end LogEuler.Plane.Feed
