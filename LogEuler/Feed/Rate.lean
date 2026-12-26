/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Window

/-! Only relative differences in the long direction enter the product cost. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

variable {x : Point} {A G : ℝ} {f : Field} {u : Point → Point}

private def form (x : Point) : Point →L[ℝ] ℝ :=
  x.1⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ + x.2⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem form_apply (x v : Point) : form x v = ratio x v := by
  change x.1⁻¹ * v.1 + x.2⁻¹ * v.2 = _
  unfold ratio
  ring

def rateConst : ℝ := 16384 * exp 1

theorem rateConst_pos : 0 < rateConst := by unfold rateConst; positivity

theorem product_rate (hv : Velocity single f u) (hf : Rapid f) (ho : OddOdd f)
    (hA : 1 ≤ A) (h₀ : ∀ z, |f z| ≤ A)
    (hg : 1 ≤ G) (hw : Probe f x (exp G)) (hx : 0 < x.1) (hy : 0 < x.2) :
    |ratio x (u x)| ≤ rateConst * A * G * depth x := by
  have hr := long_pos hx
  have hp : 0 < A := by linarith
  have hm := freq_one x G
  have hi := heatWindow_integrable (zero_lt_one.trans_le hm) hr
  obtain ⟨hI,hh⟩ := hv.single_heat hf x
  rw [← form_apply,hh, ← (form x).integral_comp_comm hI.integrable, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.integrable.const_mul (256 * A)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p h
    rw [map_smul, form_apply, norm_smul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left
      (one_window hf ho hA h₀ (mul_pos h.1.1 h.2) hg hx hy hw) (exp_pos _).le).trans_eq ?_
    unfold heatWindow
    ring
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (heat_window_bound hm hr (freq_len hx hy hg))
      (by positivity : 0 ≤ 256 * A)).trans ?_
    rw [mul_assoc (32 * exp 1)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (freq_bound hx hy hg) (by positivity)) (by positivity)).trans_eq ?_
    unfold rateConst
    ring

end LogEuler.Plane.Feed

