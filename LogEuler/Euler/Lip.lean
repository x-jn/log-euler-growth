/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Laplace.Velocity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! The planar Euler endpoint. The spatial mass of the scalar controls
large heat times while its amplitude and gradient control small heat times. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
namespace LogEuler.Plane

private theorem freq_gaussian_mass {h : ℝ} (hh : 0 < h) :
    Integrable (heatMultiplier h) ∧ (∫ k, heatMultiplier h k) = π / h := by
  let F := fun a : ℝ => exp (-h * a^2)
  have hi : Integrable F := integrable_exp_neg_mul_sq hh
  have he : heatMultiplier h = fun k : Point => F k.1 * F k.2 := by
    funext k
    rw [heatMultiplier, sq, mul_add, exp_add]
  rw [he]
  refine ⟨hi.mul_prod hi, ?_⟩
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_mul F F]
  unfold F
  rw [integral_gaussian, Real.mul_self_sqrt (by positivity)]

private theorem freq_weighted {h : ℝ} (hh : 0 < h) (k : Point) :
    ‖k‖^2 * heatMultiplier h k ≤ (2 / h) * heatMultiplier (h/2) k := by
  have hn : ‖k‖^2 ≤ sq k := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, sq]
    rcases le_total |k.1| |k.2| with hk | hk
    · rw [max_eq_right hk, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left hk, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have he : heatMultiplier h k = (exp (h/2 * sq k))⁻¹ * heatMultiplier (h/2) k := by
    rw [heatMultiplier, heatMultiplier, ← exp_neg, ← exp_add]
    congr 1
    ring
  have hw : ‖k‖^2 * (exp (h/2 * sq k))⁻¹ ≤ 2/h := by
    rw [mul_inv_le_iff₀ (exp_pos _), div_mul_eq_mul_div, le_div_iff₀ hh]
    linarith only [mul_le_mul_of_nonneg_right hn hh.le, add_one_le_exp (h/2 * sq k)]
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (exp_pos _).le

private theorem phase_shift (k x y : Point) :
    |sin (dot k x) - sin (dot k y)| ≤ 2 * ‖k‖ * ‖x-y‖ := by
  refine (abs_sin_sub_sin_le _ _).trans ?_
  rw [show dot k x - dot k y = dot k (x-y) by simp [dot]; ring, dot]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs,
    ← Real.norm_eq_abs, mul_assoc, two_mul]
  exact add_le_add
    (mul_le_mul (norm_fst_le k) (norm_fst_le (x-y)) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le k) (norm_snd_le (x-y)) (norm_nonneg _) (norm_nonneg _))

/-- Spatial Lipschitz estimate for a single physical heat kernel, uniform
in both points. The factor `h⁻²` is integrable over the large-time ray. -/
theorem velocityHeat_lip {h : ℝ} (hh : 0 < h) (x y : Point) :
    ‖velocityHeat h x - velocityHeat h y‖ ≤ (1 / h^2) * ‖x-y‖ := by
  let F := fun z k : Point => (heatMultiplier h k * sin (dot k z)) • (k.2, -k.1)
  have hi (z : Point) : Integrable (F z) := heatVector_freq_integrable hh z
  obtain ⟨hg, hg'⟩ := freq_gaussian_mass (show 0 < h/2 by positivity)
  have hb (k : Point) :
      ‖F x k - F y k‖ ≤ (4 / h * ‖x-y‖) * heatMultiplier (h/2) k := by
    have hnn : 0 ≤ heatMultiplier h k := (exp_pos _).le
    have hr : ‖(k.2, -k.1)‖ = ‖k‖ := by simp [Prod.norm_def, max_comm]
    unfold F
    rw [← sub_smul, ← mul_sub, norm_smul, hr, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    calc
      _ ≤ heatMultiplier h k * (2 * ‖k‖ * ‖x-y‖) * ‖k‖ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (phase_shift k x y) hnn)
          (norm_nonneg _)
      _ = (2 * ‖x-y‖) * (‖k‖^2 * heatMultiplier h k) := by ring
      _ ≤ (2 * ‖x-y‖) * ((2 / h) * heatMultiplier (h/2) k) :=
        mul_le_mul_of_nonneg_left (freq_weighted hh k) (by positivity)
      _ = _ := by ring
  rw [← heatVector_eq_velocityHeat hh, ← heatVector_eq_velocityHeat hh]
  change ‖((2 * π)^2)⁻¹ • (∫ k, F x k) - ((2 * π)^2)⁻¹ • (∫ k, F y k)‖ ≤ _
  rw [← smul_sub, ← integral_sub (hi x) (hi y), norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
    (hg.const_mul (4 / h * ‖x-y‖)) (Eventually.of_forall hb)) (by positivity)).trans ?_
  rw [integral_const_mul, hg']
  calc
    _ = (2 / π) * (1 / h^2 * ‖x-y‖) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one pi_pos).mpr two_le_pi)

variable {f : Field} {u : Point → Point} {A M : ℝ}

private theorem mass_slice_bound (hf : Rapid f) (hl : (∫ z, |f z|) ≤ A)
    {h : ℝ} (hh : 0 < h) (x y : Point) :
    ‖sliceV f h x - sliceV f h y‖ ≤ (A * ‖x-y‖) * h^(-2:ℝ) := by
  unfold sliceV
  rw [← integral_sub (heatVector_pair_integrable hf.integrable x hh)
    (heatVector_pair_integrable hf.integrable y hh)]
  calc
    _ ≤ ∫ z, |f z| * (1 / h^2 * ‖x-y‖) := by
      refine norm_integral_le_of_norm_le (hf.integrable.abs.mul_const _) ?_
      filter_upwards with z
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, heatVector_eq_velocityHeat hh,
        heatVector_eq_velocityHeat hh]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [sub_sub_sub_cancel_right] using velocityHeat_lip hh (x-z) (y-z)
    _ = (∫ z, |f z|) * (1 / h^2 * ‖x-y‖) := integral_mul_const _ _
    _ ≤ A * (1 / h^2 * ‖x-y‖) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by rw [rpow_neg hh.le, rpow_two]; ring

private theorem heat_tail (hf : Rapid f) (hl : (∫ z, |f z|) ≤ A) (x y : Point) :
    ‖∫ h in Ioi (1:ℝ), sliceV f h x - sliceV f h y‖ ≤ A * ‖x-y‖ := by
  have he : (-2:ℝ) < -1 := by norm_num
  have hi := integrableOn_Ioi_rpow_of_lt he zero_lt_one
  refine (norm_integral_le_of_norm_le (hi.integrable.const_mul (A * ‖x-y‖)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    exact mass_slice_bound hf hl (zero_lt_one.trans hh) x y
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt he zero_lt_one, one_rpow]
    ring

private theorem heat_short (hf : Rapid f) (hA : 0 < A) (hM : 1 ≤ M)
    (ha : ∀ z, |f z| ≤ A) (hd : ∀ z, ‖fderiv ℝ f z‖ ≤ A*M) (x y : Point) :
    ‖∫ h in Ioc (0:ℝ) 1, sliceV f h x - sliceV f h y‖ ≤
      200 * exp 1 * A * (1 + log M) * ‖x-y‖ := by
  let s := (2 + 2 * log M)⁻¹
  obtain ⟨hs, hb, _⟩ := heat_interpolation_at hM
  have hpow : -1 < s-1 := by unfold s; linarith
  have hi : IntegrableOn (fun h : ℝ => h^(s-1)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hpow).1
  let D := A * ‖x-y‖ * (100 * exp 1)
  refine (norm_integral_le_of_norm_le (hi.integrable.const_mul D) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    refine (sliceV_lip hf hA.le hM ha hd hh.1 x y).trans ?_
    unfold D
    rw [mul_assoc (A * ‖x-y‖)]
    exact mul_le_mul_of_nonneg_left (hb h hh.1) (by positivity)
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl hpow), sub_add_cancel, one_rpow, zero_rpow hs.ne', sub_zero]
    unfold D s
    rw [one_div, inv_inv]
    ring

/-- The exact Euler endpoint. Only the large-time estimate needs the mass
bound. The universal constant in this proof is `200 * exp 1 + 1`. -/
theorem euler_lip (hm : HeatLaw (doublePower 0) (volume.restrict (Ioi 0))) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {u : Point → Point},
      Velocity (doublePower 0) f u → Rapid f → ∀ A M : ℝ, 0 < A → 1 ≤ M →
      (∀ z, |f z| ≤ A) → (∫ z, |f z|) ≤ A → (∀ z, ‖fderiv ℝ f z‖ ≤ A*M) →
      ∀ x y, ‖u x - u y‖ ≤ C*A*(1+Real.log M)*‖x-y‖ := by
  refine ⟨200 * exp 1 + 1, by positivity, ?_⟩
  intro f u hv hf A M hA hM ha hl hd x y
  obtain ⟨hx, hx'⟩ := hv.heat_law hf hm x
  obtain ⟨hy, hy'⟩ := hv.heat_law hf hm y
  have hi : IntegrableOn (fun h => sliceV f h x - sliceV f h y) (Ioi 0) := hx.sub hy
  have h₁ := hi.mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1)
  have h₂ := hi.mono_set (Ioi_subset_Ioi (zero_le_one : (0:ℝ) ≤ 1))
  rw [hx', hy', ← integral_sub hx hy, ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h₁ h₂]
  refine (norm_add_le _ _).trans ((add_le_add (heat_short hf hA hM ha hd x y)
    (heat_tail hf hl x y)).trans ?_)
  have hb : A * ‖x-y‖ ≤ A * (1 + log M) * ‖x-y‖ :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA.le
      (le_add_of_nonneg_right (log_nonneg hM))) (norm_nonneg _)
  linarith only [hb]

end LogEuler.Plane
