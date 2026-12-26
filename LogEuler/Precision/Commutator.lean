/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Precision.Core
import Mathlib.Analysis.Calculus.MeanValue

/-! A Lipschitz estimate for the cutoff commutator. The oscillation of the
cutoff controls the long-range error without a first moment of the kernel. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff
namespace LogEuler.Plane.Precision

open Steady

variable {M a : ℝ} {g χ : Field}

private theorem scalar_lip (hd : ContDiff ℝ ∞ g) (hb : ∀ x, ‖fderiv ℝ g x‖ ≤ M)
    (x y : Point) : |g x - g y| ≤ M * ‖x-y‖ := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd.differentiable (by simp) z) (fun z _ => hb z) (mem_univ y) (mem_univ x)

private def coefficient (g χ : Field) (x z : Point) : ℝ := g (x-z) * (χ (x-z) - χ x)

private theorem integral_coefficient (hg : Bdd g) (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hdχ : ContDiff ℝ ∞ χ) (x : Point) :
    Integrable (fun z => coefficient g χ x z • singleKernel z) ∧
    vel (g*χ) x - χ x • vel g x = ∫ z, coefficient g χ x z • singleKernel z := by
  have hi := vel_integrable (bounded_mul hg hdχ hc) x
  have hj : Integrable (fun z => χ x • g (x-z) • singleKernel z) :=
    (vel_integrable hg x).smul (χ x)
  have he : (fun z => coefficient g χ x z • singleKernel z) =
      fun z => (g*χ) (x-z) • singleKernel z - χ x • g (x-z) • singleKernel z := by
    funext z
    rw [smul_smul, ← sub_smul, Pi.mul_apply, coefficient, mul_sub, mul_comm (χ x)]
  rw [he]
  refine ⟨hi.sub hj, ?_⟩
  rw [vel, vel, ← integral_smul, ← integral_sub hi hj]

private theorem coefficient_lip (hm : 1 ≤ M) (hg : Bdd g) (hd : ContDiff ℝ ∞ g)
    (hb : ∀ x, ‖fderiv ℝ g x‖ ≤ M) (ha : 0 < a) (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hdχ : ContDiff ℝ ∞ χ) (hχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ a) (x y z : Point) :
    |coefficient g χ x z - coefficient g χ y z| ≤
      (M * min 1 (|a| * ‖z‖) + 2*a) * ‖x-y‖ := by
  have h₁ : |χ (x-z) - χ x| ≤ min 1 (|a| * ‖z‖) := by
    refine le_min (abs_le.mpr ⟨?_, ?_⟩) ?_
    · linarith only [(hc (x-z)).1, (hc x).2]
    · linarith only [(hc (x-z)).2, (hc x).1]
    simpa only [sub_right_comm x z x, sub_self, zero_sub, norm_neg, abs_of_pos ha]
      using scalar_lip hdχ hχ (x-z) x
  have hshift : x-z-(y-z) = x-y := by abel
  have h₂ : |χ (x-z) - χ x - (χ (y-z) - χ y)| ≤ 2*a*‖x-y‖ := by
    rw [sub_sub_sub_comm, ← Real.norm_eq_abs]
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, two_mul, add_mul]
    exact add_le_add (hshift ▸ scalar_lip hdχ hχ (x-z) (y-z)) (scalar_lip hdχ hχ x y)
  have h₃ : |g (x-z) - g (y-z)| ≤ M * ‖x-y‖ := hshift ▸ scalar_lip hd hb (x-z) (y-z)
  rw [show coefficient g χ x z - coefficient g χ y z =
      (g (x-z) - g (y-z)) * (χ (x-z) - χ x) +
      g (y-z) * (χ (x-z) - χ x - (χ (y-z) - χ y)) by unfold coefficient; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul h₃ h₁ (abs_nonneg _) (mul_nonneg (zero_le_one.trans hm)
    (norm_nonneg _))) ((mul_le_of_le_one_left (abs_nonneg _) (hg.2 _)).trans h₂)).trans_eq
      (by ring)

/-- Lipschitz cost of localizing a bounded, smooth scalar. -/
theorem commutator_lip {χ : Field} (hm : 1 ≤ M) (hg : Bdd g) (hd : ContDiff ℝ ∞ g)
    (hb : ∀ x, ‖fderiv ℝ g x‖ ≤ M) (ha : 0 < a)
    (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1) (hdχ : ContDiff ℝ ∞ χ)
    (hχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ a) (x y : Point) :
    ‖(vel (g*χ) x - χ x • vel g x) - (vel (g*χ) y - χ y • vel g y)‖ ≤
      (M * (∫ z, errorTerm a z) + 2*a*(4*√π)) * ‖x-y‖ := by
  obtain ⟨ix,ex⟩ := integral_coefficient hg hc hdχ x
  obtain ⟨iy,ey⟩ := integral_coefficient hg hc hdχ y
  have he : Integrable (errorTerm a) :=
    singleKernel_integrable.norm.mono' (error_measurable a) (Eventually.of_forall (error_bound a))
  have h₁ := he.const_mul M
  have h₂ := singleKernel_integrable.norm.const_mul (2*a)
  rw [ex, ey, ← integral_sub ix iy]
  calc
    _ ≤ ∫ z, (M * errorTerm a z + 2*a*‖singleKernel z‖) * ‖x-y‖ := by
      refine norm_integral_le_of_norm_le ((h₁.add h₂).mul_const _) ?_
      filter_upwards with z
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (coefficient_lip hm hg hd hb ha hc hdχ hχ x y z)
        (norm_nonneg _)).trans_eq (by unfold errorTerm; ring)
    _ ≤ _ := by
      rw [integral_mul_const, integral_add h₁ h₂, integral_const_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left singleKernel_l1 (by positivity)))
        (norm_nonneg _)

end LogEuler.Plane.Precision
