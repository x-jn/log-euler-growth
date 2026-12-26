/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Core
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Exact derivative factors and Schwartz seminorms under spatial dilation. -/
@[expose] public section
noncomputable section
open scoped ContDiff
namespace LogEuler.Plane.Zoom

variable {m : ℝ → ℝ} {L : ℝ} {f : Field}

theorem iterated_rescale (c L : ℝ) (hf : ContDiff ℝ ∞ f) (b : ℕ) (x : Point) :
    iteratedFDeriv ℝ b (fun y => c • f (L • y)) x =
      (c * L^b) • iteratedFDeriv ℝ b f (L • x) := by
  let A := L • (1 : Point →L[ℝ] Point)
  change iteratedFDeriv ℝ b (c • (f ∘ A)) x = _
  have hcomp : ContDiff ℝ ∞ (f ∘ A) := hf.comp A.contDiff
  have hb : (b : ℕ∞ω) ≤ ∞ := by simp
  rw [iteratedFDeriv_const_smul_apply (hcomp.of_le hb).contDiffAt,
    A.iteratedFDeriv_comp_right hf x hb, mul_smul]
  congr 1
  ext v
  change iteratedFDeriv ℝ b f (L • x) (fun i => L • v i) =
    (L^b) • (iteratedFDeriv ℝ b f (L • x) v)
  simpa using (iteratedFDeriv ℝ b f (L • x)).map_smul_univ (fun _ => L) v

theorem shrink_eq (m : ℝ → ℝ) (L : ℝ) (f : Field) :
    shrink m L f = fun x => (m L)⁻¹ • f (L • x) := by
  funext x
  simp [shrink, div_eq_inv_mul]

theorem iterated_shrink (hf : ContDiff ℝ ∞ f) (b : ℕ) (x : Point) :
    iteratedFDeriv ℝ b (shrink m L f) x =
      ((m L)⁻¹ * L^b) • iteratedFDeriv ℝ b f (L • x) := by
  rw [shrink_eq]
  exact iterated_rescale _ _ hf b x

theorem rescale_bound (hL : 0 < L) (c : ℝ) (hf : ContDiff ℝ ∞ f)
    (a b : ℕ) (x : Point) :
    (1 + ‖x‖)^a * ‖iteratedFDeriv ℝ b (fun y => c • f (L • y)) x‖ ≤
      ((1 + L⁻¹)^a * ‖c * L^b‖) *
        ((1 + ‖L • x‖)^a * ‖iteratedFDeriv ℝ b f (L • x)‖) := by
  have he : L⁻¹ * ‖L • x‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hL.le, inv_mul_cancel_left₀ hL.ne']
  have hx : 1 + ‖x‖ ≤ (1 + L⁻¹) * (1 + ‖L • x‖) := by
    nlinarith only [norm_nonneg (L • x), inv_pos.mpr hL, he]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx a)
    (norm_nonneg _)).trans_eq ?_
  rw [iterated_rescale _ _ hf, norm_smul (c * L^b), mul_pow]
  ring

theorem smooth_rescale (c L : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y => c • f (L • y)) :=
  (hf.comp (L • (1 : Point →L[ℝ] Point)).contDiff).const_smul c

theorem rapid_shrink (hL : 0 < L) {f : Field} (hf : Rapid f) : Rapid (shrink m L f) := by
  rw [shrink_eq]
  refine ⟨smooth_rescale _ _ hf.1, fun a b => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 a b
  refine ⟨((1 + L⁻¹)^a * ‖(m L)⁻¹ * L^b‖) * C, fun x => ?_⟩
  exact (rescale_bound hL _ hf.1 a b x).trans
    (mul_le_mul_of_nonneg_left (hC _) (by positivity))

theorem deriv_rescale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c L : ℝ) {v : Point → E} (hv : Differentiable ℝ v) (x : Point) :
    fderiv ℝ (fun z => c • v (L • z)) x = (c * L) • fderiv ℝ v (L • x) := by
  let A := L • (1 : Point →L[ℝ] Point)
  have hd := (((hv (A x)).hasFDerivAt.comp x A.hasFDerivAt).const_smul c).fderiv
  change fderiv ℝ (c • (v ∘ A)) x = _
  rw [hd]
  apply ContinuousLinearMap.ext
  intro y
  change c • (fderiv ℝ v (L • x) (L • y)) = (c * L) • (fderiv ℝ v (L • x) y)
  rw [map_smul, mul_smul]

theorem deriv_reduceV (hL : 0 < L) {v : Point → Point} (hv : Differentiable ℝ v)
    (x : Point) : fderiv ℝ (reduceV L v) x = fderiv ℝ v (L • x) := by
  unfold reduceV
  rw [deriv_rescale _ _ hv, inv_mul_cancel₀ hL.ne', one_smul]

theorem rescale_material (hL : 0 < L) (c : ℝ) (hf : Differentiable ℝ f) (x y : Point) :
    fderiv ℝ (fun z => c • f (L • z)) x (L⁻¹ • y) =
      c • (fderiv ℝ f (L • x) y) := by
  rw [deriv_rescale _ _ hf]
  change (c * L) • fderiv ℝ f (L • x) (L⁻¹ • y) = _
  rw [map_smul, ← mul_smul, mul_inv_cancel_right₀ hL.ne']

end LogEuler.Plane.Zoom
