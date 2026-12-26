/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Saddle.Core
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.LinearAlgebra.Determinant

/-! Identification of the signed area ratio of two coordinate chords. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace LogEuler.Plane.Saddle

private theorem det_wedge (D : Point →L[ℝ] Point) :
    D.det = wedge (D (1,0)) (D (0,1)) := by
  change LinearMap.det D.toLinearMap = _
  rw [← LinearMap.det_conj _ (LinearEquiv.finTwoArrow ℝ ℝ).symm,
    ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply, wedge, mul_comm]

variable {F : Point → Point} {x : Point}

/-- At a differentiability point, the signed area ratio tends to the determinant
of the Fréchet derivative, without a differentiability assumption nearby. -/
theorem tri_tendsto_det (hx : DifferentiableAt ℝ F x) :
    Tendsto (fun b : ℝ => wedge (F (x+(b,0)) - F x) (F (x+(0,b)) - F x) / b^2)
      (𝓝[>] 0) (𝓝 (fderiv ℝ F x).det) := by
  have h₁ := (hx.hasFDerivAt.hasLineDerivAt (1,0)).tendsto_slope_zero_right
  have h₂ := (hx.hasFDerivAt.hasLineDerivAt (0,1)).tendsto_slope_zero_right
  have hw : Continuous (fun p : Point × Point => wedge p.1 p.2) := by
    unfold wedge
    fun_prop
  rw [det_wedge]
  refine ((hw.tendsto _).comp (h₁.prodMk_nhds h₂)).congr' ?_
  filter_upwards with b
  simp [Function.comp_apply, wedge, Prod.smul_mk, smul_eq_mul]
  ring

theorem det_of_tri (hx : DifferentiableAt ℝ F x)
    (h : Tendsto (fun b : ℝ => wedge (F (x+(b,0)) - F x) (F (x+(0,b)) - F x) / b^2)
      (𝓝[>] 0) (𝓝 1)) : (fderiv ℝ F x).det = 1 :=
  tendsto_nhds_unique (tri_tendsto_det hx) h

end LogEuler.Plane.Saddle
