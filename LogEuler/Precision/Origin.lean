/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Precision.Core
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! The norm of the velocity differential at the hyperbolic point. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Precision

open Steady

variable {f : Field} {v : Point → Point} {δ : ℝ}

/-- Commuting with a single reflection forces diagonality. The trace then
fixes both diagonal magnitudes, also for the maximum norm on the plane. -/
theorem origin_norm {m : ℝ → ℝ} (hm : SymbolBound m) (hf : Rapid f)
    (ho : OddOdd f) (hv : Velocity m f v) :
    ‖fderiv ℝ v 0‖ = |(fderiv ℝ v 0 (1,0)).1| := by
  let A := axisFlip true
  let D := fderiv ℝ v 0
  have he : v ∘ A = A ∘ v := by
    have hr := hv.reflect true
    rw [ho.reflect_eq true] at hr
    funext x
    have hh : v (A x) = A (v (A (A x))) :=
      (hv.2.2 (A x)).2.trans (hr.2.2 (A x)).2.symm
    rw [show A (A x) = x from axisFlip_twice true x] at hh
    exact hh
  have hd : HasFDerivAt v D 0 :=
    ((hv.smooth_of_bound hm hf.moments).differentiable (by simp) 0).hasFDerivAt
  have hd' : HasFDerivAt v D (A 0) := by rwa [map_zero]
  have hc := hd'.comp (0 : Point) A.hasFDerivAt
  rw [he] at hc
  have hcomm (x : Point) : D (A x) = A (D x) :=
    DFunLike.congr_fun (hc.unique (A.hasFDerivAt.comp 0 hd)) x
  have h₁ : (D (1,0)).2 = 0 := by
    have hh := congrArg Prod.snd (hcomm (1,0))
    rw [show A (1,0) = -(1,0) by ext <;> simp [A], map_neg] at hh
    change -(D (1,0)).2 = (D (1,0)).2 at hh
    linarith
  have h₂ : (D (0,1)).1 = 0 := by
    have hh := congrArg Prod.fst (hcomm (0,1))
    rw [show A (0,1) = (0,1) by simp [A]] at hh
    change (D (0,1)).1 = -(D (0,1)).1 at hh
    linarith
  have h₃ : (D (0,1)).2 = -(D (1,0)).1 :=
    eq_neg_of_add_eq_zero_right (hv.divergence_of_bound hm hf.moments 0)
  change ‖D‖ = |(D (1,0)).1|
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) ?_
    intro x
    have he' : D x = x.1 • D (1,0) + x.2 • D (0,1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    rw [he', Prod.norm_def]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      h₁, h₂, h₃, mul_zero, add_zero, zero_add, Real.norm_eq_abs, abs_mul, abs_neg]
    simpa only [Real.norm_eq_abs, mul_comm] using
      max_le (mul_le_mul_of_nonneg_left (norm_fst_le x) (abs_nonneg (D (1,0)).1))
        (mul_le_mul_of_nonneg_left (norm_snd_le x) (abs_nonneg (D (1,0)).1))
  · simpa [Prod.norm_def] using (norm_fst_le (D (1,0))).trans (D.le_opNorm (1,0))

/-- Positive compression at zero gives simultaneous upper strain and lower
horizontal compression bounds on one closed ball. -/
theorem origin_box (hf : Rapid f) (ho : OddOdd f) (hv : Velocity single f v)
    (h : 0 < -(fderiv ℝ v 0 (1,0)).1) (he : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Point, ‖x‖ ≤ R →
      ‖fderiv ℝ v x‖ ≤ -(fderiv ℝ v 0 (1,0)).1 + δ ∧
      -(fderiv ℝ v 0 (1,0)).1 - δ ≤ -(fderiv ℝ v x (1,0)).1 := by
  have hn : ‖fderiv ℝ v 0‖ = -(fderiv ℝ v 0 (1,0)).1 :=
    (origin_norm SymbolBound.single_bound hf ho hv).trans (abs_of_neg (neg_pos.mp h))
  have hc := (hv.smooth_single hf.moments).continuous_fderiv (by simp)
  have he₁ : ∀ᶠ x in 𝓝 (0 : Point), ‖fderiv ℝ v x‖ < -(fderiv ℝ v 0 (1,0)).1 + δ :=
    hc.norm.continuousAt.eventually (gt_mem_nhds (hn.trans_lt (lt_add_of_pos_right _ he)))
  have hd : Continuous (fun x => -(fderiv ℝ v x (1,0)).1) :=
    (hc.clm_apply continuous_const).fst.neg
  have he₂ : ∀ᶠ x in 𝓝 (0 : Point), -(fderiv ℝ v 0 (1,0)).1 - δ < -(fderiv ℝ v x (1,0)).1 :=
    hd.continuousAt.eventually (lt_mem_nhds (sub_lt_self _ he))
  obtain ⟨R,hR,hs⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (he₁.and he₂)
  refine ⟨R,hR,fun x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := hs (mem_closedBall_zero_iff.mpr hx)
  exact ⟨h₁.le,h₂.le⟩

end LogEuler.Plane.Precision
