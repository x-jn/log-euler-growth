/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Local.Integral
public import LogEuler.Tail.Core

/-!
# Differentiation under locally dominated integrals

This adapts the proof in `LogEuler.Local.Integral`. The dominating functions may
depend on the base point and the derivative order. In particular, the exceptional
sets for the bounds need not be the same at different base points.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Picard.Tail

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-! ## Measurability of a derivative with a rough parameter

Only the sections at fixed points of the open slab need to be measurable.
Take difference quotients along the three coordinate lines and recover the
linear map from those evaluations. -/

section Measurability

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : α → Space → F} {p : Space}

private theorem measurable_direction
    (hm : ∀ q ∈ tube, AEStronglyMeasurable (fun z => g z q) μ)
    (hp : p ∈ tube) (hs : ∀ᵐ z ∂μ, DifferentiableAt ℝ (g z) p) (v : Space) :
    AEStronglyMeasurable (fun z => fderiv ℝ (g z) p v) μ := by
  classical
  let u (s : ℝ) := p + s • v
  have hu0 : u 0 = p := by simp [u]
  have hu : HasDerivAt u v 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
  let d (s : ℝ) (z : α) := if u s ∈ tube then s⁻¹ • (g z (u s) - g z p) else 0
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ)) (f := d) ?_ ?_
  · intro s
    by_cases h : u s ∈ tube
    · simp only [d, h, ↓reduceIte]
      exact ((hm _ h).sub (hm _ hp)).const_smul _
    · simp only [d, h, ↓reduceIte]
      exact aestronglyMeasurable_const
  · filter_upwards [hs] with z hz
    have hcomp : HasDerivAt (g z ∘ u) (fderiv ℝ (g z) p v) 0 := by
      apply HasFDerivAt.comp_hasDerivAt (f := u) (l := g z) 0 _ hu
      rw [hu0]
      exact hz.hasFDerivAt
    apply hcomp.tendsto_slope_zero.congr'
    have hu' : ∀ᶠ s in 𝓝 (0:ℝ), u s ∈ tube :=
      hu.continuousAt.eventually (tube_open.mem_nhds (hu0.symm ▸ hp))
    filter_upwards [hu'.filter_mono nhdsWithin_le_nhds] with s hs'
    simp [d, hs', hu0]

private theorem measurable_fderiv_param
    (hm : ∀ q ∈ tube, AEStronglyMeasurable (fun z => g z q) μ)
    (hp : p ∈ tube) (hs : ∀ᵐ z ∂μ, DifferentiableAt ℝ (g z) p) :
    AEStronglyMeasurable (fun z => fderiv ℝ (g z) p) μ := by
  let e₀ : Space := (1, 0)
  let e₁ : Space := (0, 1, 0)
  let e₂ : Space := (0, 0, 1)
  let P₀ := ContinuousLinearMap.fst ℝ ℝ Point
  let P₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Point)
  let P₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Point)
  have hproj (P : Space →L[ℝ] ℝ) (v : Space) :
      AEStronglyMeasurable (fun z => P.smulRight (fderiv ℝ (g z) p v)) μ :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space F P).continuous.comp_aestronglyMeasurable
      (measurable_direction hm hp hs v)
  apply AEStronglyMeasurable.congr (((hproj P₀ e₀).add (hproj P₁ e₁)).add (hproj P₂ e₂))
  refine Eventually.of_forall fun z => ?_
  apply ContinuousLinearMap.ext
  intro x
  have hx : P₀ x • e₀ + P₁ x • e₁ + P₂ x • e₂ = x := by
    ext <;> simp [P₀, P₁, P₂, e₀, e₁, e₂]
  simpa only [map_add, map_smul] using! congrArg (fderiv ℝ (g z) p) hx

end Measurability

/-! ## Differentiation at every order -/

section Integration

variable {g : α → Space → Point}
    (hs : ∀ᵐ z ∂μ, ContDiffOn ℝ ∞ (g z) tube)
    (hd : ∀ y ∈ tube, ∀ k : ℕ, ∃ b : α → ℝ, Integrable b μ ∧
      ∀ᵐ z ∂μ, ∀ p ∈ tube, ‖p - y‖ ≤ 1 → ‖iteratedFDeriv ℝ k (g z) p‖ ≤ b z)

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 4
include hs hd in
private theorem jet_step (k : ℕ)
    (hi : ∀ p ∈ tube, Integrable (fun z => iteratedFDeriv ℝ k (g z) p) μ ∧
      iteratedFDeriv ℝ k (fun x => ∫ z, g z x ∂μ) p = ∫ z, iteratedFDeriv ℝ k (g z) p ∂μ)
    (p : Space) (hp : p ∈ tube) :
    Integrable (fun z => fderiv ℝ (iteratedFDeriv ℝ k (g z)) p) μ ∧
    HasFDerivAt (iteratedFDeriv ℝ k (fun x => ∫ z, g z x ∂μ))
      (∫ z, fderiv ℝ (iteratedFDeriv ℝ k (g z)) p ∂μ) p := by
  obtain ⟨b, hb, hbound⟩ := hd p hp (k + 1)
  let U := tube ∩ Metric.closedBall p 1
  have hU : U ∈ 𝓝 p :=
    inter_mem (tube_open.mem_nhds hp) (Metric.closedBall_mem_nhds p zero_lt_one)
  have hpU : p ∈ U := mem_of_mem_nhds hU
  have hdiff : ∀ᵐ z ∂μ, ∀ q ∈ tube, DifferentiableAt ℝ (iteratedFDeriv ℝ k (g z)) q := by
    filter_upwards [hs] with z hz q hq
    exact (hz.contDiffAt (tube_open.mem_nhds hq)).differentiableAt_iteratedFDeriv (by simp)
  have hnorm : ∀ᵐ z ∂μ, ∀ q ∈ U,
      ‖fderiv ℝ (iteratedFDeriv ℝ k (g z)) q‖ ≤ b z := by
    filter_upwards [hbound] with z hz q hq
    rw [norm_fderiv_iteratedFDeriv]
    exact hz q hq.1 (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hq.2)
  have hmeas := measurable_fderiv_param (g := fun z => iteratedFDeriv ℝ k (g z))
    (fun q hq => (hi q hq).1.aestronglyMeasurable) hp
    (hdiff.mono fun _ hz => hz p hp)
  refine ⟨hb.mono' hmeas (hnorm.mono fun _ hz => hz p hpU), ?_⟩
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun q z => iteratedFDeriv ℝ k (g z) q)
    (F' := fun q z => fderiv ℝ (iteratedFDeriv ℝ k (g z)) q)
    hU
    (eventually_of_mem (tube_open.mem_nhds hp) fun q hq => (hi q hq).1.aestronglyMeasurable)
    (hi p hp).1 hmeas hnorm hb
    (hdiff.mono fun _ hz q hq => (hz q hq.1).hasFDerivAt)
  exact hderiv.congr_of_eventuallyEq
    (eventually_of_mem (tube_open.mem_nhds hp) fun q hq => (hi q hq).2)

/-- Integrable domination on a unit neighbourhood of each point in the slab
suffices for smoothness and the integral identity at every derivative order. -/
theorem smooth_integral_local
    (hm : ∀ p ∈ tube, AEStronglyMeasurable (fun z => g z p) μ)
    (hs : ∀ᵐ z ∂μ, ContDiffOn ℝ ∞ (g z) tube)
    (hd : ∀ y ∈ tube, ∀ k : ℕ, ∃ b : α → ℝ, Integrable b μ ∧
      ∀ᵐ z ∂μ, ∀ p ∈ tube, ‖p - y‖ ≤ 1 → ‖iteratedFDeriv ℝ k (g z) p‖ ≤ b z) :
    ContDiffOn ℝ ∞ (fun p => ∫ z, g z p ∂μ) tube ∧
      ∀ k : ℕ, ∀ p ∈ tube, Integrable (fun z => iteratedFDeriv ℝ k (g z) p) μ ∧
        iteratedFDeriv ℝ k (fun x => ∫ z, g z x ∂μ) p = ∫ z, iteratedFDeriv ℝ k (g z) p ∂μ := by
  have hj : ∀ k : ℕ, ∀ p ∈ tube, Integrable (fun z => iteratedFDeriv ℝ k (g z) p) μ ∧
      iteratedFDeriv ℝ k (fun x => ∫ z, g z x ∂μ) p = ∫ z, iteratedFDeriv ℝ k (g z) p ∂μ := by
    intro k
    induction k with
    | zero =>
      intro p hp
      obtain ⟨b, hb, hbound⟩ := hd p hp 0
      have hi : Integrable (fun z => g z p) μ := by
        apply hb.mono' (hm p hp)
        filter_upwards [hbound] with z hz
        simpa only [norm_iteratedFDeriv_zero] using hz p hp (by simp)
      let L := (continuousMultilinearCurryFin0 ℝ Space Point).symm.toContinuousLinearEquiv
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact ⟨L.toContinuousLinearMap.integrable_comp hi,
        (L.integral_comp_comm (μ := μ) (fun z => g z p)).symm⟩
    | succ k ih =>
      intro p hp
      obtain ⟨hi, he⟩ := jet_step hs hd k ih p hp
      let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Space)
        Point).symm.toContinuousLinearEquiv
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      rw [he.fderiv]
      exact ⟨L.toContinuousLinearMap.integrable_comp hi,
        (L.integral_comp_comm (μ := μ)
          (fun z => fderiv ℝ (iteratedFDeriv ℝ k (g z)) p)).symm⟩
  refine ⟨contDiffOn_of_differentiableOn (fun k _ => ?_), hj⟩
  have hdiff : DifferentiableOn ℝ (iteratedFDeriv ℝ k (fun x => ∫ z, g z x ∂μ)) tube :=
    fun p hp => (jet_step hs hd k (hj k) p hp).2.differentiableAt.differentiableWithinAt
  exact hdiff.congr (fun _ hp => iteratedFDerivWithin_of_isOpen k tube_open hp)

end Integration
end LogEuler.Plane.Picard.Tail
