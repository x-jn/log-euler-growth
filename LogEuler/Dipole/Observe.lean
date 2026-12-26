/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Dipole.Pull
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiating a transported observable. The weight is continuous and
compactly supported at the initial time. No global bound on the observable
or its differential is required. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace LogEuler.Plane.Dipole

open Saddle

variable {f g : Field} {u : Wind} {T t s : ℝ} {Φ : Flow} {θ ρ : History}

private theorem label_continuous (hf : Tracks u T Φ) (ht : t ∈ Icc 0 T)
    (hs : s ∈ Icc 0 T) : Continuous (fun z => Φ t z s) := by
  obtain ⟨L,hL,hl⟩ := hf.2.2
  have h : LipschitzWith ⟨L, zero_le_one.trans hL⟩ (fun z => Φ t z s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    exact hl t ht s hs x y
  exact h.continuous

/-- Absolute convergence of any continuous observation at a fixed time. -/
theorem observe_integrable (hf : Tracks u T Φ)
    (hc : HasCompactSupport (ρ 0)) (hc' : Continuous (ρ 0))
    (hr : ∀ t ∈ Icc 0 T, ∀ z, ρ t (Φ 0 z t) = ρ 0 z)
    (hg : Continuous g) (ht : t ∈ Icc 0 T) : Integrable (fun z => ρ t z * g z) := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hinv (z : Point) : Φ 0 (Φ t z 0) t = z :=
    (hf.2.1 t ht 0 h0 t ht z).trans (hf.1 t ht z).2
  have he (z : Point) : ρ t z = ρ 0 (Φ t z 0) := by
    rw [← hr t ht, hinv]
  have hct : Continuous (ρ t) := by
    rw [funext he]
    exact hc'.comp (label_continuous hf ht h0)
  have hkt : HasCompactSupport (ρ t) := by
    apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image
      (label_continuous hf h0 ht))
    intro z hz
    exact ⟨Φ t z 0, subset_tsupport (ρ 0) (show ρ 0 (Φ t z 0) ≠ 0 by rw [← he]; exact hz),
      hinv z⟩
  exact (hct.mul hg).integrable_of_hasCompactSupport hkt.mul_right

private def weighted (w : Field) (Φ : Flow) (v : History) (s : ℝ) (z : Point) : ℝ :=
  w z * v s (Φ 0 z s)

/-- Every continuous space-time observable has an integrable majorant on
the trajectories from the initial support, uniform over the closed slab. -/
private theorem along_support {w : Field} {v : History} (hT : 0 < T) (hf : Tracks u T Φ)
    (hc : HasCompactSupport w) (hc' : Continuous w)
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ)) :
    (∀ s ∈ Icc 0 T, Integrable (weighted w Φ v s)) ∧
    ContinuousOn (fun s => ∫ z, weighted w Φ v s z) (Icc 0 T) ∧
    ∃ b : Field, Integrable b ∧ ∀ z, ∀ s ∈ Icc 0 T, ‖weighted w Φ v s z‖ ≤ b z := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨R,hR⟩ := hc.isCompact.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.1 0 h0 0).1.1
  obtain ⟨L,hL,hl⟩ := hf.2.2
  have hball (z : Point) (hz : w z ≠ 0) (s : ℝ) (hs : s ∈ Icc 0 T) :
      Φ 0 z s ∈ Metric.closedBall (0 : Point) (L*R + C) := by
    have hd := hl 0 h0 s hs z 0
    rw [sub_zero] at hd
    apply mem_closedBall_zero_iff.mpr
    calc
      _ = ‖(Φ 0 z s - Φ 0 0 s) + Φ 0 0 s‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        (hd.trans (mul_le_mul_of_nonneg_left (hR _ (subset_tsupport w hz)) (zero_le_one.trans hL)))
        (hC _ hs))
  have compact := (isCompact_Icc (a := (0:ℝ)) (b := T)).prod
    (isCompact_closedBall (0 : Point) (L*R+C))
  obtain ⟨K,hK⟩ := compact.exists_bound_of_continuousOn
    (hv.mono (prod_mono (Subset.refl _) (subset_univ _)))
  have hb (z : Point) (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖weighted w Φ v s z‖ ≤ ‖w z‖ * K := by
    by_cases hz : w z = 0
    · simp [weighted, hz]
    rw [weighted, norm_mul]
    exact mul_le_mul_of_nonneg_left (hK (s, Φ 0 z s) ⟨hs,hball z hz s hs⟩) (norm_nonneg _)
  have hi (s : ℝ) (hs : s ∈ Icc 0 T) : Integrable (weighted w Φ v s) := by
    have hcont : Continuous (fun z => v s (Φ 0 z s)) :=
      hv.comp_continuous (f := fun z => (s,Φ 0 z s))
        (continuous_const.prodMk (label_continuous hf h0 hs)) (fun _ => ⟨hs,mem_univ _⟩)
    exact (hc'.mul hcont).integrable_of_hasCompactSupport hc.mul_right
  have hbi : Integrable (fun z => ‖w z‖ * K) :=
    (hc'.integrable_of_hasCompactSupport hc).norm.mul_const K
  refine ⟨hi, ?_, _, hbi, hb⟩
  apply continuousOn_of_dominated (bound := fun z => ‖w z‖ * K)
    (fun s hs => (hi s hs).aestronglyMeasurable)
    (fun s hs => Eventually.of_forall fun z => hb z s hs) hbi
  filter_upwards with z
  exact continuousOn_const.mul (hv.comp' (f := fun s => (s, Φ 0 z s))
    (continuousOn_id.prodMk (hf.1 0 h0 z).1.1) (fun _ hs => ⟨hs,mem_univ _⟩))

/-- Continuity of the rate up to the two faces determines the one-sided
derivatives, although trajectories only have an interior ODE in `Tracks`. -/
private theorem extend_derivative {F G : ℝ → ℝ} (hT : 0 < T)
    (hc : ContinuousOn F (Icc 0 T)) (hg : ContinuousOn G (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt F (G s) s) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt F (G t) (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← closure_Ioo hT.ne]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (convex_Ioo _ _) isOpen_Ioo ?_ ?_
  · rw [closure_Ioo hT.ne]
    exact fun s hs => (hc s hs).mono Ioo_subset_Icc_self
  have hG : Tendsto G (𝓝[Ioo 0 T] t) (𝓝 (G t)) := (hg t ht).mono Ioo_subset_Icc_self
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := StrongDual.smulRightL ℝ ℝ ℝ 1
  refine ((L.continuous.tendsto (G t)).comp hG).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hd s hs).hasFDerivAt.fderiv.symm

/-- Transported observations satisfy the material derivative formula at
all times, including both endpoints. -/
theorem observe (h : Closed single f T θ u) (hf : Tracks u T Φ) (hv : Area Φ T)
    {ρ : History} (hc : HasCompactSupport (ρ 0)) (hc' : Continuous (ρ 0))
    (hr : ∀ t ∈ Icc 0 T, ∀ z, ρ t (Φ 0 z t) = ρ 0 z)
    (g : Field) (hg : ContDiff ℝ 1 g) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun t => ∫ z, ρ t z * g z)
      (∫ z, ρ t z * fderiv ℝ g z (u t z)) (Icc 0 T) t := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, h.1.le⟩
  let G : History := fun _ z => g z
  let D : History := fun s z => fderiv ℝ g z (u s z)
  have hg' : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ) :=
    (hg.continuous.comp continuous_snd).continuousOn
  have hd' : ContinuousOn (Function.uncurry D) (Icc 0 T ×ˢ univ) :=
    ((hg.continuous_fderiv one_ne_zero).comp continuous_snd).continuousOn.clm_apply
      h.2.2.2.1.continuousOn
  obtain ⟨hi,hG,_⟩ := along_support h.1 hf hc hc' hg'
  obtain ⟨hj,hD,b,hb,hbound⟩ := along_support h.1 hf hc hc' hd'
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun r => ∫ z, weighted (ρ 0) Φ G r z) (∫ z, weighted (ρ 0) Φ D s z) s := by
    have hi' := Ioo_subset_Icc_self hs
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := weighted (ρ 0) Φ G) (F' := weighted (ρ 0) Φ D) (bound := b)
      (Ioo_mem_nhds hs.1 hs.2) ?_ (hi s hi') (hj s hi').aestronglyMeasurable ?_ hb ?_).2
    · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr using
        (hi r (Ioo_subset_Icc_self hr)).aestronglyMeasurable
    · exact Eventually.of_forall fun z r h => hbound z r (Ioo_subset_Icc_self h)
    exact Eventually.of_forall fun z r hr =>
      (((hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
        ((hf.1 0 h0 z).1.2 r hr))).const_mul (ρ 0 z)
  have hid (v : History) (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∫ z, ρ s z * v s z) = ∫ z, weighted (ρ 0) Φ v s z := by
    rw [← pull_int hf hv h0 hs (fun z => ρ s z * v s z)]
    exact integral_congr_ae (Eventually.of_forall fun z =>
      congrArg (· * v s (Φ 0 z s)) (hr s hs z))
  rw [hid D t ht]
  exact (extend_derivative h.1 hG hD hd ht).congr_of_mem (hid G) ht

end LogEuler.Plane.Dipole
