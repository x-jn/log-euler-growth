/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Tail.Contraction
public import LogEuler.Tail.Convolution

/-! Weighted derivative bounds under the two integrals in the Picard update. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace LogEuler.Plane.Picard.Tail

variable {K : Kernel} {f : Field} {τ M : ℝ} {P : Map} {r : ℝ} {p : Space}

private def force (K : Kernel) (f : Field) (P : Map) (a : ℝ) (p : Space) : Point :=
  ∫ z, density f P a z p • K z

private theorem force_estimate (h : Admissible K f τ M) (hs : Smooth P) (cp : Close P)
    {a : ℝ} (ha : a ∈ unit) :
    ContDiffOn ℝ ∞ (force K f P a) tube ∧
      ∀ k : ℕ, ∀ p ∈ tube, ∀ C : ℝ, 0 ≤ C →
        (∀ z : Point, ‖iteratedFDeriv ℝ k (density f P a z) p‖ ≤ C * weight (p.2 - z)) →
        ‖iteratedFDeriv ℝ k (force K f P a) p‖ ≤ C * M := by
  have hi := weighted_integral (g := density f P a) h.1
    (fun _ hp => (Perturbation.force_integrable h hs.1 cp ha hp).aestronglyMeasurable)
    (density_smooth hs h.2.1 ha) (by
      intro k
      obtain ⟨C, hC, hc⟩ := density_norm hs cp h.2.1 k
      exact ⟨C, hC, hc a ha⟩)
  exact ⟨hi.1, hi.2.2⟩

/-- A pointwise majorant for the density derivatives can depend on the time
of integration. Only its integral over the remaining time enters the bound. -/
theorem average_estimate (h : Admissible K f τ M) (hs : Smooth P) (cp : Close P)
    (hr : r ∈ unit) :
    ContDiffOn ℝ ∞ (average K f P r) tube ∧
      ∀ k : ℕ, ∀ p ∈ tube, ∀ B : ℝ → ℝ, Continuous B → (∀ a ∈ unit, 0 ≤ B a) →
        (∀ a ∈ unit, ∀ z : Point,
          ‖iteratedFDeriv ℝ k (density f P a z) p‖ ≤ B a * weight (p.2 - z)) →
        ‖iteratedFDeriv ℝ k (average K f P r) p‖ ≤ (∫ a in Icc r 1, B a) * M := by
  have sub : Icc r 1 ⊆ unit := Icc_subset_Icc hr.1 le_rfl
  have ha : ∀ᵐ a ∂volume.restrict (Icc r 1), a ∈ unit :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hmem => sub hmem
  have hm : ∀ p ∈ tube,
      AEStronglyMeasurable (fun a => force K f P a p) (volume.restrict (Icc r 1)) :=
    fun _ hp =>
      ((Perturbation.force_continuous h hs.1 cp hp).mono sub).integrableOn_Icc.aestronglyMeasurable
  have hi := smooth_integral (g := force K f P) hm
    (ha.mono fun _ hmem => (force_estimate h hs cp hmem).1) (by
      intro k
      obtain ⟨C, hC, hc⟩ := density_norm hs cp h.2.1 k
      exact ⟨fun _ => C * M, continuousOn_const.integrableOn_Icc,
        ha.mono fun a hmem p hp => (force_estimate h hs cp hmem).2 k p hp C
          (zero_le_one.trans hC) (fun z => hc a hmem z p hp)⟩)
  refine ⟨hi.1, ?_⟩
  intro k p hp B hc hb hbound
  change ‖iteratedFDeriv ℝ k (fun x => ∫ a in Icc r 1, force K f P a x) p‖ ≤ _
  rw [(hi.2 k p hp).2]
  calc
    _ ≤ ∫ a in Icc r 1, B a * M :=
      norm_integral_le_of_norm_le (hc.mul continuous_const).continuousOn.integrableOn_Icc
        (ha.mono fun a hmem => (force_estimate h hs cp hmem).2 k p hp (B a)
          (hb a hmem) (hbound a hmem))
    _ = _ := integral_mul_const _ _

theorem average_constant (h : Admissible K f τ M) (hs : Smooth P) (cp : Close P)
    (hr : r ∈ unit)
    (k : ℕ) (hp : p ∈ tube) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ a ∈ unit, ∀ z : Point,
      ‖iteratedFDeriv ℝ k (density f P a z) p‖ ≤ C * weight (p.2 - z)) :
    ‖iteratedFDeriv ℝ k (average K f P r) p‖ ≤ C * M := by
  refine ((average_estimate h hs cp hr).2 k p hp (fun _ => C) continuous_const
    (fun _ _ => hC) hbound).trans ?_
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans h.2.2.2.1)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
  exact mul_le_of_le_one_left hC (max_le (sub_le_self _ hr.1) zero_le_one)

end LogEuler.Plane.Picard.Tail
