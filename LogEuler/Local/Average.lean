/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Local.Contraction
public import LogEuler.Local.Integral
public import LogEuler.Local.Density

/-! Derivative bounds under the two integrals in the Picard update. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace LogEuler.Plane.Picard

variable {K : Kernel} {f : Field} {τ M : ℝ} {P : Map} {r : ℝ} {p : Space}

private def force (K : Kernel) (f : Field) (P : Map) (a : ℝ) (p : Space) : Point :=
  ∫ z, density f P a z p • K z

private theorem force_estimate (h : Ready K f τ M) (hs : Smooth P) {a : ℝ} (ha : a ∈ unit) :
    ContDiffOn ℝ ∞ (force K f P a) tube ∧
      ∀ k : ℕ, ∀ p ∈ tube, ∀ C : ℝ, 0 ≤ C →
        (∀ z : Point, ‖iteratedFDeriv ℝ k (density f P a z) p‖ ≤ C) →
        ‖iteratedFDeriv ℝ k (force K f P a) p‖ ≤ C * M := by
  have hm : ∀ p ∈ tube, AEStronglyMeasurable (fun z => density f P a z p • K z) volume := by
    intro p hp
    have hc : Continuous (fun z => density f P a z p) := by
      apply h.2.1.1.continuous.comp
      exact (hs.2.1 0 zero_mem).continuousOn.comp_continuous (f := fun z => inner P a z p)
        (by unfold inner; fun_prop) (fun _ => tube_mul ha hp _)
    exact hc.aestronglyMeasurable.smul h.1.aestronglyMeasurable
  have hd := density_smooth hs h.2.1 ha
  have hb (k : ℕ) (z : Point) (p : Space) (hp : p ∈ tube) {C : ℝ}
      (hC : ‖iteratedFDeriv ℝ k (density f P a z) p‖ ≤ C) :
      ‖iteratedFDeriv ℝ k (fun q => density f P a z q • K z) p‖ ≤ C * ‖K z‖ :=
    (scalar_vector_norm (hd z) (K z) k hp).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  have hi := smooth_integral (g := fun z p => density f P a z p • K z) hm
    (Eventually.of_forall fun z => (hd z).smul contDiffOn_const) (by
      intro k
      obtain ⟨C, _, hC⟩ := density_norm hs h.2.1 k
      exact ⟨fun z => C * ‖K z‖, h.1.norm.const_mul C,
        Eventually.of_forall fun z p hp => hb k z p hp (hC a ha z p hp)⟩)
  refine ⟨hi.1, ?_⟩
  intro k p hp C hC hbound
  unfold force
  rw [(hi.2 k p hp).2]
  calc
    _ ≤ ∫ z, C * ‖K z‖ := norm_integral_le_of_norm_le (h.1.norm.const_mul C)
      (Eventually.of_forall fun z => hb k z p hp (hbound z))
    _ = C * size K := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h.2.2.2.2.1 hC

/-- A pointwise majorant for the density derivatives can depend on the time
of integration. Only its integral over the remaining time enters the bound. -/
theorem average_estimate (h : Ready K f τ M) (hs : Smooth P) (hr : r ∈ unit) :
    ContDiffOn ℝ ∞ (average K f P r) tube ∧
      ∀ k : ℕ, ∀ p ∈ tube, ∀ B : ℝ → ℝ, Continuous B → (∀ a ∈ unit, 0 ≤ B a) →
        (∀ a ∈ unit, ∀ z : Point, ‖iteratedFDeriv ℝ k (density f P a z) p‖ ≤ B a) →
        ‖iteratedFDeriv ℝ k (average K f P r) p‖ ≤ (∫ a in Icc r 1, B a) * M := by
  have sub : Icc r 1 ⊆ unit := Icc_subset_Icc hr.1 le_rfl
  have ha : ∀ᵐ a ∂volume.restrict (Icc r 1), a ∈ unit :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hmem => sub hmem
  have hm : ∀ p ∈ tube,
      AEStronglyMeasurable (fun a => force K f P a p) (volume.restrict (Icc r 1)) :=
    fun p hp => ((Perturbation.force_continuous h hs.1 hp).mono sub).integrableOn_Icc.aestronglyMeasurable
  have hi := smooth_integral (g := force K f P) hm
    (ha.mono fun _ hmem => (force_estimate h hs hmem).1) (by
      intro k
      obtain ⟨C, hC, hc⟩ := density_norm hs h.2.1 k
      exact ⟨fun _ => C * M, continuousOn_const.integrableOn_Icc,
        ha.mono fun a hmem p hp => (force_estimate h hs hmem).2 k p hp C
          (zero_le_one.trans hC) (fun z => hc a hmem z p hp)⟩)
  refine ⟨hi.1, ?_⟩
  intro k p hp B hc hb hbound
  change ‖iteratedFDeriv ℝ k (fun x => ∫ a in Icc r 1, force K f P a x) p‖ ≤ _
  rw [(hi.2 k p hp).2]
  calc
    _ ≤ ∫ a in Icc r 1, B a * M :=
      norm_integral_le_of_norm_le (hc.mul continuous_const).continuousOn.integrableOn_Icc
        (ha.mono fun a hmem => (force_estimate h hs hmem).2 k p hp (B a)
          (hb a hmem) (hbound a hmem))
    _ = _ := integral_mul_const _ _

theorem average_constant (h : Ready K f τ M) (hs : Smooth P) (hr : r ∈ unit)
    (k : ℕ) (hp : p ∈ tube) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ a ∈ unit, ∀ z : Point, ‖iteratedFDeriv ℝ k (density f P a z) p‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (average K f P r) p‖ ≤ C * M := by
  refine ((average_estimate h hs hr).2 k p hp (fun _ => C) continuous_const
    (fun _ _ => hC) hbound).trans ?_
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans h.2.2.2.1)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
  exact mul_le_of_le_one_left hC (max_le (sub_le_self _ hr.1) zero_le_one)

end LogEuler.Plane.Picard

