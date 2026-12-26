/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Tail.Density
public import LogEuler.Tail.Integral

/-! Smooth weighted kernel integrals and restoration of physical time. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace LogEuler.Plane.Picard.Tail

variable {K : Kernel} {f : Field} {τ M : ℝ} {P : Map}

/-- A bounded displacement of the center costs a fixed factor in domination.
The derivative estimate at the center itself has no such loss. -/
theorem weighted_integral {g : Point → Space → ℝ} (hK : KernelBound K M)
    (hm : ∀ p ∈ tube, AEStronglyMeasurable (fun z => g z p • K z) volume)
    (hs : ∀ z, ContDiffOn ℝ ∞ (g z) tube)
    (hb : ∀ k : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ z : Point, ∀ p ∈ tube,
      ‖iteratedFDeriv ℝ k (g z) p‖ ≤ C * weight (p.2 - z)) :
    ContDiffOn ℝ ∞ (fun p => ∫ z, g z p • K z) tube ∧
    (∀ p ∈ tube, Integrable (fun z => g z p • K z)) ∧
    ∀ k : ℕ, ∀ p ∈ tube, ∀ C : ℝ, 0 ≤ C →
      (∀ z : Point, ‖iteratedFDeriv ℝ k (g z) p‖ ≤ C * weight (p.2 - z)) →
      ‖iteratedFDeriv ℝ k (fun q => ∫ z, g z q • K z) p‖ ≤ C * M := by
  let G (z : Point) (p : Space) := g z p • K z
  have he (k : ℕ) (z : Point) (p : Space) (hp : p ∈ tube) {C : ℝ}
      (hc : ‖iteratedFDeriv ℝ k (g z) p‖ ≤ C * weight (p.2 - z)) :
      ‖iteratedFDeriv ℝ k (G z) p‖ ≤ C * (weight (p.2 - z) * ‖K z‖) := by
    rw [← mul_assoc]
    exact (scalar_vector_norm (hs z) (K z) k hp).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  obtain ⟨h, hjet⟩ := smooth_integral_local (g := G) hm
    (Eventually.of_forall fun z => (hs z).smul contDiffOn_const) (by
      intro y _ k
      obtain ⟨C, hC, hc⟩ := hb k
      refine ⟨fun z => (C * (1+1)^4) * (weight (y.2 - z) * ‖K z‖),
        (hK.centered y.2).1.const_mul _, Eventually.of_forall fun z p hp hd => ?_⟩
      have hdist : ‖(p.2 - z) - (y.2 - z)‖ ≤ 1 := by
        rw [sub_sub_sub_cancel_right]
        exact (norm_snd_le (p - y)).trans hd
      refine (he k z p hp (hc z p hp)).trans ?_
      change _ ≤ C * (1+1)^4 * (weight (y.2 - z) * ‖K z‖)
      rw [mul_assoc C, ← mul_assoc (((1:ℝ) + 1)^4)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (weight_shift hdist) (norm_nonneg _))
        (zero_le_one.trans hC))
  refine ⟨h, ?_, ?_⟩
  · intro p hp
    obtain ⟨C, _, hc⟩ := hb 0
    refine ((hK.centered p.2).1.const_mul C).mono' (hm p hp) (Eventually.of_forall fun z => ?_)
    simpa only [norm_iteratedFDeriv_zero] using he 0 z p hp (hc z p hp)
  · intro k p hp C hC hbound
    change ‖iteratedFDeriv ℝ k (fun q => ∫ z, G z q) p‖ ≤ _
    rw [(hjet k p hp).2]
    refine (norm_integral_le_of_norm_le ((hK.centered p.2).1.const_mul C)
      (Eventually.of_forall fun z => he k z p hp (hbound z))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hK.centered p.2).2 hC

/-- Translation of the scalar contributes exactly the shifted weight. -/
theorem smooth_convolution_tube {g : Space → ℝ} (hK : KernelBound K M)
    (hg : ContDiffOn ℝ ∞ g tube)
    (hb : ∀ k : ℕ, ∃ A : ℝ, 1 ≤ A ∧ ∀ p ∈ tube,
      ‖iteratedFDeriv ℝ k g p‖ ≤ A * weight p.2) :
    ContDiffOn ℝ ∞ (fun p : Space => ∫ z, g (p.1, p.2 - z) • K z) tube ∧
      ∀ p ∈ tube, Integrable (fun z => g (p.1, p.2 - z) • K z) := by
  let G (z : Point) (p : Space) := g (p.1, p.2 - z)
  have hm (p : Space) (hp : p ∈ tube) :
      AEStronglyMeasurable (fun z => G z p • K z) volume := by
    have hc : Continuous (fun z : Point => g (p.1, p.2 - z)) :=
      hg.continuousOn.comp_continuous (f := fun z : Point => (p.1, p.2 - z))
        (by fun_prop) (fun _ => ⟨hp.1, mem_univ _⟩)
    exact hc.aestronglyMeasurable.smul hK.1
  have hs (z : Point) : ContDiffOn ℝ ∞ (G z) tube :=
    hg.comp (f := fun p : Space => (p.1, p.2 - z)) (by fun_prop)
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  have hi := weighted_integral (g := G) hK hm hs (by
    intro k
    obtain ⟨A, hA, ha⟩ := hb k
    refine ⟨A, hA, fun z p hp => ?_⟩
    have hshift : G z = fun q => g (q - (0, z)) := by
      funext q
      change g (q.1, q.2 - z) = g (q.1 - 0, q.2 - z)
      rw [sub_zero]
    rw [hshift, iteratedFDeriv_comp_sub]
    exact ha _ ⟨by simpa using hp.1, mem_univ _⟩)
  exact ⟨hi.1, hi.2.1⟩

private theorem rescale_mem {t : ℝ} (hτ : 0 < τ) (ht : t ∈ Ioo (-τ) τ) (x : Point) :
    (t / τ, x) ∈ tube :=
  ⟨⟨(lt_div_iff₀ hτ).mpr (by simpa using ht.1), (div_lt_one hτ).mpr ht.2⟩, mem_univ _⟩

/-- The spatial Bochner integral exists throughout the physical time slab. -/
theorem conv_integrable (h : Admissible K f τ M) (hs : Smooth P) (cp : Close P)
    {t : ℝ} (ht : t ∈ Ioo (-τ) τ) (x : Point) :
    Integrable (fun z => pull P f τ t (x - z) • K z) :=
  (smooth_convolution_tube h.1 (h.2.1.1.comp_contDiffOn (hs.2.1 _ zero_mem))
    (outer_weight h.2.1 hs cp)).2 _ (rescale_mem h.2.2.1 ht x)

/-- The velocity is jointly smooth in physical space and time. -/
theorem conv_smooth (h : Admissible K f τ M) (hs : Smooth P) (cp : Close P) :
    ContDiffOn ℝ ∞ (Function.uncurry (conv K (pull P f τ))) (Ioo (-τ) τ ×ˢ univ) := by
  have hc := (smooth_convolution_tube h.1 (h.2.1.1.comp_contDiffOn (hs.2.1 _ zero_mem))
    (outer_weight h.2.1 hs cp)).1
  have hL : ContDiff ℝ ∞ (fun p : Space => (p.1 / τ, p.2)) := by fun_prop
  exact hc.comp hL.contDiffOn (fun p hp => rescale_mem h.2.2.1 hp.1 p.2)

end LogEuler.Plane.Picard.Tail
