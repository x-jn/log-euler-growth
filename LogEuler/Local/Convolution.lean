/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Local.Composition
public import LogEuler.Local.Integral
public import LogEuler.Local.Jets

/-! Space-time regularity of convolution with a merely integrable spatial kernel. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace LogEuler.Plane.Picard

variable {K : Kernel} {f : Field} {P : Map}

private theorem positive_orders (hf : Rapid f) (hP : Smooth P) (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i : ℕ, 1 ≤ i → i ≤ k →
      (∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ M) ∧
      ∀ p ∈ tube, ‖iteratedFDeriv ℝ i (P 0) p‖ ≤ M := by
  induction k with
  | zero => exact ⟨1, le_rfl, fun _ hi hi' => (Nat.not_succ_le_zero _ (hi.trans hi')).elim⟩
  | succ k ih =>
    obtain ⟨M, hM, h⟩ := ih
    obtain ⟨A, hA⟩ := hf.2 0 (k+1)
    obtain ⟨B, _, hB⟩ := hP.2.2 (k+1) (Nat.succ_pos _)
    refine ⟨max M (max A B), hM.trans (le_max_left _ _), fun i hi hik => ?_⟩
    rcases hik.eq_or_lt with rfl | hlt
    · refine ⟨fun x => ?_, fun p hp => (hB 0 zero_mem p hp).trans
        ((le_max_right _ _).trans (le_max_right _ _))⟩
      have hx := hA x
      rw [pow_zero, one_mul] at hx
      exact hx.trans ((le_max_left _ _).trans (le_max_right _ _))
    · obtain ⟨h₁, h₂⟩ := h i hi (Nat.le_of_lt_succ hlt)
      exact ⟨fun x => (h₁ x).trans (le_max_left _ _),
        fun p hp => (h₂ p hp).trans (le_max_left _ _)⟩

/-- No bound on the displacement or even the values of the backward map is needed. -/
theorem pull_tube_bounded (hf : Rapid f) (hP : Smooth P) (k : ℕ) :
    ∃ A : ℝ, ∀ p ∈ tube, ‖iteratedFDeriv ℝ k (f ∘ P 0) p‖ ≤ A := by
  rcases k with _ | k
  · obtain ⟨A, hA⟩ := hf.2 0 0
    exact ⟨A, fun p _ => by simpa using hA (P 0 p)⟩
  obtain ⟨M, hM, h⟩ := positive_orders hf hP (k+1)
  exact ⟨compConst (k+1) M, fun p hp =>
    norm_comp_le (Nat.succ_pos _) hM hf.1.contDiffAt
      ((hP.2.1 _ zero_mem).contDiffAt (tube_open.mem_nhds hp))
      (fun i hi hik => (h i hi hik).1 _) (fun i hi hik => (h i hi hik).2 p hp)⟩

/-- Translation in space preserves the open slab and all jet bounds, so that
each derivative of the convolution costs only the mass of the kernel. -/
theorem smooth_convolution_tube {g : Space → ℝ} (hK : Integrable K)
    (hg : ContDiffOn ℝ ∞ g tube)
    (hb : ∀ k : ℕ, ∃ A : ℝ, ∀ p ∈ tube, ‖iteratedFDeriv ℝ k g p‖ ≤ A) :
    ContDiffOn ℝ ∞ (fun p : Space => ∫ z, g (p.1, p.2 - z) • K z) tube ∧
    (∀ p ∈ tube, Integrable (fun z => g (p.1, p.2 - z) • K z)) ∧
    ∀ (k : ℕ) (A : ℝ), (∀ p ∈ tube, ‖iteratedFDeriv ℝ k g p‖ ≤ A) →
      ∀ p ∈ tube, ‖iteratedFDeriv ℝ k (fun q : Space => ∫ z, g (q.1, q.2 - z) • K z) p‖ ≤
        A * size K := by
  let G (z : Point) (p : Space) := g (p.1, p.2 - z) • K z
  have hm (p : Space) (hp : p ∈ tube) : AEStronglyMeasurable (fun z => G z p) volume := by
    have hc : Continuous (fun z : Point => g (p.1, p.2 - z)) :=
      hg.continuousOn.comp_continuous (f := fun z : Point => (p.1, p.2 - z))
        (by fun_prop) (fun _ => ⟨hp.1, mem_univ _⟩)
    exact hc.aestronglyMeasurable.smul hK.aestronglyMeasurable
  have hs (z : Point) : ContDiffOn ℝ ∞ (fun p : Space => g (p.1, p.2 - z)) tube :=
    hg.comp (f := fun p : Space => (p.1, p.2 - z)) (by fun_prop)
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  have he (k : ℕ) (A : ℝ) (hA : ∀ p ∈ tube, ‖iteratedFDeriv ℝ k g p‖ ≤ A)
      (z : Point) (p : Space) (hp : p ∈ tube) :
      ‖iteratedFDeriv ℝ k (G z) p‖ ≤ A * ‖K z‖ := by
    refine (scalar_vector_norm (hs z) (K z) k hp).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hshift : (fun q : Space => g (q.1, q.2 - z)) = fun q => g (q - (0, z)) := by
      funext q
      change g (q.1, q.2 - z) = g (q.1 - 0, q.2 - z)
      rw [sub_zero]
    rw [hshift, iteratedFDeriv_comp_sub]
    exact hA _ ⟨by simpa using hp.1, mem_univ _⟩
  have hd (k : ℕ) : ∃ b : Point → ℝ, Integrable b ∧
      ∀ᵐ z, ∀ p ∈ tube, ‖iteratedFDeriv ℝ k (G z) p‖ ≤ b z := by
    obtain ⟨A, hA⟩ := hb k
    exact ⟨fun z => A * ‖K z‖, hK.norm.const_mul A, Eventually.of_forall (he k A hA)⟩
  obtain ⟨h, hdG⟩ := smooth_integral (g := G) hm
    (Eventually.of_forall fun z => (hs z).smul contDiffOn_const) hd
  refine ⟨h, ?_, fun k A hA p hp => ?_⟩
  · intro p hp
    obtain ⟨A, hA⟩ := hb 0
    refine (hK.norm.const_mul A).mono' (hm p hp) (Eventually.of_forall fun z => ?_)
    simpa only [norm_iteratedFDeriv_zero] using he 0 A hA z p hp
  change ‖iteratedFDeriv ℝ k (fun q => ∫ z, G z q) p‖ ≤ _
  rw [(hdG k p hp).2]
  exact (norm_integral_le_of_norm_le (hK.norm.const_mul A)
    (Eventually.of_forall fun z => he k A hA z p hp)).trans_eq (integral_const_mul A _)

private theorem rescale_mem {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Ioo (-τ) τ) (x : Point) :
    (t / τ, x) ∈ tube :=
  ⟨⟨(lt_div_iff₀ hτ).mpr (by simpa using ht.1), (div_lt_one hτ).mpr ht.2⟩, mem_univ _⟩

/-- The defining Bochner integral is genuine at every physical space-time point. -/
theorem conv_integrable {τ t : ℝ} (hK : Integrable K) (hf : Rapid f) (hτ : 0 < τ)
    (hP : Smooth P) (ht : t ∈ Ioo (-τ) τ) (x : Point) :
    Integrable (fun z => pull P f τ t (x - z) • K z) :=
  (smooth_convolution_tube hK (hf.1.comp_contDiffOn (hP.2.1 _ zero_mem))
    (pull_tube_bounded hf hP)).2.1 _ (rescale_mem hτ ht x)

/-- Physical time is restored only after differentiating the normalized convolution. -/
theorem conv_smooth {τ : ℝ} (hK : Integrable K) (hf : Rapid f) (hτ : 0 < τ) (hP : Smooth P) :
    ContDiffOn ℝ ∞ (Function.uncurry (conv K (pull P f τ))) (Ioo (-τ) τ ×ˢ univ) := by
  have h := (smooth_convolution_tube hK (hf.1.comp_contDiffOn (hP.2.1 _ zero_mem))
    (pull_tube_bounded hf hP)).1
  have hL : ContDiff ℝ ∞ (fun p : Space => (p.1 / τ, p.2)) := by fun_prop
  exact h.comp hL.contDiffOn (fun p hp => rescale_mem hτ hp.1 p.2)

end LogEuler.Plane.Picard
