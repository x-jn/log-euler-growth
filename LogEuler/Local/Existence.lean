/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Local.Uniform
public import LogEuler.Local.Convolution
public import LogEuler.Local.Flow
public import LogEuler.Local.RapidPull
public import LogEuler.SingleVelocity
public import LogEuler.Differentiation

/-! Local existence with uniform bounds on closed subintervals. -/
@[expose] public section
noncomputable section
open Set Real MeasureTheory
open scoped ContDiff
namespace LogEuler.Plane
namespace Picard

theorem solve {m : ℝ → ℝ} {K : Kernel} {f : Field} {τ M T : ℝ}
    (h : Ready K f τ M)
    (hk : ∀ g : Field, Rapid g → Velocity m g (fun x => ∫ z, g (x-z) • K z))
    (hT : 0 < T) (ht : T < τ) : ∃ θ u, Closed m f T θ u := by
  obtain ⟨P,hs,hc,he,hd⟩ := smooth_fixed h
  have hf := h.2.1
  have hτ := h.2.2.1
  have hsub : Icc 0 T ⊆ Ioo (-τ) τ := Icc_subset_Ioo (neg_neg_of_pos hτ) ht
  have hsub' : Icc 0 T ×ˢ (univ : Set Point) ⊆ Ioo (-τ) τ ×ˢ univ :=
    prod_mono hsub Subset.rfl
  refine ⟨pull P f τ, conv K (pull P f τ), hT, he.pull_zero,
    (pull_smooth hτ hf hs).mono hsub', (conv_smooth h.1 hf hτ hs).mono hsub', ?_, ?_⟩
  · intro a b
    obtain ⟨C,hC⟩ := pull_rapid hτ hf hs hd a b
    exact ⟨C,fun t ht' => hC t (hsub ht')⟩
  · intro t ht'
    have hg := pull_rapid_at hτ hf hs hd (hsub ht')
    exact ⟨hg.1,hk _ hg,fun x => (he.transport h hc hs t (hsub ht') x).hasDerivWithinAt⟩

theorem ready_standard {K : Kernel} {M : ℝ} {f : Field} (hK : Integrable K)
    (h1 : 1 ≤ M) (hs : size K ≤ M) (hf : Rapid f)
    (h0 : ∀ x, |f x| ≤ M) (hD : ∀ x, ‖fderiv ℝ f x‖ ≤ M) :
    Ready K f (1 / (16 * M^2)) M := by
  have hM := zero_lt_one.trans_le h1
  refine ⟨hK, hf, by positivity, h1, hs, h0, ?_, ?_⟩
  · intro x y
    rw [← Real.norm_eq_abs]
    exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.1.differentiable (by simp) z) (fun z _ => hD z) (mem_univ y) (mem_univ x)
  · field_simp
    norm_num

end Picard

theorem Rapid.single_convolution {g : Field} (hg : Rapid g) :
    Velocity single g (fun x => ∫ z, g (x-z) • singleKernel z) := by
  obtain ⟨v,hv,_⟩ := hg.moments.existsUnique_velocity hg.integrable
  rw [show (fun x => ∫ z, g (x-z) • singleKernel z) = v from
    funext fun x => (hv.single_kernel hg x).symm]
  exact hv

/-- The time bound is uniform in all higher Schwartz seminorms. -/
theorem exist_single {M : ℝ} (hM : max 1 (4 * √π) ≤ M)
    {f : Field} (hf : Rapid f) (h0 : ∀ x, |f x| ≤ M) (hD : ∀ x, ‖fderiv ℝ f x‖ ≤ M) :
    ∃ θ u, Closed single f (1 / (32 * M^2)) θ u := by
  have h1 := (le_max_left _ _).trans hM
  have hm := zero_lt_one.trans_le h1
  have h := Picard.ready_standard singleKernel_integrable h1
    (singleKernel_l1.trans ((le_max_right _ _).trans hM)) hf h0 hD
  exact Picard.solve h (fun _ hg => hg.single_convolution) (by positivity)
    (one_div_lt_one_div_of_lt (by positivity)
      (mul_lt_mul_of_pos_right (by norm_num) (by positivity)))

end LogEuler.Plane
