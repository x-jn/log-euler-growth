/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Tail.Uniform
public import LogEuler.Tail.Convolution
public import LogEuler.Tail.Flow
public import LogEuler.Local.RapidPull
public import LogEuler.Local.Kernel

/-! Local existence from a weighted spatial kernel estimate. -/
@[expose] public section
noncomputable section
open Set Real MeasureTheory
open scoped ContDiff
namespace LogEuler.Plane
namespace Picard.Tail

theorem solve {m : ℝ → ℝ} {K : Kernel} {f : Field} {τ M T : ℝ}
    (h : Admissible K f τ M)
    (hk : Represents K m)
    (hT : 0 < T) (ht : T < τ) : ∃ θ u, Closed m f T θ u := by
  obtain ⟨P,hs,hc,he,hd⟩ := smooth_fixed h
  have hdis : ∃ B : ℝ, ∀ p ∈ tube, ‖P 0 p - p.2‖ ≤ B := ⟨1,hd 0 zero_mem⟩
  have hf := h.2.1
  have hτ := h.2.2.1
  have hsub : Icc 0 T ⊆ Ioo (-τ) τ := Icc_subset_Ioo (neg_neg_of_pos hτ) ht
  have hsub' : Icc 0 T ×ˢ (univ : Set Point) ⊆ Ioo (-τ) τ ×ˢ univ :=
    prod_mono hsub Subset.rfl
  refine ⟨pull P f τ, conv K (pull P f τ), hT, he.pull_zero,
    (pull_smooth hτ hf hs).mono hsub', (conv_smooth h hs hd).mono hsub', ?_, ?_⟩
  · intro a b
    obtain ⟨C,hC⟩ := pull_rapid hτ hf hs hdis a b
    exact ⟨C,fun t ht' => hC t (hsub ht')⟩
  · intro t ht'
    have hg := pull_rapid_at hτ hf hs hdis (hsub ht')
    exact ⟨hg.1,hk _ hg,fun x => (transport he h hc hs hd t (hsub ht') x).hasDerivWithinAt⟩

variable {K : Kernel} {m : ℝ → ℝ} {M A : ℝ} {f : Field}

theorem KernelBound.mono (h : KernelBound K A) (hle : A ≤ M) : KernelBound K M :=
  ⟨h.1,fun R hR x => ⟨(h.2 R hR x).1,
    (h.2 R hR x).2.trans (mul_le_mul_of_nonneg_right hle (zero_le_one.trans hR))⟩⟩

theorem FieldBound.mono (h : FieldBound f A) (hle : A ≤ M) : FieldBound f M :=
  ⟨fun x => (h.1 x).trans (mul_le_mul_of_nonneg_right hle (weight_pos x).le),
   fun x => (h.2 x).trans (mul_le_mul_of_nonneg_right hle (weight_pos x).le)⟩

theorem bound_exists (hf : Rapid f) : ∃ A : ℝ, 1 ≤ A ∧ FieldBound f A := by
  obtain ⟨B,hB⟩ := hf.2 4 0
  obtain ⟨C,hC⟩ := hf.2 4 1
  let A := max 1 (max B C)
  have hba : B ≤ A := (le_max_left B C).trans (le_max_right _ _)
  have hca : C ≤ A := (le_max_right B C).trans (le_max_right _ _)
  refine ⟨A,le_max_left _ _,fun x => ?_,fun x => ?_⟩
  · rw [weight_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hB x).trans hba
  · rw [weight_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    simpa only [norm_iteratedFDeriv_one] using (hC x).trans hca

theorem exist_weighted (hk : KernelBound K A) (hr : Represents K m)
    (hM : 1 ≤ M) (hle : A ≤ M) (hf : Rapid f) (hb : FieldBound f M) :
    ∃ θ u, Closed m f (1 / (16384*M^2)) θ u := by
  have hp := zero_lt_one.trans_le hM
  have h : Admissible K f (1/(8192*M^2)) M := by
    refine ⟨hk.mono hle,hf,by positivity,hM,hb,?_⟩
    field_simp
    norm_num
  exact solve h hr (by positivity) (one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul_of_pos_right (by norm_num) (by positivity)))

end Picard.Tail
end LogEuler.Plane
