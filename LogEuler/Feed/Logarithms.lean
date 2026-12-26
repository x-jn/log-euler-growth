/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Compare

/-! Controlling the logarithmic slope with an additive offset. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

/-- A constant determined by the initial datum works on every smooth slab. -/
def Expense (m : ℝ → ℝ) : Prop :=
  ∀ f, Rapid f → OddOdd f → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {T : ℝ} {θ : History} {u : ℝ → Point → Point}, Closed m f T θ u →
    ∀ G : ℝ → ℝ, ContinuousOn G (Icc 0 T) → (∀ s ∈ Icc 0 T, 1 ≤ G s) →
    (∀ s ∈ Icc 0 T, Relative (θ s) (exp (G s))) →
      level 1 (θ T) ≤ C * exp (C * (∫ s in (0:ℝ)..T, G s))

variable {T A H : ℝ} {f : Field} {u : ℝ → Point → Point} {θ : History} {G : ℝ → ℝ}

theorem basic_level (hf : Rapid f) (x : Point) :
    ‖fderiv ℝ f x‖ ≤ exp (level 1 f - 1) := by
  simpa only [one_mul] using (hf.le_slope x).trans (level_slope one_pos f)

theorem shifted_bound (h : Closed single f T θ u) (hA : 0 ≤ A)
    (hH : 0 < H) (hc : ContinuousOn G (Icc 0 T)) (hg : ∀ s ∈ Icc 0 T, 1 ≤ G s)
    (hu : ∀ t ∈ Ioo 0 T, ∀ x y,
      ‖u t x - u t y‖ ≤ H * G t * (A + level 1 (θ t)) * ‖x-y‖) :
    level 1 (θ T) ≤ (A + level 1 f) * exp (H * (∫ s in (0:ℝ)..T, G s)) := by
  let D := fun s => H * G s * (A + level 1 (θ s))
  have hD : ContinuousOn D (Icc 0 T) := by
    have hl : ContinuousOn (fun s => level 1 (θ s)) (Icc 0 T) := by
      simp only [level,div_one]
      have hm : ContinuousOn (fun s => max 1 (slope (θ s))) (Icc 0 T) := by
        have := h.continuous_slope
        fun_prop
      exact continuousOn_const.add (hm.log
        (fun _ _ => (zero_lt_one.trans_le (le_max_left _ _)).ne'))
    exact (continuousOn_const.mul hc).mul (continuousOn_const.add hl)
  obtain ⟨hw,hw'⟩ := primitive hD
  let W (r : ℝ) := A + level 1 f + ∫ s in (0:ℝ)..r, D s
  have hW : ContinuousOn W (Icc 0 T) := continuousOn_const.add hw
  have hW' (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt W (D s) s := (hw' s hs).const_add _
  have hu' (r : ℝ) (hr : r ∈ Icc 0 T) : A + level 1 (θ r) ≤ W r := by
    have hn : 0 ≤ ∫ s in (0:ℝ)..r, D s := by
      apply intervalIntegral.integral_nonneg hr.1
      intro s hs
      have := zero_lt_one.trans_le (hg s ⟨hs.1,hs.2.trans hr.2⟩)
      have := level_pos 1 (θ s)
      unfold D
      positivity
    have hf : Rapid f := by simpa only [h.2.1] using h.rapid_at ⟨le_rfl,h.1.le⟩
    have hm := slope_le (h.gradient_growth_integral (exp_pos _).le hD (basic_level hf) hu r hr)
    rw [← exp_add] at hm
    have hlog : log (max 1 (slope (θ r))) ≤ level 1 f - 1 + ∫ s in (0:ℝ)..r, D s :=
      (log_le_iff_le_exp (by positivity)).mpr
        (max_le (one_le_exp_iff.mpr (by linarith only [hn, level_ge 1 f])) hm)
    simp only [W,level,div_one] at hlog ⊢
    linarith only [hlog]
  have ht : T ∈ Icc (0:ℝ) T := ⟨h.1.le,le_rfl⟩
  have hlim := growth (C := H) hc hW hW' (fun s hs => mul_le_mul_of_nonneg_left
    (hu' s (Ioo_subset_Icc_self hs)) (mul_nonneg hH.le
      (zero_le_one.trans (hg s (Ioo_subset_Icc_self hs))))) ht
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _), show W 0 = A + level 1 f by simp [W],
    mul_comm (exp _)] at hlim
  exact (le_add_of_nonneg_left hA).trans ((hu' T ht).trans hlim)

end LogEuler.Plane.Feed

