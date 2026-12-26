/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Core
public import LogEuler.LogEstimate

/-! Scalar Grönwall comparisons for open lifespans. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

variable {G H D : ℝ → ℝ} {T C t : ℝ}

theorem primitive (hD : ContinuousOn D (Icc 0 T)) :
    ContinuousOn (fun t => ∫ s in (0:ℝ)..t, D s) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => ∫ s in (0:ℝ)..r, D s) (D t) t := by
  constructor
  · apply (intervalIntegral.continuousOn_primitive (μ := volume) (hD.integrableOn_Icc)).congr
    exact fun _ ht => intervalIntegral.integral_of_le ht.1
  · intro t ht
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1.le]
      exact hD.mono (Icc_subset_Icc_right ht.2.le)
    · exact (hD.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    · exact hD.continuousAt (Icc_mem_nhds ht.1 ht.2)

theorem growth (hG : ContinuousOn G (Icc 0 T)) (hc : ContinuousOn H (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt H (D s) s)
    (hl : ∀ s ∈ Ioo 0 T, D s ≤ C * G s * H s) (ht : t ∈ Icc 0 T) :
    exp (-C * (∫ s in (0:ℝ)..t, G s)) * H t ≤ H 0 := by
  obtain ⟨hp,hp'⟩ := primitive hG
  let W (r : ℝ) := exp (-C * ∫ s in (0:ℝ)..r, G s)
  have hw : ContinuousOn W (Icc 0 T) := (continuousOn_const.mul hp).rexp
  let Y (r : ℝ) := W r * H r
  let d (r : ℝ) := W r * (D r - C * G r * H r)
  have hd' (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt Y (d s) s := by
    apply ((((hp' s hs).const_mul (-C)).exp).mul (hd s hs)).congr_deriv
    unfold d W
    ring
  have hy := axis_weighted_comparison (a := 0) (Y := Y) (hw.mul hc) hd' (fun s hs => by
    rw [zero_mul,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (hl s hs))) ht
  rw [zero_mul, exp_zero, one_mul, show Y 0 = H 0 by simp [Y,W]] at hy
  exact hy

theorem budget_on {B S : ℝ} (h0 : ∀ r ∈ Ico 0 T, 1 ≤ G r)
    (hv : ∀ S ∈ Ioo 0 T, (∫ r in (0:ℝ)..S, G r) ≤ B) (hs : S ∈ Ioo 0 T)
    (hc : ContinuousOn G (Ico 0 T)) :
    ContinuousOn G (Icc 0 S) ∧ (∀ r ∈ Icc 0 S, 1 ≤ G r) ∧
      ∀ r ∈ Icc 0 S, (∫ v in (0:ℝ)..r, G v) ≤ B := by
  have hsub : Icc (0 : ℝ) S ⊆ Ico 0 T := fun r hr => ⟨hr.1,hr.2.trans_lt hs.2⟩
  refine ⟨hc.mono hsub, fun r hr => h0 r (hsub hr), fun r hr => ?_⟩
  rcases hr.1.eq_or_lt with h|h
  · rw [← h, intervalIntegral.integral_same]
    exact (intervalIntegral.integral_nonneg hs.1.le
      (fun t ht => zero_le_one.trans (h0 t (hsub ht)))).trans (hv S hs)
  · exact hv _ ⟨h,hr.2.trans_lt hs.2⟩

end LogEuler.Plane.Feed

