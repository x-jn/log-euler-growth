/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Barrier
public import LogEuler.Feed.Uniform

/-! Necessary exponentially narrow tangential changes for the same scalar levels. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

theorem crossing : Crossing single := by
  intro A hA n
  refine ⟨coefficient A n, coefficient_pos hA n,?_⟩
  intro f t θ u h ho hf X hX hp a T ha hat ht haT hcost
  by_contra! hno
  have hsub : Icc a t ⊆ Icc 0 t := Icc_subset_Icc_left ha
  have hsub' : Ioo a t ⊆ Ioo 0 t := Ioo_subset_Ioo_left ha
  have step (s : ℝ) (hs : s ∈ Ioo a t) (G : ℝ) (hg : 1 ≤ G)
      (hw : Probe (θ s) (X s) (exp G)) :
      coordRate (X s) (u s (X s)) ≤ cost * A * G * depth (X s) := by
    have hi := Ioo_subset_Icc_self (hsub' hs)
    exact depth_rate (h.2.2.2.2.2 s hi).2.1 (h.rapid_at hi) (h.parity unique_single ho hi).1
      hA ((h.bound_iff hi (zero_le_one.trans hA)).mpr hf) hg hw (hp s hi).1 (hp s hi).2
  apply hcost.not_ge
  apply scalar_cross (D := fun s => coordRate (X s) (u s (X s))) hA hat ht
    ((depth_continuous hX hp).mono hsub)
  · intro s hs
    obtain ⟨hx,hy⟩ := hp s (hsub (Ioo_subset_Icc_self hs))
    exact zero_lt_one.trans_le (depth_bounds hx hy).1
  · intro s hs
    obtain ⟨hx,hy⟩ := hp s (hsub (Ioo_subset_Icc_self hs))
    exact depth_deriv hX (hsub' hs) hx hy
  · intro s hs
    obtain ⟨hx,hy⟩ := hp s (hsub (Ioo_subset_Icc_self hs))
    exact step s hs _ (depth_bounds hx hy).1 (automatic hx hy _)
  · intro s hs
    have hle : T-s ≤ coefficient A n := by linarith only [hs.1,haT]
    exact step s hs _ ((one_le_div (sub_pos.mpr (hs.2.trans_le ht))).mpr hle) (hno s hs)

end LogEuler.Plane.Feed

