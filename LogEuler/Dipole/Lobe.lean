/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Dipole.Basic
public import LogEuler.Saddle.Tracks
import LogEuler.Symmetry
import LogEuler.SingleVelocity

/-! Reflection, transport and separation of the positive lobe of a vortex pair. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace LogEuler.Plane.Dipole
open Saddle

variable {T t A : ℝ} {f : Field} {θ : History} {u : Wind} {Φ : Flow}

theorem pair_odd (f : Field) (x y : ℝ) : pair f (x,-y) = - pair f (x,y) := by
  simp [pair, refl, mirror, neg_sub]

private theorem pair_parity (h : Closed single (pair f) T θ u) (ht : t ∈ Icc 0 T) :
    reflected false (θ t) = θ t ∧
      (fun z => axisFlip false (u t (axisFlip false z))) = u t := by
  have he : reflected false (pair f) = pair f := by
    funext z
    change -pair f (z.1,-z.2) = pair f z
    rw [pair_odd, neg_neg]
  have hr := h.reflect false
  rw [he] at hr
  exact unique_single (pair f) T _ _ θ u hr h t ht

theorem axis_zero (h : Closed single (pair f) T θ u) (ht : t ∈ Icc 0 T) (x : ℝ) :
    (u t (x,0)).2 = 0 := by
  have hv := congrArg Prod.snd (congrFun (pair_parity h ht).2 (x,0))
  simp only [axisFlip_second, neg_zero] at hv
  linarith

theorem lobe_eq (h : Closed single (pair f) T θ u) (ht : t ∈ Icc 0 T) :
    θ t = pair (upper (θ t)) := by
  funext z
  have he : -θ t (mirror z) = θ t z := congrFun (pair_parity h ht).1 z
  change θ t z = max (θ t z) 0 - max (θ t (mirror z)) 0
  rw [neg_eq_iff_eq_neg.mp he]
  rcases le_total 0 (θ t z) with hz | hz
  · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), sub_zero]
  · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz), zero_sub, neg_neg]

theorem upper_track (h : Closed single (pair f) T θ u) (hf : Tracks u T Φ)
    (ht : t ∈ Icc 0 T) (z : Point) : upper (θ t) (Φ 0 z t) = upper (θ 0) z := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, h.1.le⟩
  have hw := h.conserved (hf.1 0 h0 z).1 ht
  rw [(hf.1 0 h0 z).2, ← h.2.1] at hw
  simp only [upper, hw]

/-- On a closed slab a gap of width r persists with width at least r/K,
where K bounds the inverse flow. In the gap the positive part is smooth. -/
theorem upper_cap (h : Closed single (pair f) T θ u) (hf : Tracks u T Φ)
    {L : ℝ} (hL : 0 ≤ L) (hs : Separates u T L) (hp : Pool A f) (ht : t ∈ Icc 0 T) :
    Cap A (upper (θ t)) ∧ ∃ r : ℝ, 0 < r ∧ ∀ z : Point, z.2 ≤ r → upper (θ t) z = 0 := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, h.1.le⟩
  have hback (z : Point) : upper (θ t) z = f (Φ t z 0) := by
    have he := h.conserved (hf.1 t ht z).1 ht
    rw [(hf.1 t ht z).2] at he
    exact (congrArg (fun r : ℝ => max r 0) he).trans (congrFun hp.pair_upper _)
  obtain ⟨r, hr, hg⟩ := hp.above
  obtain ⟨K, hK, hk⟩ := hf.2.2
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have haxis : ∀ s ∈ Icc 0 T, ∀ x, (u s (x,0)).2 = 0 := fun _ hs' => axis_zero h hs'
  have hgap (z : Point) (hz : z.2 ≤ r/K) : upper (θ t) z = 0 := by
    rw [hback]
    apply hg
    by_contra! hbad
    have hi : 0 < (Φ t z 0).2 := hr.trans hbad
    have hpos : 0 < z.2 := by
      by_contra! hn
      have hc := ((hf.1 t ht z).1.1.snd).mono (Icc_subset_Icc_right ht.2)
      obtain ⟨s, hs', hs0⟩ := intermediate_value_Icc' ht.1 hc
        (show (0:ℝ) ∈ Icc (Φ t z t).2 (Φ t z 0).2 from
          ⟨by rw [(hf.1 t ht z).2]; exact hn, hi.le⟩)
      have he : Φ t z s = ((Φ t z s).1,0) := Prod.ext rfl hs0
      have hsT := Icc_subset_Icc_right ht.2 hs'
      have ho := hf.2.1 t ht s hsT 0 h0 z
      rw [he] at ho
      have h1 := hf.axis hsT hL hs haxis (Φ t z s).1 0 h0
      rw [ho] at h1
      exact hi.ne' h1
    have hle := (norm_snd_le _).trans (hk t ht 0 h0 z (z.1,0))
    rw [Prod.snd_sub, hf.axis ht hL hs haxis z.1 0 h0, sub_zero,
      Real.norm_eq_abs, abs_of_pos hi] at hle
    have hdist : ‖z-(z.1,0)‖ = z.2 := by
      simp [Prod.norm_def, abs_of_pos hpos, max_eq_right hpos.le]
    rw [hdist, mul_comm] at hle
    exact hbad.not_ge (hle.trans ((le_div_iff₀ hK').mp hz))
  have hgap_pos := div_pos hr hK'
  have hd : ContDiff ℝ ∞ (upper (θ t)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    have hsnd : ContinuousAt (fun p : Point => p.2) z := continuous_snd.continuousAt
    rcases lt_or_ge 0 z.2 with hz | hz
    · apply (h.2.2.2.2.2 t ht).1.contDiffAt.congr_of_eventuallyEq
      filter_upwards [hsnd.eventually (Ioi_mem_nhds hz)] with w hw
      have hw' : 0 < w.2 := hw
      have hm := hgap (mirror w) (show -w.2 ≤ r/K from
        (neg_nonpos.mpr hw'.le).trans hgap_pos.le)
      have hh := congrFun (lobe_eq h ht) w
      change θ t w = upper (θ t) w - upper (θ t) (mirror w) at hh
      rw [hm, sub_zero] at hh
      exact hh.symm
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hsnd.eventually (Iio_mem_nhds (hz.trans_lt hgap_pos))] with w hw
      exact hgap w (show w.2 < r/K from hw).le
  have hlip : LipschitzWith ⟨K,hK'.le⟩ (fun z => Φ 0 z t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    exact hk 0 h0 t ht x y
  have hc : HasCompactSupport (upper (θ t)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hp.cpt.isCompact.image hlip.continuous) ?_
    intro z hz
    have hn : f (Φ t z 0) ≠ 0 := by rw [← hback]; exact hz
    exact ⟨Φ t z 0, subset_tsupport f hn,
      (hf.2.1 t ht 0 h0 t ht z).trans (hf.1 t ht z).2⟩
  exact ⟨⟨⟨hd,hc⟩, fun z => le_max_right _ _, fun z => (hback z).trans_le (hp.le _)⟩,
    r/K, hgap_pos, hgap⟩

end LogEuler.Plane.Dipole
