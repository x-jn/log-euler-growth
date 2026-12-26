/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Dipole.Basic
public import LogEuler.Saddle.Area

/-! Change of variables along the two-time flow and a single compact
set containing the scalar supports throughout a closed time slab. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace LogEuler.Plane.Dipole

open Saddle

variable {T t s : ℝ} {f : Field} {θ : History} {u : Wind} {Φ : Flow}

private theorem reverse_track (hf : Tracks u T Φ) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (z : Point) : Φ s (Φ t z s) t = z :=
  (hf.2.1 t ht s hs t ht z).trans (hf.1 t ht z).2

/-- The preimage of a measurable set is the image under the reverse flow.
This turns the area identity into a pushforward identity on planar volume. -/
theorem pull_meas (hf : Tracks u T Φ) (hv : Area Φ T)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    MeasurePreserving (fun z => Φ t z s) volume volume := by
  obtain ⟨L,hL,hl⟩ := hf.2.2
  have hlip : LipschitzWith ⟨L, zero_le_one.trans hL⟩ (fun z => Φ t z s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    exact hl t ht s hs x y
  have hm := hlip.continuous.measurable
  refine ⟨hm, Measure.ext fun E he => ?_⟩
  have heq : (fun z => Φ t z s) ⁻¹' E = (fun z => Φ s z t) '' E := by
    ext z
    constructor
    · exact fun hz => ⟨Φ t z s, hz, reverse_track hf ht hs z⟩
    · rintro ⟨x,hx,rfl⟩
      change Φ t (Φ s x t) s ∈ E
      rw [reverse_track hf hs ht]
      exact hx
  rw [Measure.map_apply hm he, heq, hv s hs t ht E he]

/-- The integral identity applies to scalar and vector observables. -/
theorem pull_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hf : Tracks u T Φ) (hv : Area Φ T)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (G : Point → E) :
    (∫ z, G (Φ t z s)) = ∫ z, G z := by
  let e : Point ≃ᵐ Point :=
    { toFun := fun z => Φ t z s
      invFun := fun z => Φ s z t
      left_inv := reverse_track hf ht hs
      right_inv := reverse_track hf hs ht
      measurable_toFun := (pull_meas hf hv ht hs).measurable
      measurable_invFun := (pull_meas hf hv hs ht).measurable }
  exact (pull_meas hf hv ht hs).integral_comp e.measurableEmbedding G

/-- Bound one reference trajectory on the slab, then use uniform dependence
on the initial labels in the compact support. -/
theorem pull_bound (h : Closed single f T θ u) (hf : Tracks u T Φ)
    (hc : HasCompactSupport f) : ∃ K : Set Point, IsCompact K ∧
      ∀ t ∈ Icc 0 T, ∀ x, θ t x ≠ 0 → x ∈ K := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,h.1.le⟩
  obtain ⟨R,hR⟩ := hc.isCompact.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.1 0 h0 0).1.1
  obtain ⟨L,hL,hl⟩ := hf.2.2
  refine ⟨Metric.closedBall 0 (L*R+C), isCompact_closedBall _ _, ?_⟩
  intro t ht x hx
  have he := h.conserved (hf.1 t ht x).1 ht
  rw [(hf.1 t ht x).2] at he
  have hn : f (Φ t x 0) ≠ 0 := he ▸ hx
  have hd := hl 0 h0 t ht (Φ t x 0) 0
  rw [reverse_track hf ht h0, sub_zero] at hd
  apply mem_closedBall_zero_iff.mpr
  calc
    ‖x‖ = ‖(x - Φ 0 0 t) + Φ 0 0 t‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - Φ 0 0 t‖ + ‖Φ 0 0 t‖ := norm_add_le _ _
    _ ≤ L*R+C := add_le_add
      (hd.trans (mul_le_mul_of_nonneg_left (hR _ (subset_tsupport f hn)) (zero_le_one.trans hL)))
      (hC _ ht)

end LogEuler.Plane.Dipole
