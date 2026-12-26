/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Saddle.Core
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Jacobian

/-! Area preservation from the determinant at differentiability points. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace LogEuler.Plane.Saddle

/-- Restrict to a measurable set of differentiability points of full measure.
Only the lower bound is needed, so no image of a null set enters the proof. -/
private theorem area_le_image {F : Point → Point} {K : ℝ≥0} (hl : LipschitzWith K F)
    (hi : Function.Injective F) (hd : ∀ x, DifferentiableAt ℝ F x → (fderiv ℝ F x).det = 1)
    {E : Set Point} (he : MeasurableSet E) : volume E ≤ volume (F '' E) := by
  let _ : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  let D := E ∩ {x | DifferentiableAt ℝ F x}
  have hD : MeasurableSet D := he.inter (measurableSet_of_differentiableAt ℝ F)
  have hae : E =ᵐ[volume] D := by
    filter_upwards [hl.ae_differentiableAt] with x hx
    exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  calc
    volume E = volume D := measure_congr hae
    _ = ∫⁻ _x in D, (1 : ℝ≥0∞) := by rw [setLIntegral_const, one_mul]
    _ = ∫⁻ x in D, ENNReal.ofReal |(fderiv ℝ F x).det| := by
      refine setLIntegral_congr_fun hD (fun x hx => ?_)
      rw [hd x hx.2, abs_one, ENNReal.ofReal_one]
    _ = volume (F '' D) := lintegral_abs_det_fderiv_eq_addHaar_image volume hD
      (fun _ hx => hx.2.hasFDerivAt.hasFDerivWithinAt) hi.injOn
    _ ≤ volume (F '' E) := measure_mono (image_mono inter_subset_left)

/-- Apply the lower bound in each time direction. The reverse trajectory map
is a continuous inverse, so the first image is measurable even for unbounded
Borel sets. No global differentiability of the flow is assumed. -/
theorem area_of_det {u : Wind} {T : ℝ} {Φ : Flow} (h : Tracks u T Φ)
    (hd : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x : Point, DifferentiableAt ℝ (fun z => Φ t z s) x →
       (fderiv ℝ (fun z => Φ t z s) x).det = 1) : Area Φ T := by
  obtain ⟨L, hL, hl⟩ := h.2.2
  let F := fun t s : ℝ => fun z => Φ t z s
  have lip (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 T) :
      LipschitzWith ⟨L, zero_le_one.trans hL⟩ (F t s) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact hl t ht s hs x y
  have inv (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 T) :
      Function.LeftInverse (F s t) (F t s) :=
    fun x => (h.2.1 t ht s hs t ht x).trans (h.1 t ht x).2
  intro t ht s hs E he
  have hts := inv t ht s hs
  have hst := inv s hs t ht
  have hmeas : MeasurableSet (F t s '' E) := by
    have hpre : F t s '' E = F s t ⁻¹' E := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [mem_preimage, hts x]
        exact hx
      · exact fun hy => ⟨F s t y, hy, hst y⟩
    rw [hpre]
    exact (lip s hs t ht).continuous.measurable he
  exact le_antisymm
    ((area_le_image (lip s hs t ht) hst.injective (hd s hs t ht) hmeas).trans_eq
      (congrArg volume (hts.image_image E)))
    (area_le_image (lip t ht s hs) hts.injective (hd t ht s hs) he)

end LogEuler.Plane.Saddle
