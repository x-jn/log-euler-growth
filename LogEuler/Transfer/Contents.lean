/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Restriction

/-! Quantitative content of good material on simultaneous squares. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer


private theorem most (j : ℕ) {E B : Set Point} (hE : E ⊆ square j)
    (hd : square j ⊆ E ∪ B)
    (hB : volume B ≤ ENNReal.ofReal (width j ^ 2 / 2)) :
    width j ^ 2 / 2 ≤ volume.real E := by
  have he : volume E ≠ ⊤ := ne_top_of_le_ne_top (box_finite _ _) (measure_mono hE)
  have h : volume (square j) ≤ volume E + ENNReal.ofReal (width j ^ 2 / 2) :=
    (measure_mono hd).trans ((measure_union_le E B).trans (add_le_add le_rfl hB))
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨he,ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add he ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at ht
  have hw : volume.real (square j) = width j ^ 2 := by
    rw [square,box_area (width_pos j) (width_pos j),pow_two]
  change volume.real (square j) ≤ volume.real E + width j ^ 2 / 2 at ht
  linarith

theorem selected_content {f : Field} {v : ℝ} {k r j : ℕ} {U : Set Point}
    (hf : Rapid f) (hv : 0 < v) (hj : j < r) (hU : square (k+j) ⊆ U)
    (hb : volume (U ∩ f ⁻¹' Iio v) ≤ ENNReal.ofReal (width (k+(r-1)) ^ 2 / 2)) :
    v / 2 ≤ content (selection f v k r) (k+j) := by
  let E := square (k+j) ∩ f ⁻¹' Ici v
  let B := U ∩ f ⁻¹' Iio v
  let g := selection f v k r
  have hi : Integrable g := (selection_charge hf).1
  have hE : MeasurableSet E :=
    (box_meas _ _).inter (measurableSet_Ici.preimage hf.1.continuous.measurable)
  have hn : E ⊆ square (k+j) := inter_subset_left
  have hd : square (k+j) ⊆ E ∪ B := by
    intro z hz
    rcases le_or_gt v (f z) with he | he
    · exact Or.inl ⟨hz,he⟩
    · exact Or.inr ⟨hU hz,he⟩
  have hw := width_pos (k+(r-1))
  have hm := most (k+j) hn hd (hb.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hw.le (width_anti (by omega)) 2)
      (by norm_num))))
  have hl (z : Point) (hz : z ∈ E) : v ≤ g z := by
    have hm' : z ∈ (⋃ i ∈ Finset.range r, square (k+i)) ∩ f ⁻¹' Ici v :=
      ⟨mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_range.mpr hj,hz.1⟩⟩,hz.2⟩
    unfold g selection
    rw [indicator_of_mem hm']
    exact hz.2
  have hw' := width_pos (k+j)
  unfold content
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = width (k+j) ^ 2 / 2 * v := by ring
    _ ≤ volume.real E * v := mul_le_mul_of_nonneg_right hm hv.le
    _ ≤ ∫ z in E, g z := setIntegral_ge_of_const_le hE
      (ne_top_of_le_ne_top (box_finite _ _) (measure_mono hn)) hl hi.integrableOn
    _ ≤ _ := by
      apply setIntegral_mono_set hi.integrableOn _ (ae_of_all _ hn)
      filter_upwards [ae_restrict_mem (show MeasurableSet (square (k+j)) from box_meas _ _)]
        with z hz using (selection_sign hv).square_nonneg hz

end LogEuler.Plane.Transfer
