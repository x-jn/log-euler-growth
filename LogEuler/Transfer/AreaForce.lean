/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Block

/-! Mixed heat contributions of integrable pieces. Smoothness is not required here. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

private theorem partial_slice {f : Field} (hf : Integrable f) (hs : agrees f) {j : ℕ}
    {p : Point} (hp : p ∈ band j) :
    exp (-2) / (1024 * π) / width j ^ 2 * content f j ≤ physicalSlice f (p.1*p.2) := by
  have hh := mul_pos hp.1.1.1 hp.1.2
  have hi := (slice_identity hf hh).1
  have hr := width_pos j
  let c := exp (-2) / (1024 * π)
  calc
    _ = ∫ z in square j, f z * (c / width j ^ 4) := by
      rw [integral_mul_const, content]
      unfold c
      field_simp
    _ ≤ ∫ z in square j, f z * mixedHeat (p.1 * p.2) z := by
      apply setIntegral_mono_on (hf.mul_const _).integrableOn hi.integrableOn
        (box_meas _ _)
      exact fun z hz => mul_le_mul_of_nonneg_left (mixedHeat_lower hp hz) (hs.square_nonneg hz)
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun z => (mixedHeat_signed hh z _).mpr (hs z)) hi

private theorem partial_tile {f : Field} (hf : Integrable f)
    (hmix : IntegrableOn (mixtureValue f) mixDomain) (hs : agrees f)
    {j i : ℕ} (h : i ≤ j) :
    gain * content f j ≤ ∫ p in tile j i, mixtureValue f p := by
  have hi := width_pos i
  have hj := width_pos j
  have h1 : width j ^ 2 / width i ≤ width j := by
    rw [div_le_iff₀ hi, pow_two]
    exact mul_le_mul_of_nonneg_left (width_anti h) hj.le
  have he : ∀ p ∈ tile j i, exp (-1) * (exp (-2) / (1024 * π) /
      width j ^ 2 * content f j) ≤ mixtureValue f p := by
    intro p hp
    have h2 : p.2 ≤ 1 := hp.2.2.le.trans (by linarith [width_le_half j])
    have hm := tile_sub j i hp
    exact mul_le_mul (exp_le_exp.mpr (neg_le_neg h2)) (partial_slice hf hs hm)
      (mul_nonneg (by positivity) (hs.content_nonneg j)) (exp_pos _).le
  have H := setIntegral_ge_of_const_le (box_meas _ _) (box_finite _ _) he
    (hmix.mono_set ((tile_sub j i).trans inter_subset_left))
  change volume.real (tile j i) • _ ≤ _ at H
  rw [smul_eq_mul, tile_area] at H
  refine le_trans (le_of_eq ?_) H
  simp only [gain, Nat.cast_ofNat]
  field_simp


private theorem partial_band {f : Field} (hf : Integrable f)
    (hmix : IntegrableOn (mixtureValue f) mixDomain) (hs : agrees f) (j : ℕ) :
    ((j : ℝ)+1) * (gain * content f j) ≤ ∫ p in band j, mixtureValue f p := by
  have hh : 0 ≤ᵐ[volume.restrict (band j)] mixtureValue f := by
    filter_upwards [ae_restrict_mem (band_meas j)] with p hp using hs.mixture_nonneg hp.1
  calc
    _ = ∑ _i ∈ Finset.range (j+1), gain * content f j := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rfl
    _ ≤ ∑ i ∈ Finset.range (j+1), ∫ p in tile j i, mixtureValue f p :=
      Finset.sum_le_sum fun _ hi => partial_tile hf hmix hs (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ ≤ _ := sum_integrals_le _ (fun _ => box_meas _ _) (tile_disjoint j)
      (fun i _ => tile_sub j i) (hmix.mono_set inter_subset_left) hh


theorem force {f : Field} {k r : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (hf : Integrable f) (hm : IntegrableOn (mixtureValue f) mixDomain) (hs : agrees f)
    (hc : ∀ j < r, v ≤ content f (k+j)) :
    gain * v * ((k:ℝ)+1) * r ≤ ∫ p in mixDomain, mixtureValue f p := by
  have hn : 0 ≤ᵐ[volume.restrict mixDomain] mixtureValue f := by
    filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp using hs.mixture_nonneg hp
  calc
    _ = ∑ _j ∈ Finset.range r, ((k:ℝ)+1) * (gain * v) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring
    _ ≤ ∑ j ∈ Finset.range r, (∫ p in band (k+j), mixtureValue f p) := by
      apply Finset.sum_le_sum
      intro j hj
      have hp := gain_pos
      refine le_trans ?_ (partial_band hf hm hs (k+j))
      exact mul_le_mul (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
        (mul_le_mul_of_nonneg_left (hc j (Finset.mem_range.mp hj)) hp.le)
        (by positivity) (by positivity)
    _ ≤ _ := sum_integrals_le (V := fun j => band (k+j)) r
      (fun _ => band_meas _) (fun _ _ h => band_disjoint (fun e => h (Nat.add_left_cancel e)))
      (fun _ _ => inter_subset_left) hm hn

end LogEuler.Plane.Transfer
