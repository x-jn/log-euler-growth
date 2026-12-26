/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pairing
public import LogEuler.Gaussian
public import LogEuler.Moments

/-! Signed comparison for the mixed strain of the exact log multiplier.
Convergence of the inner pairing is proved separately from integrability
of its weighted average over the heat times. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace LogEuler.Plane

def physicalSlice (f : Field) (h : ℝ) : ℝ := ∫ z, f z * mixedHeat h z

def mixtureValue (f : Field) (p : Point) : ℝ := exp (-p.2) * physicalSlice f (p.1*p.2)

theorem slice_identity {f : Field} (hf : Integrable f) {h : ℝ} (hh : 0 < h) :
    Integrable (fun z => f z * mixedHeat h z) ∧ spectralSlice f h = physicalSlice f h := by
  obtain ⟨hi, he⟩ := cosine_pairing hf (heat_freq_integrable hh)
  let c := ((2 * π)^2)⁻¹
  have hw : (fun z => f z * mixedHeat h z) = fun z =>
      c * (f z * ∫ k : Point, -(k.1 * k.2) * heatMultiplier h k * cos (dot k z)) := by
    funext z
    rw [← heat_fourier_mixed hh, mul_left_comm]
  unfold physicalSlice spectralSlice
  rw [hw, integral_const_mul, he]
  exact ⟨hi.const_mul c, rfl⟩

theorem Rapid.compression_eq {f : Field} (hf : Rapid f) :
    IntegrableOn (mixtureValue f) mixDomain ∧
      compression f = ∫ p in mixDomain, mixtureValue f p := by
  obtain ⟨hi, he⟩ := spectral_mixture hf.integrable hf.moments
  have h : (fun p : Point => exp (-p.2) * spectralSlice f (p.1*p.2)) =ᵐ[volume.restrict mixDomain]
      mixtureValue f := by
    filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
    exact congrArg (exp (-p.2) * ·) (slice_identity hf.integrable (mul_pos hp.1.1 hp.2)).2
  exact ⟨hi.integrable.congr h, he.trans (integral_congr_ae h)⟩

theorem mixedHeat_signed {h : ℝ} (hh : 0 < h) (z : Point) (a : ℝ) :
    0 ≤ a * mixedHeat h z ↔ 0 ≤ z.1 * z.2 * a := by
  rw [mixedHeat, ← mul_assoc, mul_div_assoc', mul_comm a (z.1 * z.2),
    mul_nonneg_iff_of_pos_right (exp_pos _), le_div_iff₀ (by positivity), zero_mul]

theorem mixedHeat_strict {h : ℝ} (hh : 0 < h) (z : Point) (a : ℝ) :
    0 < a * mixedHeat h z ↔ 0 < z.1 * z.2 * a := by
  rw [mixedHeat, ← mul_assoc, mul_div_assoc', mul_comm a (z.1 * z.2),
    mul_pos_iff_of_pos_right (exp_pos _), div_pos_iff_of_pos_right (by positivity)]

theorem compression_mono {f g : Field} (hf : Rapid f) (hg : Rapid g)
    (hfg : ∀ z : Point, z.1 * z.2 * f z ≤ z.1 * z.2 * g z) :
    compression f ≤ compression g := by
  obtain ⟨hi, he⟩ := hf.compression_eq
  obtain ⟨hj, he'⟩ := hg.compression_eq
  rw [he, he']
  apply setIntegral_mono_on hi hj measurableSet_mixDomain
  intro p hp
  have hh := mul_pos hp.1.1 hp.2
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply integral_mono (slice_identity hf.integrable hh).1 (slice_identity hg.integrable hh).1
  intro z
  have hd := sub_nonneg.mpr (hfg z)
  rw [← mul_sub] at hd
  simpa only [sub_mul, sub_nonneg] using (mixedHeat_signed hh z (g z - f z)).mpr hd

theorem compression_pos {f : Field} (hf : Rapid f)
    (hsgn : ∀ z : Point, 0 ≤ z.1 * z.2 * f z)
    (hw : ∃ z : Point, 0 < z.1 * z.2 * f z) : 0 < compression f := by
  obtain ⟨hi, he⟩ := hf.compression_eq
  obtain ⟨z, hz⟩ := hw
  have hp : ∀ p ∈ mixDomain, 0 < mixtureValue f p := by
    intro p hm
    have hh := mul_pos hm.1.1 hm.2
    apply mul_pos (exp_pos _)
    have hc : Continuous (fun x => f x * mixedHeat (p.1 * p.2) x) := by
      apply hf.1.continuous.mul
      unfold mixedHeat sq
      fun_prop
    exact integral_pos_of_integrable_nonneg_ne_zero hc (slice_identity hf.integrable hh).1
      (fun x => (mixedHeat_signed hh x _).mpr (hsgn x))
      ((mixedHeat_strict hh z _).mpr hz).ne'
  have hnn : 0 ≤ᵐ[volume.restrict mixDomain] mixtureValue f := by
    filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hm using (hp p hm).le
  rw [he, integral_pos_iff_support_of_nonneg_ae hnn hi]
  have ho : IsOpen mixDomain := isOpen_Ioo.prod isOpen_Ioi
  have hm : mixDomain.Nonempty := ⟨(1 / 2, 1), by
    change (1/2:ℝ) ∈ Ioo 0 1 ∧ (1:ℝ) ∈ Ioi 0
    norm_num⟩
  rw [Measure.restrict_apply' measurableSet_mixDomain]
  apply lt_of_lt_of_le (ho.measure_pos volume hm)
  exact measure_mono (fun p h => ⟨(hp p h).ne', h⟩)

end LogEuler.Plane
