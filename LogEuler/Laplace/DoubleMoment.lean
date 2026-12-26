/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Laplace.Core
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace LogEuler.Plane

/-! The Mellin weight is in the squared frequency variable. We split at
one so that the exact order at zero and the logarithmic loss at infinity
are estimated separately. -/

private def momentDensity (p s q : ℝ) : ℝ :=
  q ^ ((1 - s) - 1) * (doublePower p (√q) / q)

variable {p s q : ℝ}

private theorem density_eq (p s : ℝ) (hq : 0 < q) :
    momentDensity p s q = q ^ (-s - 1) * (log (1 + log (1 + q))) ^ p := by
  rw [momentDensity, doublePower, single, sq_sqrt hq.le, show 1 - s - 1 = -s by ring,
    rpow_sub_one hq.ne']
  ring

private theorem density_nonneg (p s : ℝ) (hq : 0 < q) : 0 ≤ momentDensity p s q := by
  have hl := log_nonneg (show 1 ≤ 1 + q by linarith)
  have hl' := log_nonneg (show 1 ≤ 1 + log (1 + q) by linarith)
  rw [density_eq p s hq]
  exact mul_nonneg (rpow_nonneg hq.le _) (rpow_nonneg hl' _)

private theorem density_near (hp : 0 < p) (s : ℝ) (hq : 0 < q) :
    momentDensity p s q ≤ q ^ (p - s - 1) := by
  have hl := log_nonneg (show 1 ≤ 1 + q by linarith)
  have hl' := log_nonneg (show 1 ≤ 1 + log (1 + q) by linarith)
  have hle : log (1 + log (1 + q)) ≤ q := by
    linarith [log_le_sub_one_of_pos (show 0 < 1 + q by positivity),
      log_le_sub_one_of_pos (show 0 < 1 + log (1 + q) by positivity)]
  rw [density_eq p s hq, show p - s - 1 = (-s - 1) + p by ring, rpow_add hq]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow hl' hle hp.le) (rpow_nonneg hq.le _)

private theorem log_inverse_nonneg (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    0 ≤ log (1 / s) :=
  log_nonneg ((le_div_iff₀ hs).mpr (by linarith))

private theorem sublinear_power (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 ≤ q) :
    q ^ p ≤ 1 + q := by
  rcases le_total q 1 with h | h
  · exact (rpow_le_one hq h hp.le).trans (le_add_of_nonneg_right hq)
  · have ht := rpow_le_rpow_of_exponent_le h hp'
    rw [rpow_one] at ht
    exact ht.trans (le_add_of_nonneg_left zero_le_one)

/-- For the tail we spend half of the Mellin decay exponent, retaining
only a logarithmic coefficient as the exponent tends to zero. -/
private theorem double_tail (hp : 0 < p) (hp' : p ≤ 1)
    (hs : 0 < s) (hs' : s ≤ 1 / 2) (hq : 1 ≤ q) :
    log (1 + log (1 + q)) ^ p ≤ (2 + log (1 / s)) * q ^ (s / 2) := by
  have hq' := zero_lt_one.trans_le hq
  have hl := log_nonneg (show 1 ≤ 1 + q by linarith)
  have hl' := log_nonneg (show 1 ≤ 1 + log (1 + q) by linarith)
  have hmul := log_le_sub_one_of_pos (show 0 < s * (1 + log (1 + q)) by positivity)
  rw [log_mul hs.ne' (by positivity)] at hmul
  have hslog : log (1 / s) = -log s := by rw [log_div one_ne_zero hs.ne', log_one, zero_sub]
  have hqlog : log (1 + q) ≤ 1 + log q := by
    have h := log_le_log (show 0 < 1 + q by positivity) (show 1 + q ≤ 2 * q by linarith)
    rw [log_mul (by norm_num) hq'.ne'] at h
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hpow := log_le_sub_one_of_pos (rpow_pos_of_pos hq' (s / 2))
  rw [log_rpow hq'] at hpow
  have hbound : 1 + log (1 + log (1 + q)) ≤
      log (1 / s) + 2 * q ^ (s / 2) := by
    linarith [mul_le_mul_of_nonneg_left hqlog hs.le]
  apply (sublinear_power hp hp' hl').trans
  apply hbound.trans
  have hn := log_inverse_nonneg hs hs'
  linarith [mul_le_mul_of_nonneg_left (one_le_rpow hq (show 0 ≤ s / 2 by positivity))
    hn]

private theorem density_far (hp : 0 < p) (hp' : p ≤ 1)
    (hs : 0 < s) (hs' : s ≤ 1 / 2) (hq : 1 < q) :
    momentDensity p s q ≤ (2 + log (1 / s)) * q ^ (-s / 2 - 1) := by
  have hq' := zero_lt_one.trans hq
  rw [density_eq p s hq', show -s / 2 - 1 = (-s - 1) + s / 2 by ring, rpow_add hq']
  exact (mul_le_mul_of_nonneg_left (double_tail hp hp' hs hs' hq.le)
    (rpow_nonneg hq'.le (-s - 1))).trans_eq (by ring)

private theorem density_comparison {S : Set ℝ} {g : ℝ → ℝ} (hS : MeasurableSet S)
    (hpos : ∀ q ∈ S, 0 < q) (hg : IntegrableOn g S)
    (h : ∀ q ∈ S, momentDensity p s q ≤ g q) :
    IntegrableOn (momentDensity p s) S ∧
    (∫ q in S, momentDensity p s q) ≤ ∫ q in S, g q := by
  have hm : Measurable (momentDensity p s) := by
    unfold momentDensity doublePower single
    fun_prop
  have hf : IntegrableOn (momentDensity p s) S := by
    apply Integrable.mono' hg hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hS] with q hq
    rw [Real.norm_of_nonneg (density_nonneg p s (hpos q hq))]
    exact h q hq
  exact ⟨hf, setIntegral_mono_on hf hg hS h⟩

private theorem near_integral (hp : 0 < p) (hsp : s < p) :
    IntegrableOn (momentDensity p s) (Ioc 0 1) ∧
    (∫ q in Ioc (0 : ℝ) 1, momentDensity p s q) ≤ 1 / (p - s) := by
  have he : -1 < p - s - 1 := by linarith
  have hg := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) he).1
  obtain ⟨hf, hi⟩ := density_comparison measurableSet_Ioc (fun _ h => h.1) hg
    (fun _ h => density_near hp s h.1)
  refine ⟨hf, hi.trans_eq ?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl he),
    sub_add_cancel, one_rpow, zero_rpow (sub_pos.mpr hsp).ne', sub_zero]

private theorem far_integral (hp : 0 < p) (hp' : p ≤ 1) (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    IntegrableOn (momentDensity p s) (Ioi 1) ∧
    (∫ q in Ioi (1 : ℝ), momentDensity p s q) ≤ (2 + log (1 / s)) * (2 / s) := by
  have he : -s / 2 - 1 < -1 := by linarith
  have hg : IntegrableOn (fun q : ℝ => (2 + log (1 / s)) * q ^ (-s / 2 - 1)) (Ioi 1) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt he zero_lt_one) _
  obtain ⟨hf, hi⟩ := density_comparison measurableSet_Ioi
    (fun _ h => zero_lt_one.trans h) hg (fun _ h => density_far hp hp' hs hs' h)
  refine ⟨hf, hi.trans_eq ?_⟩
  rw [integral_const_mul, integral_Ioi_rpow_of_lt he zero_lt_one, one_rpow, sub_add_cancel]
  ring

/-- An explicit two-endpoint bound. The first term comes from the singularity
at the origin and the second from the tail at infinity. -/
theorem doublePower_moment_explicit (hp : 0 < p) (hp1 : p ≤ 1)
    (hs : 0 < s) (hs1 : s ≤ 1 / 2) (hsp : s < p) :
    let F := fun q : ℝ => q ^ ((1 - s) - 1) * (doublePower p (√q) / q)
    IntegrableOn F (Ioi 0) ∧
      (∫ q in Ioi (0 : ℝ), F q) ≤ 1 / (p - s) + (2 + log (1 / s)) * (2 / s) := by
  obtain ⟨hl, hl'⟩ := near_integral hp hsp
  obtain ⟨hr, hr'⟩ := far_integral hp hp1 hs hs1
  have he : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    rw [Ioc_union_Ioi (le_max_right _ _), min_eq_left zero_le_one]
  change IntegrableOn (momentDensity p s) (Ioi 0) ∧
    (∫ q in Ioi (0 : ℝ), momentDensity p s q) ≤ _
  rw [← he, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hl hr]
  exact ⟨hl.union hr, add_le_add hl' hr'⟩

/-- A uniform Mellin constant for all powers between zero and one. -/
theorem doublePower_moment {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → s < p →
      let F := fun q : ℝ => q ^ ((1 - s) - 1) * (doublePower p (Real.sqrt q) / q)
      IntegrableOn F (Ioi 0) ∧
        (∫ q in Ioi (0 : ℝ), F q) ≤ C * (1 / (p - s) + (1 / s) * (1 + Real.log (1 / s))) := by
  refine ⟨4, by norm_num, fun s hs hs1 hsp => ?_⟩
  obtain ⟨hf, hi⟩ := doublePower_moment_explicit hp hp1 hs hs1 hsp
  refine ⟨hf, hi.trans ?_⟩
  have hl := log_inverse_nonneg hs hs1
  have hpos := sub_pos.mpr hsp
  rw [show (2 : ℝ) / s = 2 * (1 / s) by ring]
  linarith [show 0 < 1 / (p - s) by positivity, show 0 ≤ 1 / s * log (1 / s) by positivity]

end LogEuler.Plane
