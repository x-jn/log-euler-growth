/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Laplace.Core

/-! Mellin moments of the exact logarithmic multiplier in squared frequency. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Real Filter
namespace LogEuler.Plane

namespace LogMoment

variable {p s q : ℝ}

private def integrand (p s q : ℝ) : ℝ :=
  q ^ ((1-s)-1) * (logPower p (Real.sqrt q) / q)

private theorem compare_on {D : Set ℝ} {G : ℝ → ℝ} (hD : MeasurableSet D)
    (hG : IntegrableOn G D) (hb : ∀ q ∈ D, ‖integrand p s q‖ ≤ G q) :
    IntegrableOn (integrand p s) D ∧
      (∫ q in D, integrand p s q) ≤ ∫ q in D, G q := by
  have hm : Measurable (integrand p s) := by
    unfold integrand logPower single
    fun_prop
  have hae : ∀ᵐ q ∂volume.restrict D, ‖integrand p s q‖ ≤ G q :=
    (ae_restrict_mem hD).mono hb
  exact ⟨Integrable.mono' hG hm.aestronglyMeasurable hae,
    (Real.le_norm_self _).trans (norm_integral_le_of_norm_le hG hae)⟩

private theorem point_bound (s : ℝ) (hq : 0 < q) {c a : ℝ}
    (h : log (1+q) ^ p ≤ c * q ^ a) :
    ‖integrand p s q‖ ≤ c * q ^ (a-s-1) := by
  have hlog : 0 ≤ log (1+q) := log_nonneg (by linarith)
  unfold integrand logPower single
  rw [sq_sqrt hq.le, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ q ^ ((1-s)-1) * (c * q ^ a / q) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hq.le) (by positivity)
    _ = c * (q ^ ((1-s)-1) * q ^ a / q) := by ring
    _ = _ := by
      rw [← rpow_add hq, ← rpow_sub_one hq.ne', show (1-s)-1+a-1 = a-s-1 by ring]

private theorem low (hp : 0 < p) (hsp : s < p) :
    IntegrableOn (integrand p s) (Ioc 0 1) ∧
      (∫ q in Ioc (0:ℝ) 1, integrand p s q) ≤ 1 / (p-s) := by
  have hpow : -1 < p-s-1 := by linarith
  have hi : IntegrableOn (fun q : ℝ => q ^ (p-s-1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hpow)
  have hb (q : ℝ) (hq : q ∈ Ioc (0:ℝ) 1) : ‖integrand p s q‖ ≤ q ^ (p-s-1) := by
    have hle : log (1+q) ≤ q := by
      linarith [log_le_sub_one_of_pos (show 0 < 1+q by linarith [hq.1])]
    have ht := rpow_le_rpow (log_nonneg (show 1 ≤ 1+q by linarith [hq.1])) hle hp.le
    simpa only [one_mul] using point_bound s hq.1 (c := 1) (a := p) (by rwa [one_mul])
  obtain ⟨hint, hbnd⟩ := compare_on measurableSet_Ioc hi hb
  refine ⟨hint, hbnd.trans_eq ?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hpow),
    sub_add_cancel, one_rpow, zero_rpow (sub_pos.mpr hsp).ne', sub_zero]

/-- Keeping the negative constant in the tangent bound for the logarithm
absorbs the shift by one in the exact multiplier. -/
private theorem log_bound (hq : 1 < q) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    log (1+q) ≤ (1/ε) * q ^ ε := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlo : log (1+q) ≤ 1 + log q := by
    calc
      _ ≤ log (2*q) := log_le_log (by positivity) (by linarith)
      _ = log 2 + log q := log_mul (by norm_num) hq0.ne'
      _ ≤ _ := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hx := log_le_sub_one_of_pos (rpow_pos_of_pos hq0 ε)
  rw [log_rpow hq0] at hx
  rw [one_div, inv_mul_eq_div, le_div_iff₀ he]
  linarith [mul_le_mul_of_nonneg_left hlo he.le]

private theorem high (hs : 0 < s) (hsp : s < p) :
    IntegrableOn (integrand p s) (Ioi 1) ∧
      (∫ q in Ioi (1:ℝ), integrand p s q) ≤ ((1+p)/s) ^ (1+p) := by
  have hp := hs.trans hsp
  let ε := s / (1+p)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have heq : ε * p - s = -ε := by unfold ε; field_simp; ring
  have hexp : -ε-1 < -1 := by linarith
  have hi : IntegrableOn (fun q : ℝ => (1/ε)^p * q^(-ε-1)) (Ioi 1) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one) _
  have hb (q : ℝ) (hq : q ∈ Ioi (1:ℝ)) :
      ‖integrand p s q‖ ≤ (1/ε)^p * q^(-ε-1) := by
    have hq0 : 0 < q := zero_lt_one.trans hq
    have ht := rpow_le_rpow (log_nonneg (show 1 ≤ 1+q by linarith))
      (log_bound hq he he') hp.le
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hq0.le] at ht
    simpa only [heq] using point_bound s hq0 ht
  obtain ⟨hint, hbnd⟩ := compare_on measurableSet_Ioi hi hb
  refine ⟨hint, hbnd.trans_eq ?_⟩
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one, sub_add_cancel, one_rpow,
    neg_div_neg_eq, show (1+p)/s = 1/ε by unfold ε; field_simp,
    rpow_add (by positivity : 0 < 1/ε), rpow_one, mul_comm]

end LogMoment

/-- A quantitative estimate for all positive logarithmic powers, on the
full range of positive parameters below the power. -/
theorem logPower_moment_estimate {p s : ℝ} (hs : 0 < s) (hsp : s < p) :
    let F := fun q : ℝ => q ^ ((1-s)-1) * (logPower p (Real.sqrt q) / q)
    IntegrableOn F (Ioi 0) ∧
      (∫ q in Ioi (0:ℝ), F q) ≤ 1/(p-s) + ((1+p)/s)^(1+p) := by
  obtain ⟨hil, hl⟩ := LogMoment.low (hs.trans hsp) hsp
  obtain ⟨hih, hh⟩ := LogMoment.high hs hsp
  dsimp only
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  refine ⟨hil.union hih, ?_⟩
  exact (setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hil hih).trans_le
    (add_le_add hl hh)

/-- The bound is uniform in the exponent for logarithmic powers up to one. -/
theorem logPower_moment {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1/2 → s < p →
      let F := fun q : ℝ => q ^ ((1-s)-1) * (logPower p (Real.sqrt q) / q)
      IntegrableOn F (Ioi 0) ∧
        (∫ q in Ioi (0:ℝ), F q) ≤ C * (1 / (p-s) + (1/s)^(1+p)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro s hs _ hsp
  obtain ⟨hi, hb⟩ := logPower_moment_estimate hs hsp
  refine ⟨hi, hb.trans ?_⟩
  have hC : (1+p)^(1+p) ≤ 4 := by
    calc
      _ ≤ (2:ℝ)^(1+p) := rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ ≤ (2:ℝ)^(2:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  rw [show (1+p)/s = (1+p) * (1/s) by ring,
    mul_rpow (by positivity) (by positivity), mul_add]
  exact add_le_add (le_mul_of_one_le_left (one_div_pos.mpr (sub_pos.mpr hsp)).le (by norm_num))
    (mul_le_mul_of_nonneg_right hC (by positivity))

end LogEuler.Plane

