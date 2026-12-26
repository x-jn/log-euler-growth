/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.HeatInterpolation
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A logarithmic heat window

The two end scales are retained when integrating first in the uniform
mixture variable. Their contributions subtract exactly at the upper limit.
Only the remaining Gamma integral needs a scale-dependent exponent.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace LogEuler.Plane

/-- The minimum of the three bounds, including the heat weight. -/
def heatWindow (M R : ℝ) (p : Point) : ℝ :=
  exp (-p.2) / (p.1 * p.2) *
    min (M * √(p.1 * p.2)) (min 1 (R / √(p.1 * p.2)))

private def cutoff (x : ℝ) : ℝ := x / (1 + x)

private theorem cutoff_gap {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : 2 * y ≤ x) (hzx : z ≤ x) (hz : z ≤ 1) (hzy : z * y ≤ 1) :
    z ≤ 8 * (cutoff x - cutoff y) := by
  have hx' : 0 < 1 + x := by positivity
  have hy' : 0 < 1 + y := by positivity
  have hd : cutoff x - cutoff y = (x - y) / ((1 + x) * (1 + y)) := by
    unfold cutoff
    field_simp
    ring
  rw [hd, ← mul_div_assoc, le_div_iff₀ (mul_pos hx' hy')]
  linarith [mul_le_mul_of_nonneg_right hz hx.le, mul_le_mul_of_nonneg_right hz hy.le,
    mul_le_mul_of_nonneg_right hzy hx.le]

private theorem heat_window_min {M R t : ℝ} (hM : 0 < M) (hR : 0 < R) (hMR : 1 ≤ M * R)
    (ht : 0 < t) :
    min (M * t) (min 1 (R / t)) ≤ 8 * (cutoff (M * t) - cutoff ((2 * R)⁻¹ * t)) := by
  have hQ : 2 * (2 * R)⁻¹ ≤ M := by
    rw [mul_inv_le_iff₀ (by positivity : 0 < 2 * R)]
    linarith
  apply cutoff_gap (mul_pos hM ht) (by positivity)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hQ ht.le
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · calc
      _ ≤ (R / t) * ((2 * R)⁻¹ * t) := mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
      _ = 1 / 2 := by field_simp
      _ ≤ _ := by norm_num

private def edge (Q b a : ℝ) : ℝ := cutoff (Q * √(a * b)) / (2 * a)

private theorem edge_integral {Q b : ℝ} (hQ : 0 < Q) (hb : 0 < b) :
    IntegrableOn (edge Q b) (Ioo 0 1) ∧
    (∫ a in Ioo (0 : ℝ) 1, edge Q b a) = log (1 + Q * √b) := by
  let F (a : ℝ) := log (1 + Q * √(a * b))
  have hc : ContinuousOn F (Icc 0 1) := by
    unfold F
    apply ContinuousOn.log (by fun_prop)
    intro a _
    positivity
  have hd (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (edge Q b a) a := by
    have ha' := ha.1
    have hab := mul_pos ha' hb
    have hs := sqrt_pos_of_pos hab
    have ht : 0 < 1 + Q * √(a * b) := by positivity
    have h := (((((hasDerivAt_id' a).mul_const b).sqrt hab.ne').const_mul Q).const_add 1).log ht.ne'
    apply h.congr_deriv
    unfold edge cutoff
    field_simp
    rw [sq_sqrt (by positivity)]
  have hn (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) : 0 ≤ edge Q b a := by
    have ha' := ha.1
    unfold edge cutoff
    positivity
  have hi : IntegrableOn (edge Q b) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_deriv_of_nonneg hc hd hn).mono_set Ioo_subset_Ioc_self
  refine ⟨hi, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi)]
  simp [F]

theorem heatWindow_integrable {M R : ℝ} (hM : 0 < M) (hR : 0 < R) :
    IntegrableOn (heatWindow M R) mixDomain := by
  have hm : Measurable (heatWindow M R) := by unfold heatWindow; fun_prop
  refine (mix_norm_integrable.integrable.const_mul (M / 2)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
  have ht : 0 < p.1 * p.2 := mul_pos hp.1.1 hp.2
  have hs := sqrt_pos_of_pos ht
  have hn : 0 ≤ heatWindow M R p := by unfold heatWindow; positivity
  rw [Real.norm_of_nonneg hn]
  unfold heatWindow
  calc
    _ ≤ exp (-p.2) / (p.1 * p.2) * (M * √(p.1 * p.2)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ = exp (-p.2) * M * (√(p.1 * p.2) / (p.1 * p.2)) := by ring
    _ = _ := by
      have he : √(p.1 * p.2) / (p.1 * p.2) = 1 / √(p.1 * p.2) := by
        rw [div_eq_div_iff ht.ne' hs.ne', mul_self_sqrt ht.le, one_mul]
      rw [he]
      ring

/-- Integration in the first coordinate retains the difference of the two logs. -/
theorem heatWindow_slice {M R b : ℝ} (hM : 0 < M) (hR : 0 < R) (hMR : 1 ≤ M * R)
    (hb : 0 < b) :
    IntegrableOn (fun a => heatWindow M R (a,b)) (Ioo 0 1) ∧
    (∫ a in Ioo (0 : ℝ) 1, heatWindow M R (a,b)) ≤
      (16 * exp (-b) / b) * (log (1 + M * √b) - log (1 + (2 * R)⁻¹ * √b)) := by
  let Q := (2 * R)⁻¹
  let K := 16 * exp (-b) / b
  have hm := edge_integral hM hb
  have hq := edge_integral (show 0 < Q by unfold Q; positivity) hb
  have hi : IntegrableOn (fun a => K * (edge M b a - edge Q b a)) (Ioo 0 1) :=
    (hm.1.integrable.sub hq.1.integrable).const_mul K
  have hle (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) :
      heatWindow M R (a,b) ≤ K * (edge M b a - edge Q b a) := by
    have ha' := ha.1
    have ht := mul_pos ha' hb
    unfold heatWindow
    dsimp only
    refine (mul_le_mul_of_nonneg_left (heat_window_min hM hR hMR (sqrt_pos_of_pos ht))
      (by positivity : 0 ≤ exp (-b) / (a * b))).trans_eq ?_
    unfold K edge Q
    ring
  have hf : IntegrableOn (fun a => heatWindow M R (a,b)) (Ioo 0 1) := by
    have hm' : Measurable (fun a => heatWindow M R (a,b)) := by unfold heatWindow; fun_prop
    refine hi.integrable.mono' hm'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    have ha' := ha.1
    have hn : 0 ≤ heatWindow M R (a,b) := by unfold heatWindow; dsimp only; positivity
    rw [Real.norm_of_nonneg hn]
    exact hle a ha
  refine ⟨hf, (setIntegral_mono_on hf hi measurableSet_Ioo hle).trans_eq ?_⟩
  rw [integral_const_mul, integral_sub hm.1 hq.1, hm.2, hq.2]

private theorem heatWindow_logs {M R t s : ℝ} (hM : 0 < M) (hR : 0 < R)
    (hMR : 1 ≤ M * R) (ht : 0 < t) (hs : 0 < s) (hs' : 2 * s ≤ 1) :
    log (1 + M * t) - log (1 + (2 * R)⁻¹ * t) ≤ (1 + log (M * R)) * (M * t) ^ (2 * s) := by
  have hP : 1 ≤ 1 + log (M * R) := le_add_of_nonneg_right (log_nonneg hMR)
  have hx := mul_pos hM ht
  rcases le_total (M * t) 1 with h | h
  · have hl : 0 ≤ log (1 + (2 * R)⁻¹ * t) := log_nonneg (le_add_of_nonneg_right (by positivity))
    have hpow := rpow_le_rpow_of_exponent_ge hx h hs'
    rw [rpow_one] at hpow
    calc
      _ ≤ M * t := by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + M * t)]
      _ ≤ _ := hpow.trans (le_mul_of_one_le_left (rpow_nonneg hx.le _) hP)
  · have he : 1 + M * t ≤ 2 * (M * R) * (1 + (2 * R)⁻¹ * t) := by
      calc
        _ ≤ 2 * (M * R) + M * t := by linarith
        _ = _ := by field_simp
    have hl := log_le_log (by positivity) he
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity)] at hl
    calc
      _ ≤ 1 + log (M * R) := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans hP)
        (one_le_rpow h (by positivity))

private theorem heatWindow_slice_bound {M R b s : ℝ} (hM : 0 < M) (hR : 0 < R)
    (hMR : 1 ≤ M * R) (hb : 0 < b) (hs : 0 < s) (hs' : 2 * s ≤ 1)
    (hpow : M ^ (2 * s) ≤ exp 1) :
    (∫ a in Ioo (0 : ℝ) 1, heatWindow M R (a,b)) ≤
      16 * exp 1 * (1 + log (M * R)) * (exp (-b) * b ^ (s - 1)) := by
  have hP := log_nonneg hMR
  have hid : (M * √b) ^ (2 * s) = M ^ (2 * s) * b ^ s := by
    rw [mul_rpow hM.le (sqrt_nonneg _), sqrt_eq_rpow, ← rpow_mul hb.le,
      show (1 : ℝ) / 2 * (2 * s) = s by ring]
  have hlog := heatWindow_logs hM hR hMR (sqrt_pos_of_pos hb) hs hs'
  rw [hid] at hlog
  refine (heatWindow_slice hM hR hMR hb).2.trans ?_
  rw [rpow_sub_one hb.ne']
  calc
    _ ≤ (16 * exp (-b) / b) * ((1 + log (M * R)) * (exp 1 * b ^ s)) :=
      mul_le_mul_of_nonneg_left (hlog.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow (rpow_nonneg hb.le _)) (by positivity))) (by positivity)
    _ = _ := by ring

/-- The logarithmic bound holds even when the clipping radius exceeds one. -/
theorem heat_window_bound {M R : ℝ} (hM : 1 ≤ M) (hR : 0 < R) (hMR : 1 ≤ M * R) :
    (∫ p in mixDomain, heatWindow M R p) ≤ 32 * exp 1 * (1 + log M) * (1 + log (M * R)) := by
  have hM' := zero_lt_one.trans_le hM
  let s := (2 + 2 * log M)⁻¹
  have hl := log_nonneg hM
  have hp : 0 < 2 + 2 * log M := by linarith
  have hs : 0 < s := inv_pos.mpr hp
  have hs' : 2 * s ≤ 1 := by
    unfold s
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    linarith
  have hpow : M ^ (2 * s) ≤ exp 1 := by
    rw [rpow_def_of_pos hM', exp_le_exp]
    unfold s
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hp]
    linarith
  have hg : Gamma s ≤ 2 * (1 + log M) := by
    calc
      Gamma s = (Gamma s / s) * s := (div_mul_cancel₀ _ hs.ne').symm
      _ ≤ (1 / s ^ 2) * s :=
        mul_le_mul_of_nonneg_right (heat_gamma_bound hs (by linarith)) hs.le
      _ = s⁻¹ := by field_simp
      _ = 2 * (1 + log M) := by rw [show s⁻¹ = 2 + 2 * log M by unfold s; rw [inv_inv]]; ring
  have hi := heatWindow_integrable hM' hR
  rw [IntegrableOn, mixDomain, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hi
  rw [mixDomain, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, integral_prod_symm _ hi]
  have hP := log_nonneg hMR
  have hF : IntegrableOn (fun b => ∫ a in Ioo (0 : ℝ) 1, heatWindow M R (a,b)) (Ioi 0) :=
    hi.integral_prod_right
  have hG : IntegrableOn (fun b => 16 * exp 1 * (1 + log (M * R)) *
      (exp (-b) * b ^ (s - 1))) (Ioi (0 : ℝ)) :=
    (GammaIntegral_convergent hs).integrable.const_mul _
  refine (setIntegral_mono_on hF hG measurableSet_Ioi
    (fun _ hb => heatWindow_slice_bound hM' hR hMR hb hs hs' hpow)).trans ?_
  rw [integral_const_mul, ← Gamma_eq_integral hs]
  refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 16 * exp 1 * (1 + log (M * R)))).trans_eq ?_
  ring

theorem heat_window : ∃ C : ℝ, 1 ≤ C ∧ ∀ M R : ℝ, 1 ≤ M → 0 < R → R ≤ 1 → 1 ≤ M * R →
    let W := fun p : Point => exp (-p.2) / (p.1 * p.2) *
      min (M * √(p.1 * p.2)) (min 1 (R / √(p.1 * p.2)))
    IntegrableOn W mixDomain ∧ (∫ p in mixDomain, W p) ≤
      C * (1 + log M) * (1 + log (M * R)) := by
  refine ⟨32 * exp 1, by linarith [one_le_exp (zero_le_one : (0 : ℝ) ≤ 1)], ?_⟩
  intro M R hM hR _ hMR
  exact ⟨heatWindow_integrable (zero_lt_one.trans_le hM) hR, heat_window_bound hM hR hMR⟩

/-! ## A matching lower bound for the scalar integral -/

private theorem log_interval_lower {S : Set ℝ} {a b K : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hS : MeasurableSet S) (hs : Ioo a b ⊆ S)
    (hi : IntegrableOn f S) (hn : ∀ x ∈ S, 0 ≤ f x)
    (hl : ∀ x ∈ Ioo a b, K * x⁻¹ ≤ f x) :
    K * log (b / a) ≤ ∫ x in S, f x := by
  have hu : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo a b) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    apply intervalIntegral.intervalIntegrable_inv _ continuousOn_id
    rw [uIcc_of_le hab]
    exact fun x hx => (ha.trans_le hx.1).ne'
  calc
    _ = ∫ x in Ioo a b, K * x⁻¹ := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]
    _ ≤ ∫ x in Ioo a b, f x :=
      setIntegral_mono_on (hu.integrable.const_mul _) (hi.mono_set hs) measurableSet_Ioo hl
    _ ≤ _ := by
      refine setIntegral_mono_set hi ?_ (ae_of_all _ (fun _ hx => hs hx))
      filter_upwards [ae_restrict_mem hS] with x hx
      exact hn x hx

private theorem heatWindow_nonneg {M R a b : ℝ} (hM : 0 < M) (hR : 0 < R)
    (ha : 0 < a) (hb : 0 < b) : 0 ≤ heatWindow M R (a,b) := by
  unfold heatWindow
  dsimp only
  positivity

private theorem heatWindow_inner_min {M R a b : ℝ} (hM : 0 < M) (hR : 0 < R)
    (hMR : 1 ≤ M * R) (hb : 0 < b)
    (ha : a ∈ Ioo (1 / (4 * M ^ 2 * b)) (R / (M * b))) :
    (1 : ℝ) / 2 ≤ min (M * √(a * b)) (min 1 (R / √(a * b))) := by
  have ha' := (show 0 < 1 / (4 * M ^ 2 * b) by positivity).trans ha.1
  have h₁ := (div_lt_iff₀ (by positivity : 0 < 4 * M ^ 2 * b)).mp ha.1
  have h₂ := (lt_div_iff₀ (mul_pos hM hb)).mp ha.2
  have ht := mul_pos ha' hb
  apply le_min
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt ht.le]
    linarith
  · refine le_min (by norm_num) ?_
    have hu : a * b ≤ R ^ 2 := by
      apply (mul_le_mul_iff_right₀ hM).mp
      linarith [mul_le_mul_of_nonneg_right hMR hR.le]
    have hs := sqrt_le_iff.mpr ⟨hR.le, hu⟩
    rw [le_div_iff₀ (sqrt_pos_of_pos ht)]
    linarith [sqrt_nonneg (a * b)]

private theorem heatWindow_slice_lower {M R b : ℝ} (hM : 0 < M) (hR : 0 < R)
    (hR' : R ≤ 1) (hMR : 1 ≤ M * R) (hb : b ∈ Ioo (1 / M) (exp 1)) :
    (exp (-(exp 1)) / 2 * (1 + log (M * R))) * b⁻¹ ≤
      ∫ a in Ioo (0 : ℝ) 1, heatWindow M R (a,b) := by
  have hb' := (one_div_pos.mpr hM).trans hb.1
  let l := 1 / (4 * M ^ 2 * b)
  let u := R / (M * b)
  have hl : 0 < l := by unfold l; positivity
  have he : u / l = 4 * (M * R) := by unfold u l; field_simp
  have hlu : l ≤ u := (one_le_div hl).mp (by rw [he]; linarith)
  have hu : u ≤ 1 := by
    rw [show u = R / (M * b) by rfl, div_le_iff₀ (mul_pos hM hb')]
    linarith [(div_lt_iff₀ hM).mp hb.1]
  have hsub := Ioo_subset_Ioo hl.le hu
  have hlog : 1 + log (M * R) ≤ log (u / l) := by
    rw [he, log_mul (by norm_num : (4 : ℝ) ≠ 0) (mul_pos hM hR).ne']
    apply add_le_add_left
    have h := log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by positivity)
    rw [log_inv] at h
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num at h ⊢
    linarith
  calc
    _ = (exp (-(exp 1)) / (2 * b)) * (1 + log (M * R)) := by ring
    _ ≤ (exp (-(exp 1)) / (2 * b)) * log (u / l) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ _ := by
      refine log_interval_lower hl hlu measurableSet_Ioo hsub
        (heatWindow_slice hM hR hMR hb').1
        (fun _ ha => heatWindow_nonneg hM hR ha.1 hb') ?_
      intro a ha
      have ha' := hl.trans ha.1
      have hf := heatWindow_inner_min hM hR hMR hb' ha
      exact (show exp (-(exp 1)) / (2 * b) * a⁻¹ = exp (-(exp 1)) / (a * b) * (1 / 2)
        by ring).trans_le (mul_le_mul
          (div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hb.2.le)) (by positivity))
          hf (by norm_num) (by positivity))

/-- The power of each logarithm is optimal for the scalar window integral.
This concerns the envelope of the heat contributions, without sign information. -/
theorem heat_window_lower {M R : ℝ} (hM : 1 ≤ M) (hR : 0 < R)
    (hR' : R ≤ 1) (hMR : 1 ≤ M * R) :
    exp (-(exp 1)) / 2 * (1 + log M) * (1 + log (M * R)) ≤
      ∫ p in mixDomain, heatWindow M R p := by
  have hM' := zero_lt_one.trans_le hM
  have hi := heatWindow_integrable hM' hR
  rw [IntegrableOn, mixDomain, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hi
  rw [mixDomain, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, integral_prod_symm _ hi]
  have hF : IntegrableOn (fun b => ∫ a in Ioo (0 : ℝ) 1, heatWindow M R (a,b)) (Ioi 0) :=
    hi.integral_prod_right
  have h0 := one_div_pos.mpr hM'
  have h1 : 1 / M ≤ exp 1 :=
    (one_div_le_one_div_of_le zero_lt_one hM).trans (by simp)
  have he : log (exp 1 / (1 / M)) = 1 + log M := by
    rw [one_div, div_inv_eq_mul, log_mul (exp_pos _).ne' hM'.ne', log_exp]
  rw [mul_right_comm, ← he]
  refine log_interval_lower h0 h1 measurableSet_Ioi
    (fun _ hb => h0.trans hb.1) hF ?_ (fun _ hb => heatWindow_slice_lower hM' hR hR' hMR hb)
  exact fun _ hb => setIntegral_nonneg measurableSet_Ioo
    (fun _ ha => heatWindow_nonneg hM' hR ha.1 hb)

end LogEuler.Plane
