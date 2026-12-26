/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Clock
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Osgood comparison in the integrated scale variable

All differential inequalities below are hypotheses on a real path.
Applying them to an active scalar still requires a dynamical estimate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace LogEuler

/-- Elapsed comparison time from level four. The lemmas use only levels at least four. -/
def clockTravel (m : ℝ → ℝ) (x : ℝ) : ℝ := ∫ r in (4 : ℝ)..x, (clock m r)⁻¹

section General
variable {m : ℝ → ℝ}

private theorem cont_inv_clock (hm : Continuous m) (hn : ∀ r, 0 ≤ m r) :
    ContinuousOn (fun r => (clock m r)⁻¹) (Ici 4) := by
  apply (clock_continuous hm).continuousOn.inv₀
  intro x hx
  exact (lt_of_lt_of_le zero_lt_one (clock_ge_one hn (by linarith [mem_Ici.mp hx]))).ne'

private theorem inv_clock_interval (hm : Continuous m) (hn : ∀ r, 0 ≤ m r)
    {a b : ℝ} (ha : 4 ≤ a) (hb : 4 ≤ b) :
    IntervalIntegrable (fun r => (clock m r)⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact (cont_inv_clock hm hn).mono (fun _ hx => (le_min ha hb).trans hx.1)

theorem clockTravel_hasDerivAt (hm : Continuous m) (hn : ∀ r, 0 ≤ m r)
    {x : ℝ} (hx : 4 ≤ x) : HasDerivAt (clockTravel m) (clock m x)⁻¹ x := by
  apply intervalIntegral.integral_hasDerivAt_right (inv_clock_interval hm hn le_rfl hx)
    (clock_continuous hm).measurable.inv.stronglyMeasurable.stronglyMeasurableAtFilter
  exact (clock_continuous hm).continuousAt.inv₀
    (lt_of_lt_of_le zero_lt_one (clock_ge_one hn (by linarith))).ne'

theorem clockTravel_monotoneOn (hm : Continuous m) (hn : ∀ r, 0 ≤ m r) :
    MonotoneOn (clockTravel m) (Ici 4) := by
  intro x hx y hy hxy
  unfold clockTravel
  rw [← intervalIntegral.integral_add_adjacent_intervals (inv_clock_interval hm hn le_rfl hx)
    (inv_clock_interval hm hn hx hy)]
  refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy ?_)
  intro z hz
  exact inv_nonneg.mpr (zero_le_one.trans (clock_ge_one hn (by linarith [hz.1, mem_Ici.mp hx])))

/-- A divergent reciprocal integral yields arbitrarily large travel times,
without relying on the value of a nonintegrable Bochner integral. -/
theorem clockTravel_tendsto_atTop (hm : Continuous m) (hn : ∀ r, 0 ≤ m r)
    (hd : ¬ IntegrableOn (fun r => (clock m r)⁻¹) (Ioi 4)) :
    Tendsto (clockTravel m) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  by_contra h
  apply hd
  have hi (x : ℝ) : IntegrableOn (fun r => (clock m r)⁻¹) (Ioc 4 x) :=
    (((cont_inv_clock hm hn).mono Icc_subset_Ici_self).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded B 4 hi
    (tendsto_id (x := atTop)) ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
  change (∫ r in (4 : ℝ)..x, ‖(clock m r)⁻¹‖) ≤ B
  have he : (∫ r in (4 : ℝ)..x, ‖(clock m r)⁻¹‖) = clockTravel m x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    intro y hy
    exact Real.norm_of_nonneg (inv_nonneg.mpr
      (zero_le_one.trans (clock_ge_one hn (by linarith [hy.1]))))
  rw [he]
  by_contra! hbx
  apply h
  filter_upwards [eventually_ge_atTop x] with y hy
  exact hbx.le.trans (clockTravel_monotoneOn hm hn hx (hx.trans hy) hy)

/-- Mean value identity along a continuously parametrized path.
The derivative is required only on the open time interval. -/
theorem clockTravel_mean (hm : Continuous m) (hn : ∀ r, 0 ≤ m r)
    {L V : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hc : ContinuousOn L (Icc 0 t)) (hl : ∀ s ∈ Icc 0 t, 4 ≤ L s)
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt L (V s) s) :
    ∃ c ∈ Ioo 0 t, clockTravel m (L t) - clockTravel m (L 0) = V c / clock m (L c) * t := by
  have hF : ContinuousOn (clockTravel m) (Ici 4) := fun _ hx =>
    (clockTravel_hasDerivAt hm hn hx).continuousAt.continuousWithinAt
  have hD (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (clockTravel m ∘ L) ((clock m (L s))⁻¹ * V s) s :=
    (clockTravel_hasDerivAt hm hn (hl s (Ioo_subset_Icc_self hs))).comp s (hd s hs)
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope _ _ ht (hF.comp hc hl) hD
  refine ⟨c,hc',?_⟩
  rw [sub_zero, Function.comp_apply, Function.comp_apply] at he
  rw [div_eq_mul_inv, mul_comm (V c), he, div_mul_cancel₀ _ ht.ne']

/-- Osgood upper comparison. The bound concerns every point of the half-open
time interval, so no terminal value or limit of the path is needed. -/
theorem bounded_of_clock_upper (hm : Continuous m) (hn : ∀ r, 0 ≤ m r)
    (hdiv : ¬ IntegrableOn (fun r => (clock m r)⁻¹) (Ioi 4))
    {L V : ℝ → ℝ} {T C : ℝ} (hC : 0 ≤ C)
    (hc : ContinuousOn L (Ico 0 T)) (hl : ∀ s ∈ Ico 0 T, 4 ≤ L s)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt L (V s) s)
    (hu : ∀ s ∈ Ioo 0 T, V s ≤ C * clock m (L s)) :
    ∃ K : ℝ, ∀ t ∈ Ico 0 T, L t ≤ K := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((clockTravel_tendsto_atTop hm hn hdiv).eventually
    (eventually_gt_atTop (clockTravel m (L 0) + C * T)))
  refine ⟨max K (L 0), fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with he | ht0
  · rw [← he]
    exact le_max_right _ _
  have hsub := Icc_subset_Ico_right (b := (0 : ℝ)) ht.2
  obtain ⟨s,hs,he⟩ := clockTravel_mean hm hn ht0 (hc.mono hsub)
    (fun r hr => hl r (hsub hr)) (fun r hr => hd r ⟨hr.1, hr.2.trans ht.2⟩)
  have hst : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hp : 0 < clock m (L s) :=
    zero_lt_one.trans_le (clock_ge_one hn (by linarith [hl s (hsub (Ioo_subset_Icc_self hs))]))
  have hct := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr (hu s hst)) ht0.le
  have hct' := mul_le_mul_of_nonneg_left ht.2.le hC
  apply le_max_of_le_left
  by_contra! h
  linarith [hK (L t) h.le]

/-- Under a lower differential inequality, the time spent through any closed
regular interval is charged against the remaining reciprocal integral. -/
theorem clock_tail_comparison (hm : Continuous m) (hn : ∀ r, 0 ≤ m r)
    (hi : IntegrableOn (fun r => (clock m r)⁻¹) (Ioi 4))
    {L V : ℝ → ℝ} {t c : ℝ} (ht : 0 < t)
    (hc : ContinuousOn L (Icc 0 t)) (hl : ∀ s ∈ Icc 0 t, 4 ≤ L s)
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt L (V s) s)
    (hu : ∀ s ∈ Ioo 0 t, c * clock m (L s) ≤ V s) :
    c * t + (∫ r in Ioi (L t), (clock m r)⁻¹) ≤ ∫ r in Ioi (L 0), (clock m r)⁻¹ := by
  obtain ⟨s,hs,he⟩ := clockTravel_mean hm hn ht hc hl hd
  have hp : 0 < clock m (L s) :=
    zero_lt_one.trans_le (clock_ge_one hn (by linarith [hl s (Ioo_subset_Icc_self hs)]))
  have hct := mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mpr (hu s hs)) ht.le
  unfold clockTravel at he
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hi (hl t (right_mem_Icc.mpr ht.le)),
    ← intervalIntegral.integral_Ioi_sub_Ioi hi (hl 0 (left_mem_Icc.mpr ht.le))] at he
  linarith

/-- A strictly positive lower rate and a finite reciprocal integral bound the
lifespan, conditional on the lower inequality throughout the open interval. -/
theorem lifespan_of_clock_lower (hm : Continuous m) (hn : ∀ r, 0 ≤ m r)
    (hi : IntegrableOn (fun r => (clock m r)⁻¹) (Ioi 4))
    {L V : ℝ → ℝ} {T c : ℝ} (hT : 0 < T) (hc₀ : 0 < c)
    (hc : ContinuousOn L (Ico 0 T)) (hl : ∀ s ∈ Ico 0 T, 4 ≤ L s)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt L (V s) s)
    (hu : ∀ s ∈ Ioo 0 T, c * clock m (L s) ≤ V s) :
    T ≤ (∫ r in Ioi (L 0), (clock m r)⁻¹) / c := by
  by_contra! h
  obtain ⟨t,ht,htT⟩ := exists_between (max_lt hT h)
  rcases max_lt_iff.mp ht with ⟨ht₀,hgt⟩
  have hsub := Icc_subset_Ico_right (b := (0 : ℝ)) htT
  have hcmp := clock_tail_comparison hm hn hi ht₀ (hc.mono hsub) (fun r hr => hl r (hsub hr))
    (fun r hr => hd r ⟨hr.1, hr.2.trans htT⟩) (fun r hr => hu r ⟨hr.1, hr.2.trans htT⟩)
  have htail : 0 ≤ ∫ r in Ioi (L t), (clock m r)⁻¹ := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro r hr
    exact inv_nonneg.mpr (zero_le_one.trans (clock_ge_one hn (by
      linarith [hl t ⟨ht₀.le,htT⟩, mem_Ioi.mp hr])))
  linarith [(div_lt_iff₀ hc₀).mp hgt]

/-- Signed action identity. No monotonicity is imposed on the scale path. -/
theorem clock_tail_identity (hm : Continuous m) (hn : ∀ r, 0 ≤ m r)
    (hi : IntegrableOn (fun r => (clock m r)⁻¹) (Ioi 4))
    {L V : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn L (Icc 0 t)) (hl : ∀ s ∈ Icc 0 t, 4 ≤ L s)
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt L (V s) s)
    (hv : IntervalIntegrable (fun s => V s / clock m (L s)) volume 0 t) :
    (∫ s in (0 : ℝ)..t, V s / clock m (L s)) + (∫ r in Ioi (L t), (clock m r)⁻¹) =
      ∫ r in Ioi (L 0), (clock m r)⁻¹ := by
  have hF : ContinuousOn (clockTravel m) (Ici 4) := fun _ hx =>
    (clockTravel_hasDerivAt hm hn hx).continuousAt.continuousWithinAt
  have hD (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (clockTravel m ∘ L) (V s / clock m (L s)) s := by
    rw [div_eq_mul_inv, mul_comm]
    exact (clockTravel_hasDerivAt hm hn (hl s (Ioo_subset_Icc_self hs))).comp s (hd s hs)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hF.comp hc hl) hD hv,
    Function.comp_apply, Function.comp_apply]
  unfold clockTravel
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hi (hl t (right_mem_Icc.mpr ht)),
    ← intervalIntegral.integral_Ioi_sub_Ioi hi (hl 0 (left_mem_Icc.mpr ht))]
  ring

/-- A lower estimate can lose a signed error. Only its time integral after
division by the clock enters this comparison. -/
theorem clock_tail_with_error (hm : Continuous m) (hn : ∀ r, 0 ≤ m r)
    (hi : IntegrableOn (fun r => (clock m r)⁻¹) (Ioi 4))
    {L V E : ℝ → ℝ} {t c : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn L (Icc 0 t)) (hl : ∀ s ∈ Icc 0 t, 4 ≤ L s)
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt L (V s) s)
    (hv : IntervalIntegrable (fun s => V s / clock m (L s)) volume 0 t)
    (he : IntervalIntegrable (fun s => E s / clock m (L s)) volume 0 t)
    (hu : ∀ s ∈ Ioo 0 t, c * clock m (L s) - E s ≤ V s) :
    c * t - (∫ s in (0 : ℝ)..t, E s / clock m (L s)) +
      (∫ r in Ioi (L t), (clock m r)⁻¹) ≤ ∫ r in Ioi (L 0), (clock m r)⁻¹ := by
  rw [← clock_tail_identity hm hn hi ht hc hl hd hv]
  apply add_le_add_left
  have hc' : IntervalIntegrable (fun _ => c) volume 0 t := intervalIntegrable_const
  have hcmp : (∫ s in (0 : ℝ)..t, c - E s / clock m (L s)) ≤
      ∫ s in (0 : ℝ)..t, V s / clock m (L s) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo ht (hc'.sub he) hv
    intro s hs
    have hp : 0 < clock m (L s) :=
      zero_lt_one.trans_le (clock_ge_one hn (by linarith [hl s (Ioo_subset_Icc_self hs)]))
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    exact hu s hs
  rw [intervalIntegral.integral_sub hc' he, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, mul_comm t] at hcmp
  exact hcmp

end General
/-! ## Explicit bounds for the remaining comparison time -/

theorem single_clock_tail {a : ℝ} (ha : 4 ≤ a) :
    (∫ r in Ioi a, (clock single r)⁻¹) ≤ a⁻¹ := by
  have ha' : 0 < a := by linarith
  have he : (-2 : ℝ) < -1 := by norm_num
  calc
    _ ≤ ∫ r in Ioi a, r ^ (-2 : ℝ) := by
      refine setIntegral_mono_on (integrableOn_inv_clock_single.mono_set (Ioi_subset_Ioi ha))
        (integrableOn_Ioi_rpow_of_lt he ha') measurableSet_Ioi ?_
      intro r hr
      have hr' := ha'.trans (mem_Ioi.mp hr)
      have hp : 0 < clock single r := zero_lt_one.trans_le (clock_ge_one single.nonneg hr'.le)
      rw [rpow_neg hr'.le, rpow_two, inv_le_inv₀ hp (by positivity)]
      linarith [(clock_single_bounds hr'.le).1]
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt he ha', show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]
      ring

theorem logPower_clock_tail {δ a : ℝ} (hδ : 0 < δ) (ha : 4 ≤ a) :
    (∫ r in Ioi a, (clock (logPower δ) r)⁻¹) ≤ 2 * a ^ (-δ) / δ := by
  have ha' : 0 < a := by linarith
  have he : -(1 + δ) < -1 := by linarith
  have hi := (integrableOn_inv_clock_logPower_iff hδ.le).mpr hδ
  calc
    _ ≤ ∫ r in Ioi a, 2 * r ^ (-(1 + δ)) := by
      refine setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi ha))
        (Integrable.const_mul (integrableOn_Ioi_rpow_of_lt he ha') 2) measurableSet_Ioi ?_
      intro r hr
      have hr' := ha'.trans (mem_Ioi.mp hr)
      have hp : 0 < clock (logPower δ) r :=
        zero_lt_one.trans_le (clock_ge_one (logPower.nonneg _) hr'.le)
      rw [rpow_neg hr'.le, le_mul_inv_iff₀ (rpow_pos_of_pos hr' _), mul_comm, mul_inv_le_iff₀ hp]
      linarith [(clock_logPower_bounds hδ.le (ha.trans (mem_Ioi.mp hr).le)).1]
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt he ha', show -(1 + δ) + 1 = -δ by ring]
      ring

theorem doublePower_clock_tail {γ a : ℝ} (hγ : 1 < γ) (ha : 4 ≤ a) :
    (∫ r in Ioi a, (clock (doublePower γ) r)⁻¹) ≤ 2 * (log a) ^ (1 - γ) / (γ - 1) := by
  have ha' : 0 < a := by linarith
  have hla : 0 < log a := log_pos (by linarith)
  have he : -γ < -1 := by linarith
  have hγ' : 0 ≤ γ := by linarith
  have hi := (integrableOn_inv_clock_doublePower_iff hγ').mpr hγ
  have hi' := (integrableOn_comp_log_Ioi (fun u : ℝ => u ^ (-γ)) ha').mpr
    (integrableOn_Ioi_rpow_of_lt he hla)
  calc
    _ ≤ ∫ r in Ioi a, 2 * (r⁻¹ • ((log r) ^ (-γ))) := by
      refine setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi ha))
        (Integrable.const_mul hi' 2) measurableSet_Ioi ?_
      intro r hr
      have hr' := ha'.trans (mem_Ioi.mp hr)
      have hl : 0 < log r := log_pos (by linarith [mem_Ioi.mp hr])
      have hp : 0 < clock (doublePower γ) r :=
        zero_lt_one.trans_le (clock_ge_one (doublePower.nonneg _) hr'.le)
      rw [smul_eq_mul, rpow_neg hl.le, ← mul_inv,
        le_mul_inv_iff₀ (mul_pos hr' (rpow_pos_of_pos hl _)), mul_comm, mul_inv_le_iff₀ hp]
      linarith [(clock_doublePower_bounds hγ' (ha.trans (mem_Ioi.mp hr).le)).1]
    _ = _ := by
      rw [integral_const_mul, integral_comp_log_Ioi (fun u : ℝ => u ^ (-γ)) ha',
        integral_Ioi_rpow_of_lt he hla, neg_add_eq_sub, show γ - 1 = -(1 - γ) by ring, div_neg]
      ring

/-! ## Comparisons for the exact symbols -/

/-- The growth-variable comparison at and below the double-log endpoint.
The harmless shift `exp 4` keeps the scale variable in the range of the tail tests. -/
theorem bounded_growth_doublePower {γ C T : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hC : 0 ≤ C) {Y D : ℝ → ℝ}
    (hc : ContinuousOn Y (Ico 0 T)) (hy : ∀ s ∈ Ico 0 T, 0 ≤ Y s)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt Y (D s) s)
    (hu : ∀ s ∈ Ioo 0 T,
      D s ≤ C * (exp 4 + Y s) * clock (doublePower γ) (log (exp 4 + Y s))) :
    ∃ K : ℝ, ∀ t ∈ Ico 0 T, Y t ≤ K := by
  let L := fun s => log (exp 4 + Y s)
  let V := fun s => D s / (exp 4 + Y s)
  have hp (s : ℝ) (hs : s ∈ Ico 0 T) : 0 < exp 4 + Y s :=
    add_pos_of_pos_of_nonneg (exp_pos _) (hy s hs)
  have hLc : ContinuousOn L (Ico 0 T) :=
    (continuousOn_const.add hc).log (fun s hs => (hp s hs).ne')
  have hLl (s : ℝ) (hs : s ∈ Ico 0 T) : 4 ≤ L s := by
    have h := log_le_log (exp_pos 4) (le_add_of_nonneg_right (hy s hs))
    rwa [log_exp] at h
  have hLd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt L (V s) s :=
    ((hd s hs).const_add (exp 4)).log (hp s (Ioo_subset_Ico_self hs)).ne'
  have hLu (s : ℝ) (hs : s ∈ Ioo 0 T) : V s ≤ C * clock (doublePower γ) (L s) := by
    apply (div_le_iff₀ (hp s (Ioo_subset_Ico_self hs))).mpr
    rw [mul_right_comm]
    exact hu s hs
  obtain ⟨K,hK⟩ := bounded_of_clock_upper (doublePower.continuous hγ)
    (doublePower.nonneg γ) (fun hi =>
      hγ'.not_gt ((integrableOn_inv_clock_doublePower_iff hγ).mp hi)) hC hLc hLl hLd hLu
  refine ⟨exp K - exp 4, fun t ht => ?_⟩
  have h := exp_le_exp.mpr (hK t ht)
  unfold L at h
  rw [exp_log (hp t ht)] at h
  linarith

theorem lifespan_single_of_rate {L V : ℝ → ℝ} {T c : ℝ} (hT : 0 < T) (hc₀ : 0 < c)
    (hc : ContinuousOn L (Ico 0 T)) (hl : ∀ s ∈ Ico 0 T, 4 ≤ L s)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt L (V s) s)
    (hu : ∀ s ∈ Ioo 0 T, c * clock single (L s) ≤ V s) :
    T ≤ (L 0)⁻¹ / c :=
  (lifespan_of_clock_lower single.continuous single.nonneg integrableOn_inv_clock_single
    hT hc₀ hc hl hd hu).trans
    (div_le_div_of_nonneg_right (single_clock_tail (hl 0 ⟨le_rfl,hT⟩)) hc₀.le)

theorem lifespan_logPower_of_rate {δ : ℝ} (hδ : 0 < δ)
    {L V : ℝ → ℝ} {T c : ℝ} (hT : 0 < T) (hc₀ : 0 < c)
    (hc : ContinuousOn L (Ico 0 T)) (hl : ∀ s ∈ Ico 0 T, 4 ≤ L s)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt L (V s) s)
    (hu : ∀ s ∈ Ioo 0 T, c * clock (logPower δ) (L s) ≤ V s) :
    T ≤ (2 * (L 0) ^ (-δ) / δ) / c :=
  (lifespan_of_clock_lower (logPower.continuous hδ.le) (logPower.nonneg δ)
    ((integrableOn_inv_clock_logPower_iff hδ.le).mpr hδ) hT hc₀ hc hl hd hu).trans
    (div_le_div_of_nonneg_right (logPower_clock_tail hδ (hl 0 ⟨le_rfl,hT⟩)) hc₀.le)

theorem lifespan_doublePower_of_rate {γ : ℝ} (hγ : 1 < γ)
    {L V : ℝ → ℝ} {T c : ℝ} (hT : 0 < T) (hc₀ : 0 < c)
    (hc : ContinuousOn L (Ico 0 T)) (hl : ∀ s ∈ Ico 0 T, 4 ≤ L s)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt L (V s) s)
    (hu : ∀ s ∈ Ioo 0 T, c * clock (doublePower γ) (L s) ≤ V s) :
    T ≤ (2 * (log (L 0)) ^ (1 - γ) / (γ - 1)) / c :=
  (lifespan_of_clock_lower (doublePower.continuous (zero_le_one.trans hγ.le))
    (doublePower.nonneg γ)
    ((integrableOn_inv_clock_doublePower_iff (zero_le_one.trans hγ.le)).mpr hγ)
    hT hc₀ hc hl hd hu).trans
    (div_le_div_of_nonneg_right (doublePower_clock_tail hγ (hl 0 ⟨le_rfl,hT⟩)) hc₀.le)

end LogEuler
