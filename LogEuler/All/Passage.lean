/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Growth

/-! The time of the first passage to any prescribed power of the initial slope. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace LogEuler.Plane

/-- A uniform lower bound for every classical passage, and a sequence
realizing the corresponding scale for the first equality. -/
def Passage (m P : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : ℝ, 1 < a →
    (∀ {f T θ u}, UnitDatum f → exp 1 < slope f → Closed m f T θ u →
      slope f ^ a ≤ slope (θ T) →
      c * ((a-1) * log (slope f)) ≤ T * P (log (slope f)) * P (1+a)) ∧
    ∀ B : ℝ, ∃ f T θ u, UnitDatum f ∧ max B (exp 1) < slope f ∧ Closed m f T θ u ∧
      T * P (log (slope f)) ≤ C * ((a-1) * log (slope f)) ∧
      slope (θ T) = slope f ^ a ∧ ∀ t ∈ Ico 0 T, slope (θ t) < slope f ^ a

variable {m P : ℝ → ℝ}

private theorem power_lt {M a : ℝ} (hM : exp 1 < M) (ha : 1 < a) : M < M^a := by
  have hm : 1 < M := (one_lt_exp_iff.mpr zero_lt_one).trans hM
  simpa only [rpow_one] using rpow_lt_rpow_of_exponent_lt hm ha

private theorem LipEstimate.crossing_lower (he : LipEstimate m P)
    (hp : ∀ l : ℝ, 1 ≤ l → 0 < P l)
    (hu : ∀ a l : ℝ, 1 < a → 1 ≤ l → P (1+a*l) ≤ P l * P (1+a)) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 1 < a →
      ∀ {f T θ u}, UnitDatum f → exp 1 < slope f → Closed m f T θ u →
        slope f ^ a ≤ slope (θ T) →
        c * ((a-1) * log (slope f)) ≤ T * P (log (slope f)) * P (1+a) := by
  obtain ⟨K,hK,hk⟩ := he
  refine ⟨K⁻¹, by positivity, ?_⟩
  intro a ha f T θ u hf hM h he
  obtain ⟨t,ht,htm,hprev⟩ := h.first_slope (power_lt hM ha) he
  let l := log (slope f)
  have hA := hf.2.2.2.2.2.1
  have hm := (exp_pos _).trans hM
  have hl := ((lt_log_iff_exp_lt hm).mpr hM).le
  have h1 : 1 < slope f := (one_lt_exp_iff.mpr zero_lt_one).trans hM
  have h2 := h1.trans (power_lt hM ha)
  have hq := zero_lt_one.trans ha
  have hl' := zero_lt_one.trans_le hl
  have H := h.restrict ht.1 ht.2
  have hp' := hp (1+a*l) (le_add_of_nonneg_right (mul_nonneg hq.le hl'.le))
  have hb (r : ℝ) (hr : r ∈ Icc 0 t) :
      ∀ x y, ‖u r x - u r y‖ ≤ K * P (1+a*l) * ‖x-y‖ := by
    have htop : slope (θ r) ≤ slope f ^ a := by
      rcases hr.2.eq_or_lt with rfl | hr'
      · exact htm.le
      · exact (hprev _ ⟨hr.1,hr'⟩).le
    have hw := hk (H.2.2.2.2.2 r hr).2.1 (H.rapid_at hr) 1 (slope f ^ a) zero_lt_one h2.le
      ((H.bound_iff hr zero_le_one).mpr hA) (fun x => by
        rw [one_mul]; exact ((H.rapid_at hr).le_slope x).trans htop)
    simpa only [mul_one,log_rpow hm] using hw
  have hqt := ht.1
  have hgr : slope f ^ a ≤ slope f * exp (K * P (1+a*l) * t) := by
    rw [← htm]
    exact slope_le (H.gradient_growth hm.le (by positivity) hf.1.le_slope hb _ ⟨ht.1.le,le_rfl⟩)
  have hg := log_le_log (rpow_pos_of_pos hm a) hgr
  rw [log_rpow hm, log_mul hm.ne' (exp_pos _).ne', log_exp] at hg
  change a*l ≤ l + K*P (1+a*l)*t at hg
  calc
    _ ≤ K⁻¹ * (K * P (1+a*l) * t) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change (a-1)*l ≤ _
      linarith
    _ = t * P (1+a*l) := by field_simp
    _ ≤ T * (P l * P (1+a)) :=
      mul_le_mul ht.2 (hu a l ha hl) hp'.le h.1.le
    _ = _ := (mul_assoc _ _ _).symm

private theorem Amplifies.crossing_upper (hg : Amplifies m P)
    (hp : ∀ l : ℝ, 1 ≤ l → 0 < P l)
    (hu : Tendsto (fun l => P l / l) atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 < a → ∀ B : ℝ, ∃ f T θ u, UnitDatum f ∧
      max B (exp 1) < slope f ∧ Closed m f T θ u ∧
      T * P (log (slope f)) ≤ C * ((a-1) * log (slope f)) ∧
      slope (θ T) = slope f ^ a ∧ ∀ t ∈ Ico 0 T, slope (θ t) < slope f ^ a := by
  obtain ⟨c,C,τ,hc,hC,hτ,hw⟩ := hg
  refine ⟨2/c,by positivity,fun a ha B => ?_⟩
  have hC' := zero_lt_one.trans_le hC
  have ha' : 0 < a - 1 := sub_pos.mpr ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually (eventually_ge_atTop (2*(a-1)/(c*τ))))
  obtain ⟨f,hf,hM,hg⟩ := hw (max B (exp (max N (log C / (a-1)))))
  simp only [max_lt_iff] at hM
  have hm := (exp_pos _).trans hM.2
  let l := log (slope f)
  have hl : 1 < l := (lt_log_iff_exp_lt hm).mpr hM.2
  have hl' := zero_lt_one.trans hl
  have hlm : max N (log C / (a-1)) < l := (lt_log_iff_exp_lt hm).mpr hM.1.2
  have hP := hp l hl.le
  let T := 2*(a-1)*l/(c*P l)
  have hT : T ∈ Ioc 0 τ := by
    have hn := hN l ((le_max_left _ _).trans hlm.le)
    change 2*(a-1)/(c*τ) ≤ P l / l at hn
    rw [div_le_div_iff₀ (by positivity) hl'] at hn
    exact ⟨by unfold T; positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have hgoal : slope f ^ a ≤ slope f / C * exp (c * P l * T) := by
    have hlog : log C ≤ l * (a-1) := (div_le_iff₀ ha').mp ((le_max_right _ _).trans hlm.le)
    have heq : c*P l*T = 2*(a-1)*l := by unfold T; field_simp
    rw [← log_le_log_iff (rpow_pos_of_pos hm a) (by positivity), log_rpow hm,
      log_mul (div_pos hm hC').ne' (exp_pos _).ne', log_exp, log_div hm.ne' hC'.ne', heq]
    change a*l ≤ l - log C + 2*(a-1)*l
    linarith
  obtain ⟨S,hS,θ,u,h,hs⟩ := ((hg _ hT).lower hgoal).positive (power_lt hM.2 ha)
  obtain ⟨r,hr,heq,hprev⟩ := h.first_slope (power_lt hM.2 ha) hs
  refine ⟨f,r,θ,u,hf,max_lt hM.1.1 hM.2,h.restrict hr.1 hr.2,?_,heq,hprev⟩
  refine (mul_le_mul_of_nonneg_right (hr.2.trans hS.2) hP.le).trans_eq ?_
  change T * P l = 2/c*((a-1)*l)
  unfold T
  field_simp

theorem LipEstimate.passage (he : LipEstimate m P) (hg : Amplifies m P)
    (hp : ∀ l : ℝ, 1 ≤ l → 0 < P l)
    (hcmp : ∀ a l : ℝ, 1 < a → 1 ≤ l → P (1+a*l) ≤ P l * P (1+a))
    (hlim : Tendsto (fun l => P l / l) atTop atTop) : Passage m P := by
  obtain ⟨c,hc,hlo⟩ := he.crossing_lower hp hcmp
  obtain ⟨C,hC,hhi⟩ := hg.crossing_upper hp hlim
  exact ⟨c,C,hc,hC,fun a ha => ⟨hlo a ha,hhi a ha⟩⟩

theorem logPower_passage {p : ℝ} (hp : 0 < p) :
    Passage (logPower p) (logScale p) := by
  refine (logPower_estimate hp).passage (logPower_amplifies hp) ?_ ?_ ?_
  · intro l hl
    exact rpow_pos_of_pos (zero_lt_one.trans_le hl) _
  · intro a l ha hl
    have ha' := zero_lt_one.trans ha
    have hl' := zero_lt_one.trans_le hl
    unfold logScale
    rw [← mul_rpow hl'.le (by positivity)]
    exact rpow_le_rpow (by positivity) (by linarith) (by positivity)
  · refine (tendsto_rpow_atTop hp).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
    rw [logScale, rpow_add hl, rpow_one, mul_div_cancel_left₀ _ hl.ne']

theorem doublePower_passage {p : ℝ} (hp : 0 < p) :
    Passage (doublePower p) (Higher.doubleLevel p) := by
  refine (doublePower_estimate hp).passage (doublePower_amplifies hp) ?_ ?_ ?_
  · intro l hl
    have h := log_nonneg hl
    have hl' := zero_lt_one.trans_le hl
    unfold Higher.doubleLevel
    positivity
  · intro a l ha hl
    have ha' := zero_lt_one.trans ha
    have hl' := zero_lt_one.trans_le hl
    have h1 : 1+a*l ≤ l*(1+a) := by linarith
    have h2 : 0 ≤ log l := log_nonneg hl
    have h3 : 0 ≤ log (1+a) := log_nonneg (by linarith)
    have h4 : 0 ≤ log (1+a*l) := log_nonneg (le_add_of_nonneg_right (by positivity))
    have h5 := log_le_log (by positivity) h1
    rw [log_mul hl'.ne' (by positivity)] at h5
    unfold Higher.doubleLevel
    rw [mul_mul_mul_comm l, ← mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul h1 (rpow_le_rpow (by positivity)
      (by linarith [mul_nonneg h2 h3]) hp.le) (by positivity) (by positivity)
  · have hh : Tendsto (fun l => 1+log l) atTop atTop :=
      tendsto_atTop_mono (fun l => le_add_of_nonneg_left zero_le_one) tendsto_log_atTop
    refine ((tendsto_rpow_atTop hp).comp hh).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
    rw [Higher.doubleLevel, mul_div_cancel_left₀ _ hl.ne']
    rfl

end LogEuler.Plane
