/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Geometry
public import LogEuler.All.Slow
public import LogEuler.AmplificationScale

/-! Passing from the block size to the actual initial gradient. -/
@[expose] public section
noncomputable section
open Real Set Filter
namespace LogEuler.Plane

/-- The datum may depend on the requested initial size, and is chosen
before the observation horizon. The record time may depend on the horizon. -/
def Amplifies (m P : ℝ → ℝ) : Prop :=
  ∃ c C τ : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < τ ∧ ∀ B : ℝ, ∃ f : Field,
    UnitDatum f ∧ max B (exp 1) < slope f ∧ ∀ T ∈ Ioc 0 τ,
      GrowthAt m f T (slope f / C * exp (c * P (log (slope f)) * T))

theorem Fine.base_tendsto : Tendsto Fine.base atTop atTop := by
  have ho : Tendsto Fine.outer atTop atTop :=
    tendsto_atTop_mono (show ∀ n : ℕ, id n ≤ Fine.outer n by
      intro n; unfold id Fine.outer; omega) tendsto_id
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp ho

theorem Fine.log_slope_bound {n : ℕ} (hn : 1 ≤ n) {M C : ℝ}
    (hC : 1 ≤ C) (hl : Fine.base n ≤ M) (hu : M ≤ C * Fine.base n) :
    log M ≤ (log C + 7) * n := by
  have hb := zero_lt_one.trans_le (Fine.base_ge n)
  have ht := log_le_log (hb.trans_le hl) hu
  rw [log_mul (zero_lt_one.trans_le hC).ne' hb.ne'] at ht
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hbase : log (Fine.base n) ≤ 7 * n := by
    unfold Fine.base Fine.outer
    rw [log_pow]
    push_cast
    nlinarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith [le_mul_of_one_le_right (log_nonneg hC) hn']

/-- A positive nondecreasing factor `Q` on `[1,∞)` compares the scale
`P(L) = L Q(L)` to the dyadic rate if it is submultiplicative there. -/
theorem BlockGrowth.amplifies_of_profile {m P : ℝ → ℝ} (h : BlockGrowth m)
    (Q : ℝ → ℝ) (hP : ∀ L, 1 ≤ L → P L = L * Q L)
    (hQ : ∀ L, 1 ≤ L → 0 < Q L)
    (hm : ∀ a b, 1 ≤ a → a ≤ b → Q a ≤ Q b)
    (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → Q (a*b) ≤ Q a * Q b)
    (hdy : ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, 1 ≤ n → d * Q n ≤ m (2^n)) :
    Amplifies m P := by
  obtain ⟨c,τ,hc,hτ,hev⟩ := h
  obtain ⟨d,hd,hdn⟩ := hdy
  obtain ⟨C,hC,hbound⟩ := fine_slope_upper
  let A := log C + 7
  have hA : 1 ≤ A := by unfold A; linarith [log_nonneg hC]
  have hA' := zero_lt_one.trans_le hA
  have hQA := hQ A hA
  refine ⟨c*d/(A*Q A),C,τ,by positivity,hC,hτ,fun B => ?_⟩
  obtain ⟨n,hn,hn',hb⟩ := (hev.and ((eventually_ge_atTop 1).and
    (Fine.base_tendsto.eventually (eventually_gt_atTop (max B (exp 1)))))).exists
  obtain ⟨J,hJ,hw⟩ := hn
  let f := finePlateau (Fine.outer n) J
  have hl : Fine.base n ≤ slope f := fine_slope_lower hJ
  have hu : slope f ≤ C * Fine.base n := hbound _ _ hJ
  have hB := hb.trans_le hl
  have hM := (zero_lt_one.trans_le (Fine.base_ge n)).trans_le hl
  have hL : 1 ≤ log (slope f) :=
    ((lt_log_iff_exp_lt hM).mpr ((le_max_right _ _).trans_lt hB)).le
  have hU : log (slope f) ≤ A * n := Fine.log_slope_bound hn' hC hl hu
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hscale : P (log (slope f)) ≤ (A * Q A) * (n * Q n) := by
    rw [hP _ hL]
    refine (mul_le_mul hU ((hm _ _ hL hU).trans (hmul _ _ hA hn1))
      (hQ _ hL).le (by positivity)).trans_eq ?_
    ring
  have he : c*d/(A*Q A) * P (log (slope f)) ≤ c * n * m (2^n) := by
    calc
      _ ≤ c*d/(A*Q A) * ((A * Q A) * (n * Q n)) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = c * n * (d * Q n) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdn n hn') (by positivity)
  have hpre : slope f / C ≤ Fine.base n :=
    (div_le_iff₀ (zero_lt_one.trans_le hC)).mpr (hu.trans_eq (mul_comm _ _))
  refine ⟨f,⟨fine_rapid _ _,fine_compact _ _,fine_support _ _,fine_odd _ _,
    fine_agrees hJ,fine_abs hJ,fine_one _ _⟩,hB,fun T ht => ?_⟩
  exact (hw T ht).lower (mul_le_mul hpre
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right he ht.1.le)) (exp_pos _).le
    (zero_le_one.trans (Fine.base_ge n)))

theorem BlockGrowth.log_amplifies {p : ℝ} (h : BlockGrowth (logPower p)) (hp : 0 < p) :
    Amplifies (logPower p) (logScale p) := by
  refine h.amplifies_of_profile (fun x => x^p) ?_ ?_ ?_ ?_ (Higher.log_slow_lower hp)
  · intro x hx
    rw [logScale, rpow_add (zero_lt_one.trans_le hx), rpow_one]
  · exact fun _ hx => rpow_pos_of_pos (zero_lt_one.trans_le hx) _
  · exact fun _ _ ha hab => rpow_le_rpow (zero_le_one.trans ha) hab hp.le
  · exact fun _ _ ha hb => (mul_rpow (zero_le_one.trans ha) (zero_le_one.trans hb)).le

theorem BlockGrowth.double_amplifies {p : ℝ} (h : BlockGrowth (doublePower p)) (hp : 0 < p) :
    Amplifies (doublePower p) (Higher.doubleLevel p) := by
  refine h.amplifies_of_profile (fun x => (1 + log x)^p) (fun _ _ => rfl) ?_ ?_ ?_
    (Higher.double_slow_lower hp)
  · exact fun _ hx => rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hx)) _
  · intro a b ha hab
    exact rpow_le_rpow (add_nonneg zero_le_one (log_nonneg ha))
      (add_le_add_right (log_le_log (zero_lt_one.trans_le ha) hab) _) hp.le
  · intro a b ha hb
    have ha' := log_nonneg ha
    have hb' := log_nonneg hb
    rw [log_mul (zero_lt_one.trans_le ha).ne' (zero_lt_one.trans_le hb).ne',
      ← mul_rpow (by positivity) (by positivity)]
    exact rpow_le_rpow (by positivity) (by linarith [mul_nonneg ha' hb']) hp.le

end LogEuler.Plane
