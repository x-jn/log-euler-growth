/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Symbol
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The scale integral for the exact multipliers

The reciprocal integral in this file is the one in an Osgood comparison.
Its convergence by itself makes no assertion about singularity formation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace LogEuler

/-- Integrated weight, in the variable `L = log (1 / distance)`. -/
def clock (m : ℝ → ℝ) (L : ℝ) : ℝ := 1 + ∫ s in (0 : ℝ)..L, m (exp s)

theorem clock_continuous {m : ℝ → ℝ} (hm : Continuous m) : Continuous (clock m) :=
  continuous_const.add (intervalIntegral.continuous_primitive
    (hm.comp continuous_exp).intervalIntegrable 0)

theorem clock_hasDerivAt {m : ℝ → ℝ} (hm : Continuous m) (L : ℝ) :
    HasDerivAt (clock m) (m (exp L)) L := by
  have h : Continuous (fun x => m (exp x)) := hm.comp continuous_exp
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 L)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add 1

theorem clock_ge_one {m : ℝ → ℝ} (hm : ∀ x, 0 ≤ m x) {L : ℝ} (hL : 0 ≤ L) :
    1 ≤ clock m L := by
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hL (fun s _ => hm (exp s)))

theorem single.continuous : Continuous single :=
  (continuous_const.add (continuous_id.pow 2)).log (by intro x; change 1 + x ^ 2 ≠ (0 : ℝ); positivity)

theorem single.nonneg (x : ℝ) : 0 ≤ single x :=
  log_nonneg (le_add_of_nonneg_right (sq_nonneg x))

theorem logPower.continuous {δ : ℝ} (hδ : 0 ≤ δ) : Continuous (logPower δ) :=
  single.continuous.rpow_const fun _ => Or.inr hδ

theorem doublePower.continuous {γ : ℝ} (hγ : 0 ≤ γ) : Continuous (doublePower γ) := by
  have h : Continuous (fun x => log (1 + single x)) :=
    (continuous_const.add single.continuous).log (fun x => by
      change 1 + single x ≠ 0
      linarith [single.nonneg x])
  exact h.rpow_const fun _ => Or.inr hγ

theorem logPower.nonneg (δ r : ℝ) : 0 ≤ logPower δ r :=
  rpow_nonneg (single.nonneg r) _

theorem doublePower.nonneg (γ r : ℝ) : 0 ≤ doublePower γ r :=
  rpow_nonneg (log_nonneg (le_add_of_nonneg_right (single.nonneg r))) _

/-- Explicit error at high frequency, also valid for negative log radius. -/
theorem clock_single_density_bounds (s : ℝ) :
    2 * s ≤ single (exp s) ∧ single (exp s) ≤ 2 * s + exp (-2 * s) := by
  have he : exp (2 * s) = exp s ^ 2 := by rw [two_mul, exp_add, sq]
  have hid : single (exp s) = 2 * s + log (1 + exp (-2 * s)) := by
    unfold single
    rw [← he, show 1 + exp (2 * s) = exp (2 * s) * (1 + exp (-2 * s)) by
      rw [mul_add, mul_one, ← exp_add, show 2 * s + -2 * s = 0 by ring, exp_zero, add_comm]]
    rw [log_mul (by positivity) (by positivity), log_exp]
  rw [hid]
  exact ⟨le_add_of_nonneg_right (log_nonneg (by linarith [exp_pos (-2 * s)])),
    add_le_add le_rfl (by
      linarith [log_le_sub_one_of_pos (show 0 < 1 + exp (-2 * s) by positivity)])⟩

/-- Uniform additive control for the single logarithm. -/
theorem clock_single_bounds {L : ℝ} (hL : 0 ≤ L) :
    1 + L ^ 2 ≤ clock single L ∧
    clock single L ≤ 1 + L ^ 2 + (1 - exp (-2 * L)) / 2 := by
  have hi := (single.continuous.comp continuous_exp).intervalIntegrable (μ := volume) 0 L
  have hlin : Continuous (fun s : ℝ => 2 * s) := continuous_const.mul continuous_id
  have hex : Continuous (fun s : ℝ => exp (-2 * s)) :=
    continuous_exp.comp (continuous_const.mul continuous_id)
  have i₁ : (∫ s in (0 : ℝ)..L, 2 * s) = L ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have i₂ : (∫ s in (0 : ℝ)..L, exp (-2 * s)) = (1 - exp (-2 * L)) / 2 := by
    have hder (s : ℝ) : HasDerivAt (fun x : ℝ => exp (-2 * x) / (-2)) (exp (-2 * s)) s := by
      convert (((hasDerivAt_id' s).const_mul (-2)).exp.div_const (-2)) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
      (hex.intervalIntegrable 0 L), mul_zero, exp_zero]
    ring
  unfold clock
  constructor
  · refine add_le_add le_rfl ?_
    rw [← i₁]
    exact intervalIntegral.integral_mono_on hL (hlin.intervalIntegrable 0 L) hi
      (fun s _ => (clock_single_density_bounds s).1)
  · rw [add_assoc]
    refine add_le_add le_rfl ?_
    rw [← i₁, ← i₂, ← intervalIntegral.integral_add
      (hlin.intervalIntegrable 0 L) (hex.intervalIntegrable 0 L)]
    exact intervalIntegral.integral_mono_on hL hi ((hlin.add hex).intervalIntegrable 0 L)
      (fun s _ => (clock_single_density_bounds s).2)

private theorem half_scale_bounds {m : ℝ → ℝ} {L a C : ℝ}
    (hL : 1 ≤ L) (ha : 1 ≤ a) (hm : Continuous m) (hn : ∀ r, 0 ≤ m r)
    (hl : ∀ s ∈ Icc (L / 2) L, a ≤ m (exp s))
    (hu : ∀ s ∈ Icc 0 L, m (exp s) ≤ C * a) :
    L * a / 2 ≤ clock m L ∧ clock m L ≤ (1 + C) * (L * a) := by
  have h0 : 0 ≤ L := by linarith
  have hi : ∀ x y : ℝ, IntervalIntegrable (fun s => m (exp s)) volume x y :=
    (hm.comp continuous_exp).intervalIntegrable
  have hfront : 0 ≤ ∫ s in (0 : ℝ)..(L / 2), m (exp s) :=
    intervalIntegral.integral_nonneg (by linarith) (fun s _ => hn _)
  have hback := intervalIntegral.integral_mono_on
    (show L / 2 ≤ L by linarith) intervalIntegrable_const (hi (L / 2) L) hl
  rw [intervalIntegral.integral_const, smul_eq_mul] at hback
  have hfull := intervalIntegral.integral_mono_on h0 (hi 0 L) intervalIntegrable_const hu
  rw [intervalIntegral.integral_const, smul_eq_mul] at hfull
  unfold clock
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (L / 2)) (hi (L / 2) L)]
    linarith
  · linarith [one_le_mul_of_one_le_of_one_le hL ha]

private theorem log_four_lower {x : ℝ} (hx : 4 ≤ x) : 1 ≤ log x := by
  have h := log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by positivity)
  rw [log_inv] at h
  have h' := log_le_log (show (0 : ℝ) < 2 ^ 2 by norm_num) (show 2 ^ 2 ≤ x by linarith)
  rw [log_pow] at h'
  norm_num at h
  norm_num at h'
  linarith

private theorem single_exp_le {s L : ℝ} (hs : s ∈ Icc 0 L) :
    single (exp s) ≤ 2 * L + 1 := by
  have hex := exp_le_one_iff.mpr (show -2 * s ≤ 0 by linarith [hs.1])
  linarith [(clock_single_density_bounds s).2, hs.2]

/-- Uniform explicit constants for all nonnegative powers of the single log. -/
theorem clock_logPower_bounds {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 4 ≤ L) :
    L ^ (1 + δ) / 2 ≤ clock (logPower δ) L ∧
    clock (logPower δ) L ≤ (1 + (3 : ℝ) ^ δ) * L ^ (1 + δ) := by
  have hL' : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  rw [rpow_add h0, rpow_one]
  apply half_scale_bounds hL' (one_le_rpow hL' hδ) (logPower.continuous hδ)
    (fun r => rpow_nonneg (single.nonneg r) _)
  · intro s hs
    exact rpow_le_rpow h0.le (by linarith [(clock_single_density_bounds s).1, hs.1]) hδ
  · intro s hs
    rw [← mul_rpow (by norm_num : (0 : ℝ) ≤ 3) h0.le]
    exact rpow_le_rpow (single.nonneg _) (by linarith [single_exp_le hs]) hδ

/-- The half-interval lower bound keeps the power of the iterated log unchanged. -/
theorem clock_doublePower_bounds {γ L : ℝ} (hγ : 0 ≤ γ) (hL : 4 ≤ L) :
    L * (log L) ^ γ / 2 ≤ clock (doublePower γ) L ∧
    clock (doublePower γ) L ≤ (1 + (2 : ℝ) ^ γ) * (L * (log L) ^ γ) := by
  have hL' : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have ha := log_four_lower hL
  have hn (r : ℝ) : 0 ≤ log (1 + single r) :=
    log_nonneg (le_add_of_nonneg_right (single.nonneg r))
  apply half_scale_bounds hL' (one_le_rpow ha hγ) (doublePower.continuous hγ)
    (fun r => rpow_nonneg (hn r) _)
  · intro s hs
    exact rpow_le_rpow (by linarith : 0 ≤ log L)
      (log_le_log h0 (by linarith [(clock_single_density_bounds s).1, hs.1])) hγ
  · intro s hs
    rw [← mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ log L)]
    apply rpow_le_rpow (hn _) _ hγ
    have he := log_le_log (show 0 < 1 + single (exp s) by linarith [single.nonneg (exp s)])
      (show 1 + single (exp s) ≤ L ^ 2 by nlinarith [single_exp_le hs])
    rw [log_pow] at he
    norm_num at he
    exact he

private theorem reciprocal_mono {f g : ℝ → ℝ} {C : ℝ}
    (hfm : Measurable f) (hfp : ∀ L : ℝ, 4 < L → 0 < f L)
    (hgp : ∀ L : ℝ, 4 < L → 0 < g L) (h : ∀ L : ℝ, 4 < L → g L ≤ C * f L)
    (hgi : IntegrableOn (fun L => (g L)⁻¹) (Ioi 4)) :
    IntegrableOn (fun L => (f L)⁻¹) (Ioi 4) := by
  refine (Integrable.const_mul hgi C).mono' hfm.inv.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  change ‖(f L)⁻¹‖ ≤ C * (g L)⁻¹
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hfp L hL)), le_mul_inv_iff₀ (hgp L hL),
    mul_comm, mul_inv_le_iff₀ (hfp L hL)]
  exact h L hL

private theorem reciprocal_iff {m f : ℝ → ℝ} {C : ℝ}
    (hm : Continuous m) (hf : Measurable f) (hp : ∀ L : ℝ, 4 < L → 0 < f L)
    (hb : ∀ L : ℝ, 4 ≤ L → f L / 2 ≤ clock m L ∧ clock m L ≤ C * f L) :
    IntegrableOn (fun L => (clock m L)⁻¹) (Ioi 4) ↔
    IntegrableOn (fun L => (f L)⁻¹) (Ioi 4) := by
  have hc (L : ℝ) (hL : 4 < L) : 0 < clock m L := by
    linarith [hp L hL, (hb L hL.le).1]
  exact ⟨reciprocal_mono hf hp hc (fun L hL => (hb L hL.le).2),
    reciprocal_mono (C := 2) (clock_continuous hm).measurable hc hp
      (fun L hL => by linarith [(hb L hL.le).1])⟩

/-- Tail test for all nonnegative powers. At exponent zero this includes Euler. -/
theorem integrableOn_inv_clock_logPower_iff {δ : ℝ} (hδ : 0 ≤ δ) :
    IntegrableOn (fun L => (clock (logPower δ) L)⁻¹) (Ioi 4) ↔ 0 < δ := by
  have hp (L : ℝ) (hL : 4 < L) : 0 < L ^ (1 + δ) :=
    rpow_pos_of_pos (by linarith) _
  have hm : Measurable (fun L : ℝ => L ^ (1 + δ)) := measurable_id.pow measurable_const
  rw [reciprocal_iff (logPower.continuous hδ) hm hp (fun _ hL => clock_logPower_bounds hδ hL)]
  have ht : IntegrableOn (fun L : ℝ => (L ^ (1 + δ))⁻¹) (Ioi 4) ↔
      IntegrableOn (fun L : ℝ => L ^ (-(1 + δ))) (Ioi 4) := by
    refine integrableOn_congr_fun (fun L hL => ?_) measurableSet_Ioi
    exact (rpow_neg (by linarith [mem_Ioi.mp hL] : 0 ≤ L) _).symm
  rw [ht, integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 4)]
  constructor <;> intro h <;> linarith

theorem integrableOn_inv_clock_single :
    IntegrableOn (fun L => (clock single L)⁻¹) (Ioi 4) := by
  have he : logPower 1 = single := by
    funext r
    exact rpow_one _
  rw [← he, integrableOn_inv_clock_logPower_iff (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

/-- Logarithmic substitution for the comparison integral on a genuine tail. -/
theorem integrableOn_inv_log_scale_iff (γ : ℝ) {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun L : ℝ => (L * (log L) ^ γ)⁻¹) (Ioi a) ↔ 1 < γ := by
  have ht : IntegrableOn (fun L : ℝ => (L * (log L) ^ γ)⁻¹) (Ioi a) ↔
      IntegrableOn (fun L : ℝ => L⁻¹ • ((log L) ^ (-γ))) (Ioi a) := by
    refine integrableOn_congr_fun (fun L hL => ?_) measurableSet_Ioi
    have h := log_nonneg (ha.trans (mem_Ioi.mp hL)).le
    simp only [smul_eq_mul, rpow_neg h, mul_inv_rev, mul_comm]
  rw [ht, integrableOn_comp_log_Ioi (fun u : ℝ => u ^ (-γ)) (by linarith : 0 < a),
    integrableOn_Ioi_rpow_iff (log_pos ha), neg_lt_neg_iff]

/-- The threshold for the reciprocal clock, including the divergent endpoint. -/
theorem integrableOn_inv_clock_doublePower_iff {γ : ℝ} (hγ : 0 ≤ γ) :
    IntegrableOn (fun L => (clock (doublePower γ) L)⁻¹) (Ioi 4) ↔ 1 < γ := by
  have hp (L : ℝ) (hL : 4 < L) : 0 < L * (log L) ^ γ :=
    mul_pos (by linarith) (rpow_pos_of_pos (log_pos (by linarith)) _)
  have hm : Measurable (fun L : ℝ => L * (log L) ^ γ) :=
    measurable_id.mul (measurable_id.log.pow measurable_const)
  exact (reciprocal_iff (doublePower.continuous hγ) hm hp
    (fun _ hL => clock_doublePower_bounds hγ hL)).trans
    (integrableOn_inv_log_scale_iff γ (by norm_num))

end LogEuler
