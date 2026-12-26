/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Higher.Core
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Mellin moments for arbitrary positive powers of the double logarithm

At large frequencies the loss of a power `q^(s/2)` is made *after* taking
the power `p` of the double logarithm. This preserves the exact exponent
of the logarithmic factor in the moment estimate.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace LogEuler.Plane.Higher

variable {p s q : ℝ}

private def density (p s q : ℝ) := q^((1-s)-1) * (doublePower p (√q) / q)

private theorem density_eq (p s : ℝ) (hq : 0 < q) :
    density p s q = q^(-s-1) * (log (1 + log (1 + q)))^p := by
  rw [density, doublePower, single, sq_sqrt hq.le, show 1-s-1 = -s by ring, rpow_sub_one hq.ne']
  ring

private theorem density_nonneg (p s : ℝ) (hq : 0 < q) : 0 ≤ density p s q := by
  have h := log_nonneg (show 1 ≤ 1 + q by linarith)
  have h' := log_nonneg (show 1 ≤ 1 + log (1+q) by linarith)
  rw [density_eq p s hq]
  exact mul_nonneg (rpow_nonneg hq.le _) (rpow_nonneg h' _)

private theorem density_bound {S : Set ℝ} {g : ℝ → ℝ} (hS : MeasurableSet S)
    (hpos : ∀ q ∈ S, 0 < q) (hg : IntegrableOn g S)
    (h : ∀ q ∈ S, density p s q ≤ g q) :
    IntegrableOn (density p s) S ∧ (∫ q in S, density p s q) ≤ ∫ q in S, g q := by
  have hm : Measurable (density p s) := by unfold density doublePower single; fun_prop
  have hf : IntegrableOn (density p s) S := by
    apply Integrable.mono' hg hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hS] with q hq
    rw [Real.norm_of_nonneg (density_nonneg p s (hpos q hq))]
    exact h q hq
  exact ⟨hf, setIntegral_mono_on hf hg hS h⟩

private theorem near_integral (hp : 0 < p) (hsp : s < p) :
    IntegrableOn (density p s) (Ioc 0 1) ∧
    (∫ q in Ioc (0:ℝ) 1, density p s q) ≤ 1 / (p-s) := by
  have he : -1 < p-s-1 := by linarith
  have hg := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) he).1
  have hnear (q : ℝ) (hq : 0 < q) : density p s q ≤ q^(p-s-1) := by
    have h := log_nonneg (show 1 ≤ 1 + q by linarith)
    have h' := log_nonneg (show 1 ≤ 1 + log (1+q) by linarith)
    have hl : log (1 + log (1 + q)) ≤ q := by
      linarith [log_le_sub_one_of_pos (show 0 < 1 + q by positivity),
        log_le_sub_one_of_pos (show 0 < 1 + log (1 + q) by positivity)]
    rw [density_eq p s hq, show p-s-1 = (-s-1)+p by ring, rpow_add hq]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow h' hl hp.le) (rpow_nonneg hq.le _)
  obtain ⟨hf, hi⟩ := density_bound measurableSet_Ioc (fun _ h => h.1) hg
    (fun q h => hnear q h.1)
  refine ⟨hf, hi.trans_eq ?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl he),
    sub_add_cancel, one_rpow, zero_rpow (sub_pos.mpr hsp).ne', sub_zero]

/-- A positive envelope for all `s > 0`, without restricting the power `p`. -/
theorem double_tail_bound (hp : 0 < p) (hs : 0 < s) (hq : 1 ≤ q) :
    log (1 + log (1 + q)) ^ p ≤ (2*p + (2*s-1-log s))^p * q^(s/2) := by
  have hq' := zero_lt_one.trans_le hq
  have hl := log_nonneg (show 1 ≤ 1 + q by linarith)
  have hl' := log_nonneg (show 1 ≤ 1 + log (1 + q) by linarith)
  have h0 : 0 ≤ 2*s-1-log s := by linarith [log_le_sub_one_of_pos hs]
  have h1 : log (1 + q) ≤ 1 + log q := by
    have h := log_le_log (show 0 < 1 + q by positivity) (show 1 + q ≤ 2 * q by linarith)
    rw [log_mul (by norm_num) hq'.ne'] at h
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have h2 := log_le_sub_one_of_pos (show 0 < s * (1 + log (1 + q)) by positivity)
  rw [log_mul hs.ne' (by positivity)] at h2
  have h3 : s * log q ≤ 2*p * (q^(s/(2*p)) - 1) := by
    have h := log_le_sub_one_of_pos (rpow_pos_of_pos hq' (s/(2*p)))
    rw [log_rpow hq'] at h
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*p))
    field_simp
  have h4 := le_mul_of_one_le_right h0 (one_le_rpow hq (by positivity : 0 ≤ s/(2*p)))
  have hb : log (1 + log (1+q)) ≤ (2*p + (2*s-1-log s)) * q^(s/(2*p)) := by
    linarith only [h2, mul_le_mul_of_nonneg_left h1 hs.le, h3, h4, hp]
  refine (rpow_le_rpow hl' hb hp.le).trans_eq ?_
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hq'.le,
    show s/(2*p)*p = s/2 by field_simp]

private theorem far_integral (hp : 0 < p) (hs : 0 < s) :
    IntegrableOn (density p s) (Ioi 1) ∧
    (∫ q in Ioi (1:ℝ), density p s q) ≤ (2*p + (2*s-1-log s))^p * (2/s) := by
  let D := (2*p + (2*s-1-log s))^p
  have he : -s/2-1 < -1 := by linarith
  have hg : IntegrableOn (fun q : ℝ => D * q^(-s/2-1)) (Ioi 1) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt he zero_lt_one) _
  have hb (q : ℝ) (hq : 1 < q) : density p s q ≤ D * q^(-s/2-1) := by
    have hq' := zero_lt_one.trans hq
    rw [density_eq p s hq', show -s/2-1 = (-s-1)+s/2 by ring, rpow_add hq']
    exact (mul_le_mul_of_nonneg_left (double_tail_bound hp hs hq.le)
      (rpow_nonneg hq'.le (-s-1))).trans_eq (by unfold D; ring)
  obtain ⟨hf, hi⟩ := density_bound measurableSet_Ioi (fun _ h => zero_lt_one.trans h) hg hb
  refine ⟨hf, hi.trans_eq ?_⟩
  rw [integral_const_mul, integral_Ioi_rpow_of_lt he zero_lt_one, one_rpow, sub_add_cancel]
  unfold D
  ring

/-- Both ends are controlled throughout the strip `0 < s < p`. -/
theorem double_explicit (hs : 0 < s) (hsp : s < p) :
    let F := fun q : ℝ => q^((1-s)-1) * (doublePower p (√q) / q)
    IntegrableOn F (Ioi 0) ∧ (∫ q in Ioi (0:ℝ), F q) ≤
      1 / (p-s) + (2*p + (2*s-1-log s))^p * (2/s) := by
  obtain ⟨hl, hl'⟩ := near_integral (hs.trans hsp) hsp
  obtain ⟨hr, hr'⟩ := far_integral (hs.trans hsp) hs
  have he : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    rw [Ioc_union_Ioi (le_max_right _ _), min_eq_left zero_le_one]
  change IntegrableOn (density p s) (Ioi 0) ∧ (∫ q in Ioi (0:ℝ), density p s q) ≤ _
  rw [← he, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hl hr]
  exact ⟨hl.union hr, add_le_add hl' hr'⟩

theorem double_half (hp : 1/2 < p) :
    IntegrableOn (fun q : ℝ => q^((1-1/2:ℝ)-1) * (doublePower p (√q) / q)) (Ioi 0) :=
  (double_explicit (by norm_num) hp).1

/-- Use `s = min p 1 / (2L)`. The constant is allowed to depend on `p`,
including through the small-frequency contribution `1/(p-s)`. -/
theorem double_moment (hp : 0 < p) :
    MomentEstimate (doublePower p) (doubleLevel p) := by
  let b := min p 1
  have hb : 0 < b := lt_min hp zero_lt_one
  have hb1 : b ≤ 1 := min_le_right _ _
  have hbp : b ≤ p := min_le_left _ _
  let a := 2/b
  have ha1 : 1 ≤ a := (le_div_iff₀ hb).mpr (by linarith)
  have ha := zero_lt_one.trans_le ha1
  let D := 2*p + log a + 1
  have hD : 1 ≤ D := le_add_of_nonneg_left (add_nonneg (by positivity) (log_nonneg ha1))
  have hD' := zero_lt_one.trans_le hD
  refine ⟨a + D^p * (2*a), by positivity, fun L hL => ?_⟩
  have hL' := zero_lt_one.trans_le hL
  have hlog := log_nonneg hL
  let s := b/(2*L)
  have hs : 0 < s := by unfold s; positivity
  have hsb : s ≤ b/2 := div_le_div_of_nonneg_left hb.le (by norm_num) (by linarith)
  have hs' : s ≤ 1/2 := by linarith
  have hsp : s < p := by linarith
  have hsl : 2*s*L ≤ 1 := by
    rw [show 2*s*L = b by unfold s; field_simp]
    exact hb1
  obtain ⟨hi,he⟩ := double_explicit hs hsp
  refine ⟨s,hs,hs',hsl,hi,he.trans ?_⟩
  have hq : 1/(p-s) ≤ a := by
    rw [show a = 1/(b/2) by unfold a; ring]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hinv : 1/s = a*L := by unfold s a; field_simp
  have hbase : 0 ≤ 2*p + (2*s-1-log s) := by linarith [log_le_sub_one_of_pos hs]
  have hlog' : -log s = log a + log L := by
    rw [← log_inv, ← one_div, hinv, log_mul ha.ne' hL'.ne']
  have hpower : (2*p + (2*s-1-log s))^p ≤ D^p * (1+log L)^p := by
    rw [← mul_rpow hD'.le (by positivity)]
    apply rpow_le_rpow hbase _ hp.le
    have hd := mul_le_mul_of_nonneg_right hD hlog
    unfold D at hd ⊢
    linarith
  have hm : 1 ≤ doubleLevel p L :=
    one_le_mul_of_one_le_of_one_le hL (one_le_rpow (le_add_of_nonneg_right hlog) hp.le)
  rw [add_mul]
  refine add_le_add (hq.trans (le_mul_of_one_le_right ha.le hm)) ?_
  refine (mul_le_mul_of_nonneg_right hpower (by positivity : 0 ≤ 2/s)).trans_eq ?_
  rw [show 2/s = 2*(a*L) by rw [← hinv]; ring, doubleLevel]
  ring

private theorem log_log_floor {L : ℝ} (hL : 0 < L) (hq : exp (exp 1 * L) ≤ q) :
    1 + log L ≤ log (1 + log (1+q)) := by
  have h1 := log_le_log (exp_pos _) (hq.trans (le_add_of_nonneg_left zero_le_one))
  rw [log_exp] at h1
  have h2 := log_le_log (mul_pos (exp_pos _) hL) (h1.trans (le_add_of_nonneg_left zero_le_one))
  rwa [log_mul (exp_pos _).ne' hL.ne', log_exp] at h2

private theorem half_le_log {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x/2 ≤ log (1+x) := by
  have h0 : 0 < 1+x := by positivity
  refine le_trans ?_ (one_sub_inv_le_log_of_pos h0)
  rw [le_sub_comm, ← one_div, div_le_iff₀ h0]
  nlinarith

private theorem near_lower (hp : 0 < p) (hq : 0 < q) (hq' : q ≤ 1) (s : ℝ) :
    q^(p-s-1) ≤ (4:ℝ)^p * density p s q := by
  have h := log_nonneg (show 1 ≤ 1+q by linarith)
  have h' := log_nonneg (show 1 ≤ 1+log (1+q) by linarith)
  have hh : log (1+q) ≤ 1 := by
    linarith [log_le_sub_one_of_pos (show 0 < 1+q by positivity)]
  have hl : q ≤ 4 * log (1 + log (1 + q)) := by
    linarith [half_le_log hq.le hq', half_le_log h hh]
  rw [show p-s-1 = (-s-1)+p by ring, rpow_add hq, density_eq p s hq, mul_left_comm,
    ← mul_rpow (by norm_num : (0:ℝ) ≤ 4) h']
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow hq.le hl hp.le) (rpow_nonneg hq.le _)

/-- Exact domain of the Mellin integral. In particular the half moment
fails at the borderline `p = 1/2`. -/
theorem double_integrable_iff (hp : 0 < p) (s : ℝ) :
    IntegrableOn (fun q : ℝ => q^((1-s)-1) * (doublePower p (√q) / q)) (Ioi 0) ↔
      0 < s ∧ s < p := by
  change IntegrableOn (density p s) (Ioi 0) ↔ _
  refine ⟨fun hi => ?_, fun h => (double_explicit h.1 h.2).1⟩
  constructor
  · have hf : IntegrableOn (fun q : ℝ => q^(-s-1)) (Ioi (exp (exp 1 * 1))) := by
      apply Integrable.mono' (hi.mono_set (Ioi_subset_Ioi (exp_pos _).le))
        (show Measurable (fun q : ℝ => q^(-s-1)) by fun_prop).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      have hq' : 0 < q := (exp_pos _).trans hq
      have hlog := log_log_floor zero_lt_one (le_of_lt hq)
      rw [log_one, add_zero] at hlog
      rw [Real.norm_of_nonneg (rpow_nonneg hq'.le _), density_eq p s hq']
      exact le_mul_of_one_le_right (rpow_nonneg hq'.le _) (one_le_rpow hlog hp.le)
    rw [integrableOn_Ioi_rpow_iff (exp_pos _)] at hf
    linarith
  · have hf : IntegrableOn (fun q : ℝ => q^(p-s-1)) (Ioo 0 1) := by
      have hu : IntegrableOn (density p s) (Ioo 0 1) := hi.mono_set (fun _ h => h.1)
      apply Integrable.mono' (Integrable.const_mul hu ((4:ℝ)^p))
        (show Measurable (fun q : ℝ => q^(p-s-1)) by fun_prop).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      rw [Real.norm_of_nonneg (rpow_nonneg hq.1.le _)]
      exact near_lower hp hq.1 hq.2.le s
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hf
    linarith

/-- Every admissible choice of the Mellin parameter incurs the same order
of growth. This is a lower bound on the positive integral, with no assertion
of a corresponding velocity lower bound. -/
theorem double_moment_lower (hp : 0 < p) {L : ℝ} (hL : 1 ≤ L) (hs : 0 < s)
    (hsl : 2*s*L ≤ 1)
    (hi : IntegrableOn (fun q : ℝ => q^((1-s)-1) * (doublePower p (√q) / q)) (Ioi 0)) :
    2 * exp (-(exp 1)/2) * doubleLevel p L ≤
      ∫ q in Ioi (0:ℝ), q^((1-s)-1) * (doublePower p (√q) / q) := by
  let Q := exp (exp 1 * L)
  have hQ : 0 < Q := exp_pos _
  have hL' := zero_lt_one.trans_le hL
  have hl := log_nonneg hL
  have he : -s-1 < -1 := by linarith
  change IntegrableOn (density p s) (Ioi 0) at hi
  have hq : Ioi Q ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi hQ.le
  have hg : IntegrableOn (fun q : ℝ => (1+log L)^p * q^(-s-1)) (Ioi Q) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt he hQ) _
  have hd : (∫ q in Ioi Q, (1+log L)^p * q^(-s-1)) ≤ ∫ q in Ioi (0:ℝ), density p s q := by
    refine le_trans (setIntegral_mono_on hg (hi.mono_set hq) measurableSet_Ioi ?_)
      (setIntegral_mono_set hi ?_ (ae_of_all _ hq))
    · intro q h
      have h' : 0 < q := hq h
      rw [density_eq p s h', mul_comm]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow (by positivity) (log_log_floor hL' (le_of_lt h)) hp.le) (rpow_nonneg h'.le _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q h using density_nonneg p s h
  have hpow : exp (-(exp 1)/2) ≤ Q^(-s) := by
    rw [rpow_def_of_pos hQ, exp_le_exp]
    unfold Q
    rw [log_exp]
    linarith only [mul_le_mul_of_nonneg_left hsl (exp_pos 1).le]
  have hs' : 2*L ≤ 1/s := (le_div_iff₀ hs).mpr (by linarith)
  refine le_trans ?_ hd
  rw [integral_const_mul, integral_Ioi_rpow_of_lt he hQ, sub_add_cancel, neg_div_neg_eq,
    doubleLevel]
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul hpow hs' (by positivity) (rpow_nonneg hQ.le _))
    (show (0:ℝ) ≤ (1+log L)^p by positivity)
  convert hb using 1 <;> ring

/-- Characterization of all profiles attainable with the positive Mellin
estimate. The constants may depend on the fixed exponent `p`. -/
theorem double_profile_iff (hp : 0 < p) (P : ℝ → ℝ) :
    MomentEstimate (doublePower p) P ↔
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → doubleLevel p L ≤ C * P L := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨(2 * exp (-(exp 1)/2))⁻¹ * C, by positivity, fun L hL => ?_⟩
    obtain ⟨s,hs,_,hsl,hi,he⟩ := h L hL
    rw [mul_assoc, le_inv_mul_iff₀ (by positivity)]
    exact (double_moment_lower hp hL hs hsl hi).trans he
  · rintro ⟨C,hC,h⟩
    obtain ⟨A,hA,ha⟩ := double_moment hp
    refine ⟨A*C, mul_pos hA hC, fun L hL => ?_⟩
    obtain ⟨s,hs,hs',hsl,hi,he⟩ := ha L hL
    refine ⟨s,hs,hs',hsl,hi,he.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h L hL) hA.le

end LogEuler.Plane.Higher
