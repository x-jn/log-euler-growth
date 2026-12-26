/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Core
import LogEuler.Clock

/-! Positive-radius slow variation and lower bounds at dyadic frequencies. -/

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace LogEuler.Plane.Higher

variable {p t : ℝ}

private theorem log_grows {g : ℝ → ℝ} (hg : Tendsto g atTop atTop) :
    Tendsto (fun q => log (1 + g q)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_atTop_mono
    (show ∀ q, g q ≤ 1 + g q from fun _ => le_add_of_nonneg_left zero_le_one) hg)

/-- If two positive arguments have a finite positive limiting ratio and
diverge, their shifted logarithms have limiting ratio one. -/
private theorem log_ratio {f g : ℝ → ℝ} (hf : ∀ q, 0 < q → 0 < f q)
    (hg : ∀ q, 0 < q → 0 < g q) (hinf : Tendsto g atTop atTop)
    (ht : 0 < t) (hr : Tendsto (fun q => f q / g q) atTop (𝓝 t)) :
    Tendsto (fun q => log (1 + f q) / log (1 + g q)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun q => 1 / g q) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hinf
  have h1 : Tendsto (fun q => (1 + f q) / (1 + g q)) atTop (𝓝 t) := by
    have h := (h0.add hr).div (h0.add (tendsto_const_nhds (x := (1:ℝ)))) (by norm_num)
    simp only [zero_add, div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    have hq' := hg q hq
    simp only [Pi.div_apply]
    field_simp
  have h2 := ((h1.log ht.ne').div_atTop (log_grows hinf)).add
    (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  have hq' := hf q hq
  have hq'' := hg q hq
  have hl := log_pos (show 1 < 1 + g q by linarith)
  rw [log_div (by positivity) (by positivity)]
  field_simp
  ring

private theorem first_ratio (ht : 0 < t) :
    Tendsto (fun q : ℝ => log (1 + q*t) / log (1 + q)) atTop (𝓝 1) := by
  refine log_ratio (f := fun q => q*t) (g := id) (fun _ h => mul_pos h ht)
    (fun _ h => h) tendsto_id ht ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  simp only [id_eq]
  field_simp

/-- The same linear dilation bound survives an additional logarithm. -/
private theorem log_dilate {x y C : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hC : 1 ≤ C) (hxy : x ≤ C*y) : log (1+x) ≤ C * log (1+y) := by
  have h := log_le_sub_one_of_pos (show 0 < (1+x)/(1+y) by positivity)
  rw [log_div (by positivity) (by positivity)] at h
  have h' := mul_le_mul_of_nonneg_left
    (one_sub_inv_le_log_of_pos (show 0 < 1+y by positivity)) (sub_nonneg.mpr hC)
  have h'' : (1+x)/(1+y) - 1 ≤ (C-1) * (1 - (1+y)⁻¹) := by
    field_simp
    linarith
  linarith

private theorem first_dilate {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    log (1 + q*t) ≤ (1+t) * log (1+q) :=
  log_dilate (mul_pos hq ht) hq (le_add_of_nonneg_right ht.le) (by linarith)

private theorem shifted_positive {x : ℝ} (hx : 0 < x) : 0 < log (1+x) :=
  log_pos (lt_add_of_pos_right _ hx)

private theorem power_slow {g : ℝ → ℝ} (hp : 0 < p)
    (hg : ∀ q, 0 < q → 0 < g q)
    (hm : ∀ q r, 0 < q → q ≤ r → g q ≤ g r)
    (hr : ∀ t : ℝ, 0 < t → Tendsto (fun q : ℝ => g (q*t) / g q) atTop (𝓝 1))
    (hd : ∀ q t : ℝ, 0 < q → 0 < t → g (q*t) ≤ (1+t) * g q)
    (hc : Continuous (fun x : ℝ => (g (x^2))^p)) : Slowly (fun x : ℝ => (g (x^2))^p) := by
  obtain ⟨k,hk⟩ := exists_nat_gt p
  refine ⟨fun r h => rpow_pos_of_pos (hg _ (by positivity)) _, ?_, ?_, ⟨k,?_⟩,
    hc.continuousOn⟩
  · intro a b ha hab
    exact rpow_le_rpow (hg _ (by positivity)).le
      (hm _ _ (by positivity) (pow_le_pow_left₀ ha.le hab 2)) hp.le
  · intro t ht
    have h := (hr t ht).rpow_const (p := p) (Or.inr hp.le)
    rw [one_rpow] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    rw [sq_sqrt (mul_pos hq ht).le, sq_sqrt hq.le,
      div_rpow (hg _ (mul_pos hq ht)).le (hg _ hq).le]
  · intro q t hq ht
    dsimp only
    rw [sq_sqrt (mul_pos hq ht).le, sq_sqrt hq.le]
    refine (rpow_le_rpow (hg _ (mul_pos hq ht)).le (hd q t hq ht) hp.le).trans ?_
    rw [mul_rpow (by positivity) (hg _ hq).le, ← rpow_natCast]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right ht.le) hk.le)
      (rpow_nonneg (hg _ hq).le _)

theorem log_slow (hp : 0 < p) : Slowly (logPower p) := by
  refine power_slow (g := fun q => log (1+q)) hp (fun _ h => shifted_positive h) ?_
    (fun _ ht => first_ratio ht) (fun _ _ hq ht => first_dilate hq ht)
    (logPower.continuous hp.le)
  intro q r hq hqr
  exact log_le_log (by positivity) (by linarith)

theorem double_slow (hp : 0 < p) : Slowly (doublePower p) := by
  refine power_slow (g := fun q => log (1 + log (1+q))) hp
    (fun _ h => shifted_positive (shifted_positive h)) ?_ ?_ ?_ (doublePower.continuous hp.le)
  · intro q r hq hqr
    apply log_le_log (add_pos zero_lt_one (shifted_positive hq))
    exact add_le_add_right (log_le_log (by positivity) (by linarith)) 1
  · intro t ht
    exact log_ratio (f := fun q => log (1 + q*t)) (g := fun q => log (1+q))
      (fun _ h => shifted_positive (mul_pos h ht)) (fun _ h => shifted_positive h)
      (log_grows tendsto_id) zero_lt_one (first_ratio ht)
  · intro q t hq ht
    exact log_dilate (shifted_positive (mul_pos hq ht)) (shifted_positive hq)
      (le_add_of_nonneg_right ht.le) (first_dilate hq ht)

theorem single_slow : Slowly single := by
  have h : logPower 1 = single := by ext x; exact rpow_one _
  rw [← h]
  exact log_slow zero_lt_one

private theorem log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
  norm_num

private theorem log_two_half : 1/2 ≤ log 2 := by
  convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1
  norm_num

theorem single_dyadic (j : ℕ) : (j:ℝ) ≤ single (2^j) := by
  rw [single]
  refine le_trans ?_ (log_le_log (by positivity) (le_add_of_nonneg_left zero_le_one))
  rw [log_pow, log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left log_two_half (Nat.cast_nonneg (α := ℝ) j)]

private theorem single_dyadic_upper {j : ℕ} (hj : 1 ≤ j) : single (2^j) ≤ 3*(j:ℝ) := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h : (1:ℝ) ≤ (2^j)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hu := log_le_log (show (0:ℝ) < 1 + (2^j)^2 by positivity)
    (show 1+(2^j)^2 ≤ 2*(2^j)^2 by linarith)
  rw [log_mul (by norm_num) (by positivity), log_pow, log_pow] at hu
  push_cast at hu
  have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  unfold single
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) j)]

theorem log_dyadic_bounds (hp : 0 < p) {j : ℕ} (hj : 1 ≤ j) :
    (j:ℝ)^p ≤ logPower p (2^j) ∧ logPower p (2^j) ≤ (3:ℝ)^p * (j:ℝ)^p := by
  rw [← mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)]
  exact ⟨rpow_le_rpow (by positivity) (single_dyadic j) hp.le,
    rpow_le_rpow (single.nonneg _) (single_dyadic_upper hj) hp.le⟩

theorem double_dyadic_bounds (hp : 0 < p) {j : ℕ} (hj : 1 ≤ j) :
    (1/2:ℝ)^p * (1 + log (j:ℝ))^p ≤ doublePower p (2^j) ∧
    doublePower p (2^j) ≤ (2:ℝ)^p * (1 + log (j:ℝ))^p := by
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj' := zero_lt_one.trans_le hj1
  have hl := log_nonneg hj1
  have h : 4 * (j:ℝ) ≤ (1 + j : ℝ)^2 := by nlinarith [sq_nonneg ((j:ℝ)-1)]
  have hb := log_le_log (by positivity) h
  rw [log_mul (by norm_num) hj'.ne', log_pow, log_four_eq] at hb
  push_cast at hb
  have hk : 0 < 1 + single (2^j) := add_pos_of_pos_of_nonneg zero_lt_one (single.nonneg _)
  have hu := log_le_log hk
    (show 1 + single (2^j) ≤ 4 * (j:ℝ) by linarith [single_dyadic_upper hj])
  rw [log_mul (by norm_num) hj'.ne', log_four_eq] at hu
  constructor
  · rw [← mul_rpow (by norm_num) (by positivity)]
    apply rpow_le_rpow (by positivity) _ hp.le
    exact le_trans (show (1/2:ℝ) * (1+log (j:ℝ)) ≤ log (1+j) by linarith [log_two_half])
      (log_le_log (by positivity) (add_le_add_right (single_dyadic j) 1))
  · rw [← mul_rpow (by norm_num) (by positivity)]
    apply rpow_le_rpow (log_nonneg (le_add_of_nonneg_right (single.nonneg _))) _ hp.le
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem log_slow_lower (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, 1 ≤ j → c * (j:ℝ)^p ≤ logPower p (2^j) :=
  ⟨1, zero_lt_one, fun _ hj => (one_mul _).trans_le (log_dyadic_bounds hp hj).1⟩

theorem double_slow_lower (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, 1 ≤ j →
      c * (1 + log (j:ℝ))^p ≤ doublePower p (2^j) :=
  ⟨(1/2:ℝ)^p, by positivity, fun _ hj => (double_dyadic_bounds hp hj).1⟩

end LogEuler.Plane.Higher
