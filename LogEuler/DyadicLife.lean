/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.LogContinuation

/-! An interval on which at most n binary scales of distortion are lost. -/
@[expose] public section
noncomputable section
open Set Real
namespace LogEuler.Plane

def growthL (m : ℕ) := logConst * (7 * (m:ℝ))^2

def growthTime (m n : ℕ) := n * log 2 / growthL m

theorem growthL_pos {m : ℕ} (hm : 1 ≤ m) : 0 < growthL m :=
  mul_pos logConst_pos (by positivity)

theorem growthTime_pos {m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    0 < growthTime m n :=
  div_pos (mul_pos (by positivity) (log_pos (by norm_num))) (growthL_pos (hn.trans hm))

theorem growth_exp {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    exp (growthL m * growthTime m n) = (2:ℝ)^n := by
  rw [growthTime, mul_div_cancel₀ _ (growthL_pos hm).ne', ← log_pow,
    exp_log (by positivity)]

private def threshold (j : ℕ) : ℝ := 1 + j * log 2

private theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

private theorem threshold_pos (j : ℕ) : 0 < threshold j :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg _) log_two_pos.le)

private theorem threshold_level {g : Field} {j : ℕ} (h : slope g ≤ 2^j) :
    level 1 g ≤ threshold j := by
  rw [level, threshold, div_one, ← log_pow]
  exact add_le_add le_rfl (log_le_log (by positivity)
    (max_le (one_le_pow₀ (by norm_num)) h))

private theorem threshold_slope {g : Field} {j : ℕ} (h : level 1 g ≤ threshold j) :
    slope g ≤ 2^j := by
  refine (level_slope zero_lt_one g).trans ?_
  rw [one_mul, ← exp_log (show (0:ℝ) < 2^j by positivity), log_pow, exp_le_exp]
  unfold threshold at h
  linarith

private theorem threshold_size {m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    threshold (4*m+2*n) ≤ 7 * (m:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (n:ℝ) ≤ m := by exact_mod_cast hm
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold threshold
  refine (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))).trans ?_
  push_cast
  linarith

private theorem budget {m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    (threshold (4*m+2*n))⁻¹ ≤
      (threshold (4*m+n))⁻¹ - logConst * growthTime m n := by
  let A := threshold (4*m+n)
  let B := threshold (4*m+2*n)
  have ha : 0 < A := threshold_pos _
  have hb : 0 < B := threshold_pos _
  have hd : B - A = (n : ℝ) * log 2 := by
    dsimp [A,B,threshold]
    push_cast
    ring
  have hle : A ≤ B := sub_nonneg.mp (hd.symm ▸ mul_nonneg (Nat.cast_nonneg n) log_two_pos.le)
  have hm' := threshold_size hn hm
  have hj : A * B ≤ (7 * (m : ℝ))^2 := by
    rw [pow_two]
    exact mul_le_mul (hle.trans hm') hm' hb.le (by positivity)
  have ht := logConst_pos
  change B⁻¹ ≤ A⁻¹ - logConst * growthTime m n
  rw [le_sub_comm, growthTime, growthL, ← hd, ← mul_div_assoc, mul_div_mul_left _ _ ht.ne']
  refine (div_le_div_of_nonneg_left (sub_nonneg.mpr hle) (mul_pos ha hb) hj).trans_eq ?_
  field_simp

theorem dyadic_control {m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) {f : Field}
    (hf : Rapid f) (h0 : ∀ z, |f z| ≤ 1) (h1 : slope f ≤ 2^(4*m+n)) :
    ∃ θ u, Closed single f (growthTime m n) θ u ∧
      (∀ t ∈ Icc 0 (growthTime m n), slope (θ t) ≤ 2^(4*m+2*n)) ∧
      (∀ t ∈ Icc 0 (growthTime m n), ∀ x y, ‖u t x - u t y‖ ≤ growthL m * ‖x-y‖) := by
  have hinit : (threshold (4*m+n))⁻¹ ≤ (level 1 f)⁻¹ :=
    inv_anti₀ (level_pos 1 f) (threshold_level h1)
  have ht : logConst * 1 * growthTime m n < (level 1 f)⁻¹ := by
    rw [mul_one]
    exact (sub_pos.mp ((inv_pos.mpr (threshold_pos _)).trans_le
      (budget hn hm))).trans_le hinit
  obtain ⟨θ,u,h⟩ := exist_single_log hf zero_lt_one h0 (growthTime_pos hn hm) ht
  have hb (t : ℝ) (ht : t ∈ Icc 0 (growthTime m n)) :
      level 1 (θ t) ≤ threshold (4*m+2*n) := by
    have hu := h.log_reciprocal zero_lt_one h0 ht
    rw [mul_one] at hu
    have hineq := (budget hn hm).trans ((sub_le_sub hinit
      (mul_le_mul_of_nonneg_left ht.2 logConst_pos.le)).trans hu)
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (threshold_pos _)) hineq
  refine ⟨θ,u,h,fun t ht => threshold_slope (hb t ht),fun t ht x y => ?_⟩
  refine (h.log_lip zero_lt_one h0 ht x y).trans ?_
  rw [mul_one,growthL]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (level_pos _ _).le ((hb t ht).trans (threshold_size hn hm)) _)
      logConst_pos.le) (norm_nonneg _)

end LogEuler.Plane
