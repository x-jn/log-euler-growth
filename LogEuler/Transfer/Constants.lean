/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Radius

/-! Selecting all block lengths before prescribing the desired number of cells. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

theorem choose (C : ℝ) (hC : 1 ≤ C) :
    ∃ P K : ℕ, 1 ≤ P ∧ 6 ≤ K ∧ C ≤ (2:ℝ)^P ∧
      6 * log 2 ≤ exponentGain * P ∧
      56 * strainConst * 6 ≤ gain * K := by
  have ht : 0 < log 2 := log_pos (by norm_num)
  have hc := zero_lt_one.trans_le hC
  obtain ⟨P, hp⟩ := exists_nat_gt
    (max 1 (max (log C / log 2) (6 * log 2 / exponentGain)))
  obtain ⟨K,hk⟩ := exists_nat_gt (max 6 (56 * strainConst * 6 / gain))
  obtain ⟨hp₀,hp'⟩ := max_lt_iff.mp hp
  obtain ⟨hp₁,hp₂⟩ := max_lt_iff.mp hp'
  obtain ⟨hk₁,hk₂⟩ := max_lt_iff.mp hk
  refine ⟨P,K,by exact_mod_cast hp₀.le,by exact_mod_cast hk₁.le,?_,?_,?_⟩
  · rw [← log_le_log_iff hc (by positivity),log_pow]
    exact ((div_lt_iff₀ ht).mp hp₁).le
  · rw [mul_comm exponentGain]
    exact ((div_lt_iff₀ exponentGain_pos).mp hp₂).le
  · rw [mul_comm gain]
    exact ((div_lt_iff₀ gain_pos).mp hk₂).le

theorem duration {P K r : ℕ} (hp : 1 ≤ P) (hk : 6 ≤ K) (hr : 0 < r) :
    growthTime (K*(P*r)) (P*r) * r =
      (P:ℝ) * log 2 / growthL (K*P) := by
  have hk' : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hp' : 0 < (P:ℝ) := by positivity
  have hc := logConst_pos
  unfold growthTime growthL
  push_cast
  field_simp

theorem late {P r m : ℕ} {t : ℝ} (hr : 0 < r)
    (hm : 1 ≤ m) (hp : 6 * log 2 ≤ exponentGain * P)
    (ht : growthTime m (P*r) / 2 ≤ t) :
    (2:ℝ)^(r+2) ≤ exp (growthRate m * t) := by
  have hd : 0 < growthRate m := by unfold growthRate; have := gain_pos; positivity
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hd.le)
  rw [← mul_div_assoc,growth_identity hm]
  have hc := mul_le_mul_of_nonneg_left
    (show (1:ℝ) ≤ r by exact_mod_cast hr) (log_pos (by norm_num : (1:ℝ) < 2)).le
  push_cast
  linarith only [hc,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) r)]

theorem inv_slope {N : ℕ} {a : ℝ} (h : 1 ≤ a * (1/2:ℝ)^N) : 2^N ≤ a := by
  rw [one_div_pow,mul_one_div,le_div_iff₀ (by positivity),one_mul] at h
  exact h

end LogEuler.Plane.Transfer
