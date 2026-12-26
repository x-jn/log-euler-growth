/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Pulse

/-! A quantitative margin between the logarithmic depth of an occupied
child and the square of its logarithmic amplitude cost. -/
@[expose] public section
noncomputable section
open Real
namespace LogEuler.Plane.Feed

private theorem root_dominates {H : ℝ} (hH : 0 < H) (ht : 64 ≤ log H) :
    (2*log H)^2 + log H + log 1025 < √H/2 := by
  have ht' : 0 ≤ log H := by linarith
  have he := Real.pow_div_factorial_le_exp (log H / 2) (by positivity) 4
  rw [exp_half,exp_log hH] at he
  norm_num at he
  have hs := pow_le_pow_left₀ (by norm_num) ht 2
  linarith only [ht, hs, he, mul_le_mul_of_nonneg_right ht ht',
    mul_le_mul_of_nonneg_right hs (sq_nonneg (log H)),
    log_le_sub_one_of_pos (show (0:ℝ) < 1025 by norm_num)]

/-- Half the square root of the parent depth remains available after
paying the child's entire squared logarithmic cost. -/
theorem deep_child_bound {B H y w : ℝ} (hB : 1 ≤ B) (hH : 0 < H)
    (ht : 64 ≤ log H) (hs : 1 + log (2048*B) ≤ log H)
    (hy : 0 < y) (hy' : y ≤ 1025 * H * exp (-√H))
    (hw : 1 / (2048 * H) ≤ w) (hw' : w ≤ B) :
    (1 + log (B / w))^2 + √H/2 < -log y := by
  have hB' := zero_lt_one.trans_le hB
  have hw₀ : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hratio : B/w ≤ (2048*B)*H := by
    rw [div_le_iff₀ hw₀]
    have hp := (div_le_iff₀ (by positivity)).mp hw
    linarith only [mul_le_mul_of_nonneg_left hp hB'.le]
  have hu := log_le_log (div_pos hB' hw₀) hratio
  rw [log_mul (by positivity) hH.ne'] at hu
  have hl := log_nonneg ((one_le_div hw₀).mpr hw')
  have hcost := pow_le_pow_left₀ (by linarith only [hl])
    (show 1 + log (B/w) ≤ 2 * log H by linarith only [hs,hu]) 2
  have hd := log_le_log hy hy'
  rw [log_mul (by positivity) (exp_pos _).ne', log_mul (by positivity) hH.ne', log_exp] at hd
  linarith only [hcost,hd,root_dominates hH ht]

theorem deep_child {B : ℝ} (hB : 1 ≤ B) : ∀ K : ℝ, ∃ L : ℝ, 1 ≤ L ∧
    ∀ H y w : ℝ, L ≤ H → 0 < y → y ≤ 1025 * H * exp (-√H) →
      1 / (2048 * H) ≤ w → w ≤ B → (1 + log (B / w))^2 + K < -log y := by
  intro K
  let t := max 64 (1 + log (2048*B))
  have ht : 64 ≤ t := le_max_left _ _
  refine ⟨max (exp t) ((2*K)^2), le_max_of_le_left (one_le_exp_iff.mpr (by linarith)), ?_⟩
  intro H y w hL hy hy' hw hw'
  obtain ⟨he,hk⟩ := max_le_iff.mp hL
  have hH := (exp_pos t).trans_le he
  have hs := (le_log_iff_exp_le hH).mpr he
  have hcost := deep_child_bound hB hH (ht.trans hs) ((le_max_right _ _).trans hs)
    hy hy' hw hw'
  linarith only [hcost,Real.le_sqrt_of_sq_le hk]

end LogEuler.Plane.Feed
