/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Core

/-! Truncating the short heat times by the actual distance to the nearer axis. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

variable {x : Point} {G : ℝ}

def freq (x : Point) (G : ℝ) : ℝ :=
  max 1 (min (exp G / ‖x‖) (min x.1 x.2)⁻¹)

theorem depth_bounds (hx : 0 < x.1) (hy : 0 < x.2) :
    1 ≤ depth x ∧ 1 + log ‖x‖ ≤ depth x ∧ 1 - log (min x.1 x.2) ≤ depth x := by
  have h (a : ℝ) (ha : 0 < a) :
      |log a| ≤ 2 * log (1 + a) - log a := by
    have hl := log_le_log ha (show a ≤ 1 + a by linarith)
    have hp := log_nonneg (show 1 ≤ 1 + a by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 := h _ hx
  have h2 := h _ hy
  have hn : ‖x‖ = max x.1 x.2 := by
    simp [Prod.norm_def, abs_of_pos hx, abs_of_pos hy]
  simp only [depth, Nat.cast_ofNat]
  rw [hn]
  have h1' := abs_nonneg (log x.1)
  have h2' := abs_nonneg (log x.2)
  rcases le_total x.1 x.2 with hl | hl
  · rw [max_eq_right hl,min_eq_left hl]
    refine ⟨by linarith, by linarith [le_abs_self (log x.2)], ?_⟩
    linarith [neg_le_abs (log x.1)]
  · rw [max_eq_left hl,min_eq_right hl]
    exact ⟨by linarith, by linarith [le_abs_self (log x.1)], by linarith [neg_le_abs (log x.2)]⟩

theorem long_pos (hx : 0 < x.1) : 0 < ‖x‖ := by
  exact hx.trans_le ((le_abs_self _).trans (norm_fst_le x))

theorem short_le (_hx : 0 < x.1) : min x.1 x.2 ≤ ‖x‖ := by
  exact (min_le_left _ _).trans ((le_abs_self _).trans (norm_fst_le x))

theorem freq_one (x : Point) (G : ℝ) : 1 ≤ freq x G := le_max_left _ _

theorem freq_len (hx : 0 < x.1) (hy : 0 < x.2) (hg : 1 ≤ G) :
    1 ≤ freq x G * ‖x‖ := by
  have hr := long_pos hx
  have hd := lt_min hx hy
  rw [← div_le_iff₀ hr]
  refine le_max_of_le_right (le_min ?_ ?_)
  · exact div_le_div_of_nonneg_right (one_le_exp_iff.mpr (by linarith)) hr.le
  · simpa only [one_div] using one_div_le_one_div_of_le hd (short_le hx)

theorem freq_bound (hx : 0 < x.1) (hy : 0 < x.2) (hg : 1 ≤ G) :
    (1 + log (freq x G)) * (1 + log (freq x G * ‖x‖)) ≤ 2 * G * depth x := by
  have hp := long_pos hx
  obtain ⟨hh,hr,hd⟩ := depth_bounds hx hy
  have hdp := lt_min hx hy
  have hn : 0 < depth x := by linarith
  rcases le_total (min (exp G / ‖x‖) (min x.1 x.2)⁻¹) 1 with he | he
  · rw [freq, max_eq_left he, one_mul, log_one, add_zero, one_mul]
    exact hr.trans (le_mul_of_one_le_left hn.le (by linarith))
  · have hq : 0 < freq x G := zero_lt_one.trans_le (freq_one _ _)
    have h1 : 1 + log (freq x G) ≤ depth x := by
      have hl : freq x G ≤ (min x.1 x.2)⁻¹ := by rw [freq,max_eq_right he]; exact min_le_right _ _
      have he' := log_le_log hq hl
      rw [log_inv] at he'
      linarith
    have h2 : 1 + log (freq x G * ‖x‖) ≤ 2 * G := by
      have hl : freq x G ≤ exp G / ‖x‖ := by rw [freq,max_eq_right he]; exact min_le_left _ _
      have he' := log_le_log (mul_pos hq hp) ((le_div_iff₀ hp).mp hl)
      rw [log_exp] at he'
      linarith
    rw [mul_comm (2 * G)]
    exact mul_le_mul h1 h2 (by linarith [log_nonneg (freq_len hx hy hg)]) hn.le

end LogEuler.Plane.Feed
