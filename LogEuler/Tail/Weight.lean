/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Tail.Core

/-! Exterior weights are stable under bounded particle displacements. -/
@[expose] public section
noncomputable section
namespace LogEuler.Plane.Picard.Tail

theorem weight_shift {x y : Point} {d : ℝ} (h : ‖x - y‖ ≤ d) :
    weight x ≤ (1 + d) ^ 4 * weight y := by
  have hd := (norm_nonneg _).trans h
  rw [weight_eq, weight_eq, ← one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have ht : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    simpa using norm_sub_le x (x - y)
  linarith [mul_nonneg hd (norm_nonneg x)]

theorem inner_close {P : Map} (hc : Close P) {a : ℝ} (ha : a ∈ unit) (z : Point)
    {p : Space} (hp : p ∈ tube) : ‖P 0 (inner P a z p) - (p.2 - z)‖ ≤ 2 := by
  have h := hc 0 zero_mem (inner P a z p) (tube_mul ha hp _)
  change ‖P 0 (inner P a z p) - (P a p - z)‖ ≤ 1 at h
  rw [← dist_eq_norm]
  refine (dist_triangle _ (P a p - z) _).trans ?_
  rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
  exact (add_le_add h (hc a ha p hp)).trans_eq (by norm_num)

end LogEuler.Plane.Picard.Tail
