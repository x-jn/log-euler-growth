/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Signal
import Mathlib.Analysis.Complex.ExponentialBounds

/-! An explicit bound for the total weight of a finite layer envelope. -/
@[expose] public section
noncomputable section
open Real
namespace LogEuler.Plane.Feed

/-- A polynomial upper bound for the remaining layers after factoring out
the exponential. Its coefficients round up the recurrence with ratio 46/125. -/
private def P (x : ℝ) : ℝ :=
  (2010 + 1835*x + 754*x^2 + 164*x^3 + 16*x^4) / 10

private theorem recurrence {x : ℝ} (hx : 0 ≤ x) :
    (1 + (x+2)^2)^2 + exp (-1) * P (x+1) ≤ P x := by
  have he : exp (-1) ≤ 46 / 125 := by
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    linarith only [exp_one_gt_d9]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right he
    (show 0 ≤ P (x+1) by unfold P; positivity))).trans ?_
  unfold P
  linarith only [hx, sq_nonneg x, pow_nonneg hx 3, pow_nonneg hx 4]

private def tail (D : ℝ) (j : ℕ) : ℝ := exp (-(j:ℝ)) * D^2 * P j

private theorem layer_step {D : ℝ} (hd : 1 ≤ D) (j : ℕ) :
    exp (-(j:ℝ)) * (1 + D * ((j:ℝ)+2)^2)^2 + tail D (j+1) ≤ tail D j := by
  have h : (1 + D * ((j:ℝ)+2)^2)^2 ≤ D^2 * (1 + ((j:ℝ)+2)^2)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hd]) _
  refine (add_le_add (mul_le_mul_of_nonneg_left h (exp_pos _).le) le_rfl).trans ?_
  rw [tail, tail, Nat.cast_add, Nat.cast_one, neg_add, exp_add]
  convert mul_le_mul_of_nonneg_left (recurrence (Nat.cast_nonneg j))
    (show 0 ≤ exp (-(j:ℝ)) * D^2 by positivity) using 1
  ring

/-- Keeping the residual polynomial in the induction gives a common bound
independent of the last active layer. -/
theorem layer_bound {D : ℝ} (hd : 1 ≤ D) (N : ℕ) :
    (∑ j ∈ Finset.range N, exp (-(j:ℝ)) * (1 + D * ((j:ℝ)+2)^2)^2) ≤ 201 * D^2 := by
  have h (n : ℕ) :
      (∑ j ∈ Finset.range n, exp (-(j:ℝ)) * (1 + D * ((j:ℝ)+2)^2)^2) + tail D n ≤
        201 * D^2 := by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, tail, Nat.cast_zero,
        neg_zero, exp_zero, one_mul, P]
      exact le_of_eq (by ring)
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact (add_le_add le_rfl (layer_step hd n)).trans ih
  exact (le_add_of_nonneg_right (show 0 ≤ tail D N by unfold tail P; positivity)).trans (h N)

/-- The same bound holds for genuinely infinitely many layers. -/
theorem layer_summable {D : ℝ} (hd : 1 ≤ D) :
    Summable (fun j : ℕ => exp (-(j:ℝ)) * (1 + D * ((j:ℝ)+2)^2)^2) ∧
    (∑' j : ℕ, exp (-(j:ℝ)) * (1 + D * ((j:ℝ)+2)^2)^2) ≤ 201 * D^2 := by
  have hs := summable_of_sum_range_le (fun _ => by positivity) (layer_bound hd)
  exact ⟨hs, hs.tsum_le_of_sum_range_le (layer_bound hd)⟩

theorem layer_series {D : ℝ} (hd : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J : ℕ,
      (∑ j ∈ Finset.range (J+1), exp (-(j:ℝ)) * (1 + D * ((j:ℝ)+2)^2)^2) ≤ C :=
  ⟨201 * D^2, by positivity, fun J => layer_bound hd (J+1)⟩

end LogEuler.Plane.Feed
