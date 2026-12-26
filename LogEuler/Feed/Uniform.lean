/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Core
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Uniform relative increments on any closed smooth slab. -/
@[expose] public section
noncomputable section
open Real Set
namespace LogEuler.Plane.Feed

/-- Transfer the weight to the mean-value point. The amplitude controls
the cost of moving it, even if the segment meets the origin. -/
theorem weighted_increment {g : Field} {A B : ℝ} (hg : Differentiable ℝ g)
    (ha : ∀ x, |g x| ≤ A) (hb : ∀ x, (1 + ‖x‖) * ‖fderiv ℝ g x‖ ≤ B)
    (x y : Point) :
    (1 + ‖x‖) * |g y - g x| ≤ (B + 2*A) * ‖y-x‖ := by
  obtain ⟨z, hz, he⟩ := domain_mvt
    (fun z _ => (hg z).hasFDerivAt.hasFDerivWithinAt)
    (convex_univ : Convex ℝ (univ : Set Point)) (mem_univ x) (mem_univ y)
  have hd : ‖x-z‖ ≤ ‖y-x‖ := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact Metric.mem_closedBall.mp ((convex_closedBall x ‖y-x‖).segment_subset
      (Metric.mem_closedBall_self (norm_nonneg _))
      (Metric.mem_closedBall.mpr (dist_eq_norm y x).le) hz)
  have hw : 1 + ‖x‖ ≤ (1 + ‖z‖) + ‖y-x‖ := by
    linarith [norm_le_norm_sub_add x z]
  have hm : |g y - g x| ≤ ‖fderiv ℝ g z‖ * ‖y-x‖ := by
    rw [he, ← Real.norm_eq_abs]
    exact ContinuousLinearMap.le_opNorm _ _
  have hu : |g y - g x| ≤ 2*A :=
    (abs_sub _ _).trans ((add_le_add (ha y) (ha x)).trans_eq (two_mul _).symm)
  refine (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans ?_
  rw [add_mul, add_mul B]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 + ‖z‖)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)))
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

/-- The two fixed Schwartz seminorms of orders `(0,0)` and `(1,1)` suffice.
No estimate of the multiplier is needed. -/
theorem relative_uniform {m : ℝ → ℝ} {T : ℝ} {f : Field} {θ : History} {u : ℝ → Point → Point}
    (h : Closed m f T θ u) : ∃ G : ℝ, 1 ≤ G ∧ ∀ s ∈ Icc 0 T, Relative (θ s) (exp G) := by
  obtain ⟨A, ha⟩ := h.2.2.2.2.1 0 0
  obtain ⟨B, hb⟩ := h.2.2.2.2.1 1 1
  let G := max 1 (B + 2*A)
  have hG : B + 2*A ≤ exp G :=
    (le_max_right _ _).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine ⟨G, le_max_left _ _, fun s hs => ?_⟩
  have h₀ (x : Point) : |θ s x| ≤ A := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using ha s hs x
  have h₁ (x : Point) : (1 + ‖x‖) * ‖fderiv ℝ (θ s) x‖ ≤ B := by
    simpa only [pow_one, norm_iteratedFDeriv_one] using hb s hs x
  have hdiff := (h.2.2.2.2.2 s hs).1.differentiable (by simp)
  have hstep (x y : Point) {r : ℝ} (hr : ‖r‖ ≤ ‖x‖) :
      |r| * |θ s y - θ s x| ≤ exp G * ‖y-x‖ :=
    (mul_le_mul_of_nonneg_right (hr.trans (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _)).trans
      ((weighted_increment hdiff h₀ h₁ x y).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _)))
  constructor
  · intro x y a
    simpa [Prod.norm_def] using hstep (x,y) (x+a,y) (r := x) (norm_fst_le (x,y))
  · intro x y a
    simpa [Prod.norm_def] using hstep (x,y) (x,y+a) (r := y) (norm_snd_le (x,y))

end LogEuler.Plane.Feed
