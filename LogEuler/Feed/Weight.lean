/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Core
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! The initial depth bound and its consequence in a strip adjacent to either axis. -/
@[expose] public section
noncomputable section
open Real Set
open scoped ContDiff
namespace LogEuler.Plane.Feed

private def polynomial (x : Point) : ℝ := (1+x.1^2) * (1+x.2^2)

private theorem polynomial_temperate : Function.HasTemperateGrowth polynomial := by
  have h : Function.HasTemperateGrowth (fun _ : Point => (1:ℝ)) := by fun_prop
  exact (h.add ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth.pow 2)).mul
    (h.add ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasTemperateGrowth.pow 2))

private theorem weighted_product {f : Field} (hf : Rapid f) (ho : OddOdd f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Point, polynomial x * |f x| ≤ C * |x.2| * |x.1| := by
  let g := SchwartzMap.smulLeftCLM ℝ polynomial hf.schwartz
  have he (x : Point) : g x = polynomial x * f x := by
    unfold g
    rw [SchwartzMap.smulLeftCLM_apply_apply polynomial_temperate]
    rfl
  have hg : OddOdd g := by
    intro x y
    simp [he, polynomial, (ho x y).1, (ho x y).2]
  obtain ⟨C, hC, h⟩ := g.decay 0 2
  have h₂ (x : Point) : ‖iteratedFDeriv ℝ 2 g x‖ ≤ C := by
    simpa only [pow_zero, one_mul] using h x
  refine ⟨C, hC, fun x => ?_⟩
  have h₃ := hg.quadratic g.smooth' h₂ x
  rw [he, abs_mul, abs_of_pos (show 0 < polynomial x by unfold polynomial; positivity)] at h₃
  exact h₃

private theorem depth_exp {x : Point} (hx : 0 < x.1) (hy : 0 < x.2) :
    exp (depth x) = exp 1 * ((1+x.1)^2 / x.1) * ((1+x.2)^2 / x.2) := by
  simp only [depth, Nat.cast_ofNat]
  rw [exp_add, exp_add, exp_sub, exp_sub, two_mul, two_mul, exp_add, exp_add,
    exp_log (by positivity : 0 < 1+x.1), exp_log hx,
    exp_log (by positivity : 0 < 1+x.2), exp_log hy, pow_two, pow_two]

/-- The exponent can be taken to be one. Multiplication by an even polynomial
preserves both odd reflections, so the mixed difference estimate also controls
the transition between one small coordinate and one large coordinate. -/
theorem initial_one {f : Field} (hf : Rapid f) (ho : OddOdd f) :
    ∃ B : ℝ, 1 ≤ B ∧ Depleted f B 1 := by
  obtain ⟨C, _, hC⟩ := weighted_product hf ho
  refine ⟨max 1 (exp 1 * (4*C)), le_max_left _ _, fun x hx hy => ?_⟩
  have h := hC x
  rw [abs_of_pos hx, abs_of_pos hy] at h
  have hw (u : ℝ) : (1+u)^2 ≤ 2 * (1+u^2) := by nlinarith only [sq_nonneg (1-u)]
  have h' : (1+x.1)^2 * (1+x.2)^2 * |f x| ≤ 4 * (C*x.2*x.1) := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul (hw x.1) (hw x.2) (sq_nonneg _) (by positivity)) (abs_nonneg _)).trans ?_
    unfold polynomial at h
    linarith only [h]
  rw [neg_one_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  refine le_trans ?_ (le_max_right _ _)
  rw [depth_exp hx hy]
  field_simp
  linarith only [h']

theorem initial {f : Field} (hf : Rapid f) (ho : OddOdd f) :
    ∃ B b : ℝ, 1 ≤ B ∧ 0 < b ∧ Depleted f B b := by
  obtain ⟨B, hB, hd⟩ := initial_one hf ho
  exact ⟨B, 1, hB, zero_lt_one, hd⟩

private theorem odd_abs {f : Field} (ho : OddOdd f) (x y : ℝ) :
    |f (|x|,|y|)| = |f (x,y)| := by
  have h (v : ℝ) : |f (|x|,v)| = |f (x,v)| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, (ho x v).1, abs_neg]
  rw [h]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_nonpos hy, (ho x y).2, abs_neg]

private theorem side {u : ℝ} (hu : 0 < u) :
    |log u| ≤ 2 * log (1+u) - log u := by
  have hm := log_le_log hu (le_add_of_nonneg_left zero_le_one)
  have hp := log_nonneg (show 1 ≤ 1+u by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem near {f : Field} (ho : OddOdd f) {B b : ℝ} (hB : 1 ≤ B) (hb : 0 < b)
    (hd : Depleted f B b) {s : ℝ} (hs : 0 ≤ s) {x : Point}
    (hx : |x.1| ≤ exp (-s) ∨ |x.2| ≤ exp (-s)) : |f x| ≤ B * exp (-b*s) := by
  by_cases hz : x.1*x.2 = 0
  · rw [ho.vanish hz, abs_zero]
    exact mul_nonneg (zero_le_one.trans hB) (exp_pos _).le
  have h₁ := abs_pos.mpr (left_ne_zero_of_mul hz)
  have h₂ := abs_pos.mpr (right_ne_zero_of_mul hz)
  have hu {u : ℝ} (hp : 0 < u) (h : u ≤ exp (-s)) : s ≤ |log u| := by
    have hl := log_le_log hp h
    rw [log_exp] at hl
    rw [abs_of_nonpos (by linarith only [hl, hs] : log u ≤ 0)]
    linarith
  have h : s ≤ depth (|x.1|,|x.2|) := by
    simp only [depth, Nat.cast_ofNat]
    rcases hx with ha | ha
    · linarith only [hu h₁ ha, side h₁, side h₂, abs_nonneg (log |x.2|)]
    · linarith only [hu h₂ ha, side h₁, side h₂, abs_nonneg (log |x.1|)]
  rw [← odd_abs ho x.1 x.2]
  refine (hd (|x.1|,|x.2|) h₁ h₂).trans ?_
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hb.le)))
    (zero_le_one.trans hB)

end LogEuler.Plane.Feed
