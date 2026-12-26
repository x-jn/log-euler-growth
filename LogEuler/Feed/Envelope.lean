/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Signal
import LogEuler.AxisGrowth

/-! A finite pointwise majorant for the selected scalar. -/
@[expose] public section
noncomputable section
open Real Set
namespace LogEuler.Plane.Feed

private theorem layer_nonneg (D : ℝ) (j : ℕ) (x : Point) : 0 ≤ layer D j x :=
  mul_nonneg (exp_pos _).le (le_min zero_le_one (mul_nonneg (exp_pos _).le (norm_nonneg _)))

/-- Take the integer part of the logarithmic inverse amplitude, capped
at `J`. The last layer also controls arbitrarily small amplitudes at
arbitrarily small distances, by the linear vanishing at the origin. -/
private theorem select_layer {B D a : ℝ} {x : Point} {J : ℕ}
    (hB : 1 ≤ B) (hD : 1 ≤ D) (ha : 0 < a) (hab : a ≤ B) (hx : 0 < ‖x‖)
    (hs : a ≤ exp J * ‖x‖) (hc : -log ‖x‖ ≤ D * (1 + log (B/a))^2) :
    ∃ j ≤ J, a ≤ B * layer D j x := by
  let u := log (B/a)
  have hu : 0 ≤ u := log_nonneg ((one_le_div ha).mpr hab)
  have hb := zero_lt_one.trans_le hB
  let j := min ⌊u⌋₊ J
  have hj : (j:ℝ) ≤ u :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hu)
  have hval : a ≤ B * exp (-(j:ℝ)) := by
    have hv : exp (j:ℝ) ≤ B/a := (le_log_iff_exp_le (by positivity)).mp hj
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
    exact (le_div_iff₀ ha).mp hv
  refine ⟨j, min_le_right _ _, ?_⟩
  rcases le_total ⌊u⌋₊ J with h | h
  · have hu' : u < (j:ℝ)+1 := by
      unfold j
      rw [min_eq_left h]
      exact Nat.lt_floor_add_one _
    have hpow : (1+u)^2 ≤ ((j:ℝ)+2)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hdepth : -log ‖x‖ ≤ D * ((j:ℝ)+2)^2 :=
      hc.trans (mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hD))
    have hr : 1 ≤ exp (D * ((j:ℝ)+2)^2) * ‖x‖ := by
      calc
        _ ≤ exp (D * ((j:ℝ)+2)^2 + log ‖x‖) := one_le_exp (by linarith)
        _ = _ := by rw [exp_add, exp_log hx]
    rw [layer, ramp, min_eq_left hr, mul_one]
    exact hval
  · have hj' : j = J := min_eq_right h
    rw [hj'] at hval ⊢
    have he : (J:ℝ) ≤ -(J:ℝ) + D * ((J:ℝ)+2)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hD (sq_nonneg ((J:ℝ)+2)),
        Nat.cast_nonneg (α := ℝ) J]
    rw [layer, ramp, ← mul_assoc, mul_min_of_nonneg _ _ (by positivity), mul_one]
    refine le_min hval (hs.trans ?_)
    rw [← mul_assoc, mul_assoc B, ← exp_add]
    exact mul_le_mul_of_nonneg_right
      ((exp_le_exp.mpr he).trans (le_mul_of_one_le_left (exp_pos _).le hB)) (norm_nonneg _)

/-- The number of layers may depend on the full slope, but the choice
of the individual layers is independent of this slope. -/
theorem envelope {f : Field} (hf : Rapid f) (ho : OddOdd f) {B D : ℝ} (hB : 1 ≤ B) (hD : 1 ≤ D)
    (h₀ : ∀ z, |f z| ≤ B) :
    Measurable (quiet f B D) ∧
    ∃ J : ℕ, ∀ x, |quiet f B D x| ≤ B * ∑ j ∈ Finset.range (J+1), layer D j x := by
  have hm := hf.1.continuous.measurable
  constructor
  · have hlog : Measurable (fun x => log (B / |f x|)) :=
      Real.measurable_log.comp (measurable_const.div hf.1.continuous.abs.measurable)
    exact Measurable.ite (measurableSet_le (by fun_prop)
      (measurable_const.mul ((measurable_const.add hlog).pow_const 2))) hm measurable_const
  obtain ⟨J,hJ⟩ := exists_nat_ge (slope f)
  have hE : slope f ≤ exp (J:ℝ) :=
    hJ.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine ⟨J, fun x => ?_⟩
  have hb := zero_le_one.trans hB
  have hn : 0 ≤ B * ∑ j ∈ Finset.range (J+1), layer D j x :=
    mul_nonneg hb (Finset.sum_nonneg fun j _ => layer_nonneg D j x)
  unfold quiet
  split_ifs with hc
  · rcases (abs_nonneg (f x)).eq_or_lt with hz | ha
    · exact hz.symm.trans_le hn
    have hx : 0 < ‖x‖ := norm_pos_iff.mpr fun he =>
      (abs_pos.mp ha) (ho.vanish (by simp [he]))
    have hs : |f x| ≤ exp (J:ℝ) * ‖x‖ := (ho.marker_slope hf x).trans
      (mul_le_mul hE (norm_fst_le x) (abs_nonneg _) (exp_pos _).le)
    obtain ⟨j,hj,hv⟩ := select_layer hB hD ha (h₀ x) hx hs hc
    exact hv.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => layer D j x) (fun i _ => layer_nonneg D i x)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) hb)
  · simpa only [abs_zero] using hn

end LogEuler.Plane.Feed
