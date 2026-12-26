/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Wings

/-! Uniform and area bounds for the mixed planar heat kernel. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Feed

/-- The heat kernel derivative has parabolic homogeneity minus four.
The Gaussian absorbs the two coordinate factors uniformly in space. -/
theorem mixed_sup {h : ℝ} (hh : 0 < h) (z : Point) : |mixedHeat h z| ≤ 1 / h^2 := by
  have hp : |z.1 * z.2| ≤ sq z := by
    rw [abs_le, sq]
    constructor <;> nlinarith [sq_nonneg (z.1 + z.2), sq_nonneg (z.1 - z.2)]
  have he : sq z / (4*h) * exp (-sq z / (4*h)) ≤ 1 := by
    rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith [add_one_le_exp (sq z / (4*h))]
  rw [mixedHeat, abs_mul, abs_div, abs_of_pos (exp_pos _),
    abs_of_pos (show 0 < 16 * π * h ^ 3 by positivity)]
  calc
    _ ≤ sq z / (16 * π * h^3) * exp (-sq z / (4*h)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (by positivity)) (exp_pos _).le
    _ = (sq z / (4*h) * exp (-sq z / (4*h))) / (4 * π * h^2) := by
      field_simp
      norm_num
    _ ≤ 1 / (4 * π * h^2) := div_le_div_of_nonneg_right he (by positivity)
    _ ≤ 1 / h^2 := one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith [two_le_pi]))

/-- The absolute heat charge on an arbitrary measurable region is bounded
by its area times the scale-dependent uniform bound. -/
theorem restricted_heat {E : Set Point} (hE : MeasurableSet E) {h C : ℝ}
    (hh : 0 < h) (hc : 0 ≤ C) (hb : volume E ≤ ENNReal.ofReal C) :
    Integrable (E.indicator (fun z => |mixedHeat h z|)) ∧
      (∫ z, E.indicator (fun z => |mixedHeat h z|) z) ≤ C / h^2 := by
  have hi := (mixedHeat_integrable hh).abs
  have ht : volume E ≠ ⊤ := (lt_of_le_of_lt hb ENNReal.ofReal_lt_top).ne
  have hv : volume.real E ≤ C := by
    simpa only [Measure.real, ENNReal.toReal_ofReal hc] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  refine ⟨hi.indicator hE, ?_⟩
  rw [integral_indicator hE]
  refine (setIntegral_mono_on hi.integrableOn (integrableOn_const (C := 1 / h^2) ht)
    hE (fun z _ => mixed_sup hh z)).trans ?_
  rw [setIntegral_const, smul_eq_mul, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right hv (sq_nonneg _)

end LogEuler.Plane.Feed
