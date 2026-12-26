/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Steady.Core
public import LogEuler.AxisGrowth

/-! A small convex perturbation of a prescribed quadrant datum. The marker
may be arbitrarily close to the axes at fixed cost in the gradient bound. -/
@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace LogEuler.Plane.Steady

private def blend (A : Field) (a : ℝ) (J : ℕ) : Field :=
  fun z => (1-a) * A z + a * plateauField J z

variable {A : Field} {a : ℝ}

private theorem datum_blend (hA : Datum A) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (J : ℕ) : Datum (blend A a J) := by
  obtain ⟨hr,hc,ho,hs,hb,h1⟩ := hA
  have hw := sub_nonneg.mpr ha'
  have hk : HasCompactSupport (blend A a J) :=
    (hc.mul_left (f := fun _ => 1-a)).add ((plateau_compact J).mul_left (f := fun _ => a))
  refine ⟨rapid_of_smooth_compact ?_ hk, hk, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.mul hr.1).add (contDiff_const.mul (plateau_smooth J))
  · intro x y
    constructor
    · simp only [blend, (ho x y).1, (plateau_odd J x y).1]
      ring
    · simp only [blend, (ho x y).2, (plateau_odd J x y).2]
      ring
  · intro z
    rw [blend, mul_add, mul_left_comm (z.1 * z.2), mul_left_comm (z.1 * z.2)]
    exact add_nonneg (mul_nonneg hw (hs z)) (mul_nonneg ha (plateau_agrees J z))
  · intro z
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg ha]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hb z) hw)
      (mul_le_mul_of_nonneg_left (plateau_abs J z) ha)).trans_eq (by ring)
  · rw [blend, h1, plateau_one]
    ring

private theorem blend_slope (hA : Rapid A) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (J : ℕ) {B : ℝ} (hB : ∀ z, ‖fderiv ℝ (plateauField J) z‖ ≤ B) :
    slope (blend A a J) ≤ slope A + a * B := by
  have hw := sub_nonneg.mpr ha'
  apply slope_le
  intro z
  have hd := (((hA.1.differentiable (by simp)) z).hasFDerivAt.const_mul (1-a)).add
    (((plateau_smooth J).differentiable (by simp) z).hasFDerivAt.const_mul a)
  have he : fderiv ℝ (blend A a J) z =
      (1-a) • fderiv ℝ A z + a • fderiv ℝ (plateauField J) z := hd.fderiv
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hw, Real.norm_of_nonneg ha]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha)).trans
    (hA.le_slope z)) (mul_le_mul_of_nonneg_left (hB z) ha)

/-- Add a marker at an arbitrarily small scale, paying only a constant
times its amplitude-to-distance ratio in the initial slope. -/
theorem attach : ∃ C : ℝ, 1 ≤ C ∧ ∀ {A : Field}, Datum A → ∀ n : ℕ,
    ∀ δ R : ℝ, 0 < δ → 0 < R →
    ∃ f : Field, Datum f ∧ (∀ x, |f x - A x| ≤ δ) ∧ slope f ≤ slope A + C * (2:ℝ)^n ∧
      ∃ b ∈ Ioc (0:ℝ) R, (2:ℝ)^n * b ≤ |f (b,b)| := by
  obtain ⟨C, -, hC⟩ := plateau_gradient_upper
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro A hA n δ R hδ hR
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one
    (show 0 < min R (min 1 (δ/2) / (2:ℝ)^n) by positivity) (by norm_num : (1/2:ℝ) < 1)
  rw [div_pow, one_pow, lt_min_iff, lt_div_iff₀ (by positivity), mul_comm (1 / _),
    lt_min_iff] at hJ
  let b : ℝ := 1 / 2^J
  let a : ℝ := 2^n * b
  have hb : 0 < b := by unfold b; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := hJ.2.1.le
  have haδ : a ≤ δ/2 := hJ.2.2.le
  refine ⟨blend A a J, datum_blend hA ha ha' J, ?_, ?_, b, ⟨hb,hJ.1.le⟩, ?_⟩
  · intro z
    rw [blend, show (1-a) * A z + a * plateauField J z - A z =
        a * (plateauField J z - A z) by ring, abs_mul, abs_of_nonneg ha]
    have hdiff : |plateauField J z - A z| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (plateau_abs J z) (hA.2.2.2.2.1 z)).trans_eq (by norm_num))
    exact (mul_le_mul_of_nonneg_left hdiff ha).trans (by linarith)
  · refine (blend_slope hA.1 ha ha' J (hC J)).trans (add_le_add le_rfl ?_)
    rw [show a * (C * 2^J) = C * 2^n by unfold a b; field_simp]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have h0 : 0 ≤ A (b,b) :=
      nonneg_of_mul_nonneg_right (hA.2.2.2.1 _) (mul_pos hb hb)
    refine le_trans ?_ (le_abs_self _)
    rw [blend, show plateauField J (b,b) = 1 from plateau_marker J, mul_one]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ha') h0)

end LogEuler.Plane.Steady
