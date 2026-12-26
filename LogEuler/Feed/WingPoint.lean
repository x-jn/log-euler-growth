/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Wings

/-! Every displacement in a wing yields an occupied point after reflection. -/
@[expose] public section
noncomputable section
open Real Set
namespace LogEuler.Plane.Feed

theorem fold_abs {f : Field} (ho : OddOdd f) (x : Point) :
    |f (|x.1|, |x.2|)| = |f x| := by
  have ha (v : ℝ) : |f (|x.1|, v)| = |f (x.1,v)| := by
    rcases le_total 0 x.1 with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, (ho x.1 v).1, abs_neg]
  rw [ha]
  rcases le_total 0 x.2 with hv | hv
  · rw [abs_of_nonneg hv]
  · rw [abs_of_nonpos hv, (ho x.1 x.2).2, abs_neg]

private theorem foot_displacement {x w : Point} {b : Bool} (hw : Foot x w b) (z : Point) :
    min |(w+z).1| |(w+z).2| ≤ min x.1 x.2 + ‖z‖ := by
  cases b with
  | false =>
    change x.1 ≤ x.2 ∧ w.2 = x.2 ∧ w.1 ∈ Icc (0:ℝ) x.1 at hw
    rw [min_eq_left hw.1]
    refine (min_le_left _ _).trans ((abs_add_le _ _).trans (add_le_add ?_ (norm_fst_le z)))
    exact (abs_of_nonneg hw.2.2.1).trans_le hw.2.2.2
  | true =>
    change x.2 ≤ x.1 ∧ w.1 = x.1 ∧ w.2 ∈ Icc (0:ℝ) x.2 at hw
    rw [min_eq_right hw.1]
    refine (min_le_right _ _).trans ((abs_add_le _ _).trans (add_le_add ?_ (norm_snd_le z)))
    exact (abs_of_nonneg hw.2.2.1).trans_le hw.2.2.2

theorem wing_child {f : Field} {x w z : Point} {b : Bool} {η G h : ℝ}
    (ho : OddOdd f) (hx : 0 < x.1) (hy : 0 < x.2) (hη : 0 < η)
    (hb : Band x G h) (hw : Foot x w b) (hz : z ∈ wing f w b η (depth x) ‖x‖ h) :
    η < |f (w+z)| ∧ 0 < |(w+z).1| ∧ 0 < |(w+z).2| ∧
      |f (|(w+z).1|, |(w+z).2|)| = |f (w+z)| ∧
      min |(w+z).1| |(w+z).2| ≤ 1025 * depth x * exp (-√(depth x)) := by
  have ha : η < |f (w+z)| := by
    by_contra! he
    apply hz.2.2.1.not_ge
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, show |orientation b| = 1 by cases b <;> simp [orientation], one_mul]
    exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
  have hn : (w+z).1 * (w+z).2 ≠ 0 := by
    intro he
    rw [ho.vanish he, abs_zero] at ha
    exact hη.not_ge ha.le
  refine ⟨ha, abs_pos.mpr (left_ne_zero_of_mul hn), abs_pos.mpr (right_ne_zero_of_mul hn),
    fold_abs ho _, ?_⟩
  have hd := (depth_bounds hx hy).1
  refine ((foot_displacement hw z).trans (add_le_add hb.2.1 hz.2.1)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb.2.2.2 (by positivity : 0 ≤ 1025 * depth x))
  simp only [Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hd (sqrt_nonneg h)]

end LogEuler.Plane.Feed
