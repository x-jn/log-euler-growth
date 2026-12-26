/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Pulse

/-! A signed heat contrast supplies an occupied point close to a reflection axis. -/
@[expose] public section
noncomputable section
open Real Set
namespace LogEuler.Plane.Feed

private theorem contrast {η a b m : ℝ} (h : η * |m| < (a-b) * m) :
    η < |a| + |b| := by
  by_contra! he
  have hu : |a-b| ≤ |a| + |b| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le a b
  apply h.not_ge
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hu.trans he) (abs_nonneg _)

private theorem short_add {x : Point} {G h a v : ℝ} (hd : 1 ≤ depth x) (hb : Band x G h)
    (ha : a ∈ Icc 0 (min x.1 x.2)) (hv : |v| ≤ 1024 * depth x * √h) :
    |a+v| ≤ 1025 * depth x * exp (-√(depth x)) := by
  have ha' : |a| ≤ √h := (abs_of_nonneg ha.1).trans_le (ha.2.trans hb.2.1)
  refine ((abs_add_le _ _).trans (add_le_add ha' hv)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb.2.2.2 (by positivity : 0 ≤ 1025 * depth x))
  linarith only [mul_le_mul_of_nonneg_right hd (sqrt_nonneg h)]

/-- Both endpoints have a small coordinate. The signed inequality guarantees
strict total amplitude even though the sign of the heat factor is unspecified. -/
theorem Pair.contrast_near {f : Field} {x p q : Point} {η G h : ℝ}
    (hw : Pair f x η h p q) (hx : 0 < x.1) (hy : 0 < x.2) (hb : Band x G h) :
    η < |f p| + |f q| ∧
    min |p.1| |p.2| ≤ 1025 * depth x * exp (-√(depth x)) ∧
    min |q.1| |q.2| ≤ 1025 * depth x * exp (-√(depth x)) := by
  have hd := (depth_bounds hx hy).1
  obtain ⟨z, _, hz, hor⟩ := hw
  rcases hor with ⟨hl, b, hb', hp, hq, hs⟩ | ⟨hl, a, ha, hp, hq, hs⟩
  · have h := short_add hd hb (a := b) (by rwa [min_eq_right hl])
      (v := z.2) ((norm_snd_le z).trans hz)
    refine ⟨(contrast hs).trans_eq (add_comm _ _), ?_⟩
    rw [hp, hq]
    exact ⟨(min_le_right _ _).trans h, (min_le_right _ _).trans h⟩
  · have h := short_add hd hb (a := a) (by rwa [min_eq_left hl])
      (v := z.1) ((norm_fst_le z).trans hz)
    refine ⟨contrast hs, ?_⟩
    rw [hp, hq]
    exact ⟨(min_le_left _ _).trans h, (min_le_left _ _).trans h⟩

private theorem folded_abs {f : Field} (ho : OddOdd f) (z : Point) :
    |f (|z.1|, |z.2|)| = |f z| := by
  rcases z with ⟨u,v⟩
  change |f (|u|, |v|)| = |f (u,v)|
  have ha (t : ℝ) : |f (|u|, t)| = |f (u,t)| := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, (ho u t).1, abs_neg]
  rw [ha]
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]
  · rw [abs_of_nonpos hv, (ho u v).2, abs_neg]

theorem pair_child {f : Field} {x p q : Point} {η G h : ℝ} (ho : OddOdd f)
    (hx : 0 < x.1) (hy : 0 < x.2) (hη : 0 < η) (hb : Band x G h) (hw : Pair f x η h p q) :
    ∃ z : Point, (z = p ∨ z = q) ∧ η / 2 ≤ |f z| ∧ 0 < |z.1| ∧ 0 < |z.2| ∧
      |f (|z.1|, |z.2|)| = |f z| ∧ min |z.1| |z.2| ≤ 1025 * depth x * exp (-√(depth x)) := by
  obtain ⟨hs, hp, hq⟩ := hw.contrast_near hx hy hb
  obtain ⟨z, hz, ha, hm⟩ : ∃ z : Point, (z = p ∨ z = q) ∧ η / 2 ≤ |f z| ∧
      min |z.1| |z.2| ≤ 1025 * depth x * exp (-√(depth x)) := by
    by_cases h : η / 2 ≤ |f p|
    · exact ⟨p, Or.inl rfl, h, hp⟩
    · exact ⟨q, Or.inr rfl, by linarith only [h, hs], hq⟩
  have hn : z.1 * z.2 ≠ 0 := by
    intro he
    rw [ho.vanish he, abs_zero] at ha
    linarith only [ha, hη]
  exact ⟨z, hz, ha, abs_pos.mpr (left_ne_zero_of_mul hn),
    abs_pos.mpr (right_ne_zero_of_mul hn), folded_abs ho z, hm⟩

end LogEuler.Plane.Feed
