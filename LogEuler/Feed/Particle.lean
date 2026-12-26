/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Depletion

/-! A pressure renewal test attached to one path, with no supremum over positions. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

theorem travel : Travel single := by
  intro f hf ho
  obtain ⟨A,hA,h₀⟩ := amplitude hf
  obtain ⟨B,hB,hi⟩ := initial_one hf ho
  let C := max B (cost*A)
  have hc : B ≤ C := le_max_left _ _
  have hd : cost*A ≤ C := le_max_right _ _
  have hc' := zero_le_one.trans (hB.trans hc)
  refine ⟨C,hB.trans hc,?_⟩
  intro T θ u h x hx hy hz
  obtain ⟨X,hX,he,hp⟩ := carrier h ho hx hy hz
  subst x
  have ht : T ∈ Icc (0:ℝ) T := ⟨h.1.le,le_rfl⟩
  refine ⟨X,hX,rfl,fun s hs => ⟨(hp s hs).1,(hp s hs).2,?_⟩,?_⟩
  · rw [h.conserved hX hs,h.conserved hX ht]
  intro G hG hg hw
  have hn : 0 ≤ ∫ s in (0:ℝ)..T, G s :=
    intervalIntegral.integral_nonneg h.1.le (fun s hs => zero_le_one.trans (hg s hs))
  have hh := depth_growth h ho hA h₀ hG hg hw hX hp
  have hq := (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hd) hn))
    (zero_le_one.trans (depth_bounds hx hy).1)).trans hh
  obtain ⟨hx',hy'⟩ := hp 0 ⟨le_rfl,h.1.le⟩
  rw [h.conserved hX ht]
  exact (hi _ hx' hy').trans (mul_le_mul hc (exp_le_exp.mpr
    (by linarith only [hq])) (exp_pos _).le hc')

end LogEuler.Plane.Feed

