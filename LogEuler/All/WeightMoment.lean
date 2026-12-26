/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Core

/-!
# An integrable majorant for normalized heat moments

The same polynomial times an exponential dominates every positive
squared frequency and every heat order. The damping parameter may vanish.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace LogEuler.Plane.Higher

def weightBound (k : ℕ) (a y : ℝ) : ℝ := exp (-y) * (1+(y+a))^k

theorem weightBound_integrable (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (weightBound k a) (Ioi 0) := by
  have hi (j : ℕ) : IntegrableOn (fun y : ℝ => exp (-y) * y^j) (Ioi 0) := by
    simpa only [add_sub_cancel_right, rpow_natCast] using
      GammaIntegral_convergent (by positivity : 0 < (j:ℝ)+1)
  have hg := (((hi 0).integrable.add (hi k).integrable).const_mul ((2+a)^k))
  have hc : Continuous (weightBound k a) := by unfold weightBound; fun_prop
  refine hg.mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp : 0 < y := hy
  have he : (1+(y+a))^k ≤ (2+a)^k * (1+y^k) := by
    rcases le_total y 1 with h | h
    · refine (pow_le_pow_left₀ (by positivity) (show 1+(y+a) ≤ 2+a by linarith) k).trans ?_
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    · have hb : 1+(y+a) ≤ (2+a)*y := by nlinarith [mul_le_mul_of_nonneg_left h ha]
      refine (pow_le_pow_left₀ (by positivity) hb k).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  dsimp only [weightBound, Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ exp (-y) * (1+(y+a))^k)]
  exact (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans_eq (by ring)

variable {m : ℝ → ℝ}

theorem Slowly.weighted_dom (hs : Slowly m) :
    ∃ k : ℕ, ∀ n : ℕ, ∀ {q a y : ℝ}, 0 < q → 0 ≤ a → 0 < y →
      ‖(y/(y+a))^(n+1) * exp (-y) * (m (√(q*(y+a))) / m (√q))‖ ≤ weightBound k a y := by
  obtain ⟨k,hk⟩ := hs.2.2.2.1
  refine ⟨k,fun n q a y hq ha hy => ?_⟩
  have hya : 0 < y+a := by positivity
  have hp : 0 < m (√q) := hs.1 _ (by positivity)
  have hpy : 0 < m (√(q*(y+a))) := hs.1 _ (by positivity)
  have hr : m (√(q*(y+a))) / m (√q) ≤ (1+(y+a))^k :=
    (div_le_iff₀ hp).mpr (hk q (y+a) hq hya)
  have hw : (y/(y+a))^(n+1) ≤ 1 := pow_le_one₀ (by positivity)
    ((div_le_one hya).mpr (le_add_of_nonneg_right ha))
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (mul_le_of_le_one_left (exp_pos _).le hw) hr (by positivity) (exp_pos _).le

theorem Slowly.weighted_integrable (hs : Slowly m) (n : ℕ) {q a : ℝ}
    (hq : 0 < q) (ha : 0 ≤ a) :
    IntegrableOn (fun y : ℝ => (y/(y+a))^(n+1) * exp (-y) *
      (m (√(q*(y+a))) / m (√q))) (Ioi 0) := by
  obtain ⟨k,hk⟩ := hs.weighted_dom
  refine (weightBound_integrable k ha).integrable.mono' ?_ ?_
  · have hm : ContinuousOn (fun y : ℝ => m (√(q*(y+a)))) (Ioi 0) := by
      refine hs.2.2.2.2.comp (f := fun y => √(q*(y+a))) (by fun_prop) ?_
      exact fun y hy => sqrt_pos_of_pos (mul_pos hq (add_pos_of_pos_of_nonneg hy ha))
    have hd : ContinuousOn (fun y : ℝ => y/(y+a)) (Ioi 0) :=
      continuousOn_id.div (continuousOn_id.add continuousOn_const)
        (fun _ hy => (add_pos_of_pos_of_nonneg hy ha).ne')
    have he : ContinuousOn (fun y : ℝ => exp (-y)) (Ioi 0) := by fun_prop
    exact (((hd.pow _).mul he).mul (hm.div_const _)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using hk n hq ha hy

end LogEuler.Plane.Higher
