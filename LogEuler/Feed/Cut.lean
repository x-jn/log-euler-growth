/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Core
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth removal of the two thin coordinate strips. A global finite
difference estimate avoids differentiating the relative bound at either axis. -/
@[expose] public section
noncomputable section
open Real Set
open scoped SchwartzMap ContDiff NNReal
namespace LogEuler.Plane.Feed

variable {f : Field} {A K R D : ℝ}

private def bump (s : ℝ) : ℝ := smoothTransition (2 - 2*s^2)
private def keep (s : ℝ) : ℝ := 1 - bump s

private theorem bump_smooth : ContDiff ℝ ∞ bump := by unfold bump; fun_prop

private theorem bump_zero {s : ℝ} (hs : 1 ≤ |s|) : bump s = 0 := by
  apply smoothTransition.zero_of_nonpos
  nlinarith [sq_abs s]

private theorem bump_compact : HasCompactSupport bump := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-1:ℝ)) (b := 1)) ?_
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h => hx (bump_zero h.le))

private theorem keep_bounds (s : ℝ) : 0 ≤ keep s ∧ keep s ≤ 1 :=
  ⟨sub_nonneg.mpr (smoothTransition.le_one _),
    sub_le_self _ (smoothTransition.nonneg _)⟩

private theorem keep_small (s : ℝ) : keep s ≤ 2 * |s| := by
  rcases le_or_gt |s| (1/2) with h | h
  · have hb : bump s = 1 := by
      apply smoothTransition.one_of_one_le
      nlinarith [sq_abs s, abs_nonneg s]
    rw [keep, hb, sub_self]
    positivity
  · exact (keep_bounds s).2.trans (by linarith)

private theorem keep_large (hR : 0 < R) {s : ℝ} (hs : R⁻¹ ≤ |s|) :
    keep (R*s) = 1 := by
  have ht : 1 ≤ |R*s| := by
    rw [abs_mul, abs_of_pos hR, mul_comm]
    exact (inv_le_iff_one_le_mul₀ hR).mp hs
  rw [keep, bump_zero ht, sub_zero]

private theorem keep_lip :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s t : ℝ, |keep s - keep t| ≤ D * |s-t| := by
  obtain ⟨D, hD⟩ := (bump_compact.fderiv ℝ).exists_bound_of_continuous
    (bump_smooth.continuous_fderiv (by simp))
  refine ⟨D, (norm_nonneg _).trans (hD 0), fun s t => ?_⟩
  have hh := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => bump_smooth.differentiable (by simp) x) (fun x _ => hD x)
    (mem_univ t) (mem_univ s)
  rw [keep, keep, sub_sub_sub_cancel_left, abs_sub_comm]
  exact hh

private def mask (R : ℝ) (x : Point) : ℝ := keep (R*x.1) * keep (R*x.2)

private theorem mask_bounds (R : ℝ) (x : Point) : 0 ≤ mask R x ∧ mask R x ≤ 1 :=
  ⟨mul_nonneg (keep_bounds _).1 (keep_bounds _).1,
    (mul_le_of_le_one_left (keep_bounds _).1 (keep_bounds _).2).trans (keep_bounds _).2⟩

/-- The removed strips are unbounded. Each cutoff factor is the pullback
of a function of temperate growth on the line. -/
private theorem mask_rapid (hf : Rapid f) (R : ℝ) : Rapid (fun x => mask R x * f x) := by
  have hk : Function.HasTemperateGrowth keep :=
    (Function.HasTemperateGrowth.const (1:ℝ)).sub (bump_compact.hasTemperateGrowth bump_smooth)
  have hm : Function.HasTemperateGrowth (mask R) :=
    (hk.comp (R • ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth).mul
      (hk.comp (R • ContinuousLinearMap.snd ℝ ℝ ℝ).hasTemperateGrowth)
  let g := SchwartzMap.smulLeftCLM ℝ (mask R) hf.schwartz
  have hg : (⇑g) = fun x => mask R x * f x :=
    SchwartzMap.smulLeftCLM_apply hm hf.schwartz
  rw [← hg]
  refine ⟨g.smooth', fun k n => ?_⟩
  exact ⟨_, fun x => SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (k,n)) le_rfl le_rfl g x⟩

private theorem masked_increment (hR : 0 < R)
    (hl : ∀ s t : ℝ, |keep s - keep t| ≤ D * |s-t|) {a b u v t : ℝ}
    (ht : 0 ≤ t ∧ t ≤ 1) (hu : |u| ≤ A) (hd : |a| * |u-v| ≤ K * |b-a|) :
    |keep (R*b)*t*u - keep (R*a)*t*v| ≤ (2*K + D*A)*R * |b-a| := by
  have hn : |keep (R*a) * (u-v)| ≤ 2 * R * (K * |b-a|) := by
    rw [abs_mul, abs_of_nonneg (keep_bounds _).1]
    have hk := keep_small (R*a)
    rw [abs_mul, abs_of_pos hR, ← mul_assoc] at hk
    refine (mul_le_mul_of_nonneg_right hk (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hp : |(keep (R*b)-keep (R*a))*u| ≤ D * (R*|b-a|) * A := by
    have hc := hl (R*b) (R*a)
    rw [← mul_sub, abs_mul, abs_of_pos hR] at hc
    rw [abs_mul]
    exact mul_le_mul hc hu (abs_nonneg _) ((abs_nonneg _).trans hc)
  rw [show keep (R*b)*t*u - keep (R*a)*t*v =
    t * (keep (R*a) * (u-v) + (keep (R*b)-keep (R*a))*u) by ring, abs_mul,
    abs_of_nonneg ht.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans ?_
  exact (abs_add_le _ _).trans ((add_le_add hn hp).trans_eq (by ring))

/-- The cost before normalization is additive in the amplitude and the
relative increment bound. Both axes use the same cutoff function. -/
theorem relative_cut_additive : ∃ D : ℝ, 0 ≤ D ∧
    ∀ {f : Field} {A K R : ℝ}, Rapid f → 0 ≤ A → 0 ≤ K → 0 < R →
    (∀ x, |f x| ≤ A) → Relative f K →
    ∃ g : Field, Rapid g ∧ (∀ x, |g x| ≤ A) ∧
      (∀ x, ‖fderiv ℝ g x‖ ≤ 2 * (2*K + D*A) * R) ∧
      (∀ x, |f x - g x| ≤ |f x|) ∧
      ∀ x, R⁻¹ ≤ |x.1| → R⁻¹ ≤ |x.2| → f x = g x := by
  obtain ⟨D, hD, hl⟩ := keep_lip
  refine ⟨D, hD, ?_⟩
  intro f A K R hf hA hK hR hb hrel
  let g : Field := fun x => mask R x * f x
  let B := (2*K + D*A)*R
  have hB : 0 ≤ B := by unfold B; positivity
  have hg : LipschitzWith (⟨2 * (2*K + D*A) * R, by positivity⟩ : ℝ≥0) g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    have h₁ : |g x - g (y.1,x.2)| ≤ B * |x.1-y.1| := by
      have hh := hrel.1 y.1 x.2 (x.1-y.1)
      rw [add_sub_cancel] at hh
      exact masked_increment hR hl (keep_bounds (R*x.2)) (hb x) hh
    have h₂ : |g (y.1,x.2) - g y| ≤ B * |x.2-y.2| := by
      have hh := hrel.2 y.1 y.2 (x.2-y.2)
      rw [add_sub_cancel] at hh
      unfold g mask
      dsimp only
      rw [mul_comm (keep (R*y.1)), mul_comm (keep (R*y.1))]
      exact masked_increment hR hl (keep_bounds (R*y.1)) (hb _) hh
    refine (abs_sub_le _ (g (y.1,x.2)) _).trans ((add_le_add h₁ h₂).trans ?_)
    exact (add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (x-y)) hB)
      (mul_le_mul_of_nonneg_left (norm_snd_le (x-y)) hB)).trans_eq (by
        change B * ‖x-y‖ + B * ‖x-y‖ = 2 * (2*K + D*A) * R * ‖x-y‖
        unfold B
        ring)
  refine ⟨g, mask_rapid hf R, ?_, fun x => norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hg, ?_, ?_⟩
  · intro x
    obtain ⟨hn, hm⟩ := mask_bounds R x
    rw [show g x = mask R x * f x from rfl, abs_mul, abs_of_nonneg hn]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (hb x)
  · intro x
    obtain ⟨hn, hm⟩ := mask_bounds R x
    rw [show f x - g x = (1-mask R x)*f x by unfold g; ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hm)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hn)
  · intro x hx hy
    simp only [g, mask, keep_large hR hx, keep_large hR hy, one_mul]

/-- The normalized relative cutoff estimate, with a universal constant. -/
theorem relative_cut : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {f : Field} {A K R : ℝ}, Rapid f → 1 ≤ A → 1 ≤ K → 1 ≤ R →
    (∀ x, |f x| ≤ A) → Relative f K →
    ∃ g : Field, Rapid g ∧ (∀ x, |g x| ≤ A) ∧
      (∀ x, ‖fderiv ℝ g x‖ ≤ C * A * K * R) ∧
      (∀ x, |f x - g x| ≤ |f x|) ∧
      ∀ x, R⁻¹ ≤ |x.1| → R⁻¹ ≤ |x.2| → f x = g x := by
  obtain ⟨D, hD, hc⟩ := relative_cut_additive
  refine ⟨2 * (2+D), by linarith, ?_⟩
  intro f A K R hf hA hK hR hb hrel
  have hA' := zero_le_one.trans hA
  have hK' := zero_le_one.trans hK
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨g, hg, hgb, hgd, hrest⟩ := hc hf hA' hK' hR' hb hrel
  refine ⟨g, hg, hgb, fun x => (hgd x).trans ?_, hrest⟩
  have hk := le_mul_of_one_le_left hK' hA
  have ha := le_mul_of_one_le_right hA' hK
  have hsum : 2*K + D*A ≤ (2+D) * (A*K) := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hk (by norm_num))
      (mul_le_mul_of_nonneg_left ha hD)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum
    (by norm_num : (0:ℝ) ≤ 2)) hR'.le).trans_eq (by ring)

end LogEuler.Plane.Feed
