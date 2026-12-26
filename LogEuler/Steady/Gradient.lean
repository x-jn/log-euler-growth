/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Steady.WarmDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation under the single-logarithm heat mixture. The integrable
majorant is independent of the evaluation point and uses only the uniform
amplitude bound of the scalar. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
namespace LogEuler.Plane.Steady

variable {g : Field} {p : Point}

/-- Recover the spatial differential from its rotated gradient. -/
def unrot : Point →L[ℝ] (Point →L[ℝ] ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) -
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem unrot_apply (v w : Point) : unrot v w = v.2 * w.1 - v.1 * w.2 := rfl

theorem unrot_rot (f : Field) (x : Point) : unrot (rot f x) = fderiv ℝ f x := by
  apply ContinuousLinearMap.ext
  intro v
  have he : v.1 • ((1,0) : Point) + v.2 • ((0,1) : Point) = v := by ext <;> simp
  rw [unrot_apply]
  calc
    _ = fderiv ℝ f x (v.1 • ((1,0) : Point) + v.2 • ((0,1) : Point)) := by
      simp only [rot, map_add, map_smul, smul_eq_mul]
      ring
    _ = _ := by rw [he]

private def pair (g : Field) (x p z : Point) : Point :=
  g (x-z) • exp (-p.2) • velocityHeat (p.1*p.2) z

private theorem slice_bound (hg : Bdd g) (hp : p ∈ mixDomain) (x : Point) :
    Integrable (pair g x p) ∧ (∫ z, ‖pair g x p z‖) ≤ exp (-p.2) * (2 / √(p.1*p.2)) := by
  obtain ⟨hi,hb⟩ := velocityHeat_l1 (mul_pos hp.1.1 hp.2)
  have hm : Measurable (fun z : Point => g (x-z)) :=
    hg.1.comp (measurable_const.sub measurable_id)
  have hi' : Integrable (pair g x p) :=
    (hi.smul (exp (-p.2))).bdd_smul 1 hm.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hg.2 _)
  refine ⟨hi', ?_⟩
  calc
    _ ≤ ∫ z, exp (-p.2) * ‖velocityHeat (p.1*p.2) z‖ := by
      apply integral_mono hi'.norm (hi.norm.const_mul _)
      intro z
      change ‖pair g x p z‖ ≤ exp (-p.2) * ‖velocityHeat (p.1*p.2) z‖
      rw [pair, norm_smul, norm_smul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (by positivity) (hg.2 _)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hb (exp_pos _).le

private theorem pair_joint (hg : Bdd g) (x : Point) :
    Integrable (Function.uncurry (pair g x)) ((volume.restrict mixDomain).prod volume) := by
  have hm : Measurable (fun q : Point × Point => g (x-q.2)) :=
    hg.1.comp (measurable_const.sub measurable_snd)
  have hs : AEStronglyMeasurable (Function.uncurry (pair g x))
      ((volume.restrict mixDomain).prod volume) := by
    have hk : Measurable (fun q : Point × Point =>
        exp (-q.1.2) • velocityHeat (q.1.1*q.1.2) q.2) := by unfold velocityHeat sq; fun_prop
    exact (hm.smul hk).aestronglyMeasurable
  refine (integrable_prod_iff hs).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp using
      (slice_bound hg hp x).1
  refine mix_norm_integrable.integrable.mono' hs.norm.integral_prod_right' ?_
  filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (slice_bound hg hp x).2

/-- Absolute convergence for bounded data, including those without decay. -/
theorem vel_convolution_integrable (hg : Bdd g) (x : Point) :
    Integrable (fun z => g (x-z) • singleKernel z) := by
  have hm : Measurable (fun z : Point => g (x-z)) :=
    hg.1.comp (measurable_const.sub measurable_id)
  exact singleKernel_integrable.bdd_smul 1 hm.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hg.2 _)

private theorem pair_velocity (hg : Bdd g) (x : Point) :
    (∫ p in mixDomain, ∫ z, pair g x p z) = vel g x := by
  calc
    _ = ∫ z, ∫ p in mixDomain, pair g x p z := integral_integral_swap (pair_joint hg x)
    _ = _ := by simp_rw [pair, integral_smul]; rfl

private theorem reflect (F : Point → Point) (x : Point) :
    (∫ z, F (x-z)) = ∫ y, F y := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact integral_sub_left_eq_self F _ x

private theorem slice_deriv (hg : Bdd g) (hp : p ∈ mixDomain) (x : Point) :
    HasFDerivAt (fun y => exp (-p.2) * warm (p.1*p.2) g y)
      (unrot (∫ z, pair g x p z)) x := by
  obtain ⟨hd,hr⟩ := warm_deriv hg (mul_pos hp.1.1 hp.2) x
  have he : (∫ z, pair g x p z) = exp (-p.2) • rot (warm (p.1*p.2) g) x := by
    rw [hr, ← reflect (fun y => g y • velocityHeat (p.1*p.2) (x-y)) x, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with z
    rw [pair, sub_sub_cancel, smul_comm]
  rw [he, map_smul, unrot_rot]
  exact hd.hasFDerivAt.const_smul (exp (-p.2))

private theorem stream_gradient (hg : Bdd g) (x : Point) :
    HasFDerivAt (stream g) (unrot (vel g x)) x := by
  have hi : IntegrableOn (fun p => ∫ z, pair g x p z) mixDomain :=
    (pair_joint hg x).integral_prod_left
  rw [← pair_velocity hg x, ← unrot.integral_comp_comm hi.integrable]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun (y p : Point) => exp (-p.2) * warm (p.1*p.2) g y)
    (F' := fun (y p : Point) => unrot (∫ z, pair g y p z))
    (bound := fun p : Point => ‖unrot‖ * (exp (-p.2) * (2 / √(p.1*p.2))))
    univ_mem
    (Eventually.of_forall fun y => (stream_integrable hg y).integrable.aestronglyMeasurable)
    (stream_integrable hg x).integrable
    (unrot.integrable_comp hi.integrable).aestronglyMeasurable ?_
    (mix_norm_integrable.integrable.const_mul _) ?_
  · filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp y _
    exact (unrot.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_integral_le_integral_norm _).trans (slice_bound hg hp y).2) (norm_nonneg _))
  filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp y _ using
    slice_deriv hg hp y

/-- For bounded measurable data the heat-mixture stream is differentiable,
and its rotated gradient is the absolutely convergent velocity convolution. -/
theorem stream_deriv (hg : Bdd g) : Differentiable ℝ (stream g) ∧ rot (stream g) = vel g := by
  refine ⟨fun x => (stream_gradient hg x).differentiableAt, ?_⟩
  funext x
  rw [rot, (stream_gradient hg x).fderiv]
  simp [unrot_apply]

end LogEuler.Plane.Steady
