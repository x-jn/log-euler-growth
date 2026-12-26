/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Steady.Heat
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiating the bounded-field heat average in space. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Steady

private def backRot : Point →L[ℝ] (Point →L[ℝ] ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) -
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem green_deriv {h : ℝ} (hh : 0 < h) (c : ℝ) (x y : Point) :
    HasFDerivAt (fun w => c * green h (w - y))
      (backRot (c • velocityHeat h (x-y))) x := by
  have H := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub_const y.1).pow 2
  have L := ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).sub_const y.2).pow 2
  have hd := (((((H.add L).neg.mul_const (4 * h)⁻¹).exp).mul_const
      (4 * π * h)⁻¹).const_mul c)
  simp only [green, div_eq_mul_inv, sq, Prod.fst_sub, Prod.snd_sub]
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro z
  simp [backRot, velocityHeat, sq, div_eq_mul_inv]
  field_simp
  ring

private theorem gaussian_absorb {h : ℝ} (hh : 0 < h) (z : Point) :
    ‖(z.2, -z.1)‖ ≤ (8*h + 1) * exp (sq z / (8*h)) := by
  have e := Real.add_one_le_exp (sq z / (8*h))
  have hz : 0 ≤ sq z := by unfold sq; positivity
  have E : sq z + 1 ≤ (8*h+1) * exp (sq z/(8*h)) := by
    have e' : sq z + 8*h ≤ 8*h * exp (sq z/(8*h)) := by
      convert mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 8*h) using 1
      field_simp
    have e0 : 1 ≤ exp (sq z/(8*h)) := by
      exact one_le_exp (by positivity)
    nlinarith
  refine le_trans ?_ E
  rw [Prod.norm_def, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
  unfold sq
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [sq_nonneg (z.1 - 1), sq_nonneg (z.1 + 1),
      sq_nonneg (z.2 - 1), sq_nonneg (z.2 + 1)]

private def warmFactor (h : ℝ) : ℝ :=
  (8*h + 1) * exp (1/(4*h)) * (4 * π * (4*h)) / (8 * π * h^2)

private theorem velocityHeat_local {h : ℝ} (hh : 0 < h) {x w : Point}
    (hw : w ∈ Metric.ball x 1) (y : Point) :
    ‖velocityHeat h (w-y)‖ ≤ warmFactor h * green (4*h) (x-y) := by
  have hd : ‖w-x‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hw).le
  have hs : sq (x-y) ≤ 2 * sq (w-y) + 4 := by
    have h1 := (norm_fst_le (w-x)).trans hd
    have h2 := (norm_snd_le (w-x)).trans hd
    simp only [sq, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at h1 h2 ⊢
    have h1' := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2' := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at h1' h2'
    nlinarith [sq_nonneg ((w.1-y.1) + (w.1-x.1)), sq_nonneg ((w.2-y.2) + (w.2-x.2))]
  have he : exp (-sq (w-y) / (4*h)) * exp (sq (w-y)/(8*h)) ≤
      exp (1/(4*h)) * exp (-sq (x-y)/(4*(4*h))) := by
    rw [← exp_add, ← exp_add, exp_le_exp]
    field_simp
    linarith
  rw [velocityHeat, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ _ * ((8*h+1) * exp (sq (w-y)/(8*h))) :=
      mul_le_mul_of_nonneg_left (gaussian_absorb hh (w-y)) (by positivity)
    _ = (8*h+1)/(8*π*h^2) *
        (exp (-sq (w-y)/(4*h)) * exp (sq (w-y)/(8*h))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ (8*h+1)/(8*π*h^2))).trans_eq (by unfold warmFactor green; field_simp)

/-- The rotated spatial derivative of a heat average of a bounded measurable
field is the average against the rotated heat gradient. -/
theorem warm_deriv {g : Field} (hg : Bdd g) {h : ℝ} (hh : 0 < h) (x : Point) :
    DifferentiableAt ℝ (warm h g) x ∧
    rot (warm h g) x = ∫ y, g y • velocityHeat h (x-y) := by
  let v := fun w y : Point => g y • velocityHeat h (w-y)
  let F := fun w y : Point => g y * green h (w-y)
  let b := fun y : Point => warmFactor h * green (4*h) (x-y)
  have hi : Integrable b := by
    have h0 := (green_mass (show 0 < 4*h by positivity)).1
    rw [Measure.volume_eq_prod ℝ ℝ] at h0 ⊢
    exact (h0.comp_sub_left x).const_mul _
  have hm : AEStronglyMeasurable (v x) volume := by
    exact hg.1.aestronglyMeasurable.smul
      (show Continuous (fun y => velocityHeat h (x-y)) by
        unfold velocityHeat sq; fun_prop).aestronglyMeasurable
  have hb : ∀ y w : Point, w ∈ Metric.ball x 1 → ‖v w y‖ ≤ b y := by
    intro y w hw
    unfold v
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg.2 y)).trans (velocityHeat_local hh hw y)
  have hv : Integrable (v x) :=
    hi.mono' hm (Eventually.of_forall fun y => hb y x (Metric.mem_ball_self zero_lt_one))
  have hd : HasFDerivAt (warm h g) (∫ y, backRot (v x y)) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := F) (F' := fun w y => backRot (v w y))
      (bound := fun y => ‖backRot‖ * b y)
      (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun w => (warm_integrable hg hh w).aestronglyMeasurable)
      (warm_integrable hg hh x)
      (backRot.continuous.comp_aestronglyMeasurable hm)
      (Eventually.of_forall fun y w hw =>
         (backRot.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb y w hw) (norm_nonneg _)))
      (hi.const_mul _)
      (Eventually.of_forall fun y w _ => green_deriv hh (g y) w y)
  rw [backRot.integral_comp_comm hv] at hd
  refine ⟨hd.differentiableAt, ?_⟩
  rw [rot, hd.fderiv]
  change (-(backRot (∫ y, v x y)) (0,1), (backRot (∫ y, v x y)) (1,0)) = ∫ y, v x y
  simp [backRot]

end LogEuler.Plane.Steady
