/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Dipole.Stream

/-! Velocity convolutions and cancellation of self-interaction. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
namespace LogEuler.Plane.Dipole

open Steady

variable {A : ℝ} {f g : Field}

theorem Test.vel_integrable (hf : Test f) (x : Point) :
    Integrable (fun z => f (x-z) • singleKernel z) :=
  singleKernel_pair_integrable hf.rapid x

theorem Test.vel_alt (hf : Test f) (x : Point) :
    vel f x = ∫ z, f z • singleKernel (x-z) := by
  have hi := hf.vel_integrable x
  unfold vel
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  have hm := Measure.measurePreserving_sub_left ((volume : Measure ℝ).prod volume) x
  have he := integral_map hm.aemeasurable (hi.aestronglyMeasurable.mono_measure hm.map_eq.le)
  simpa only [hm.map_eq, sub_sub_cancel] using he

theorem Test.vel_alt_integrable (hf : Test f) (x : Point) :
    Integrable (fun z => f z • singleKernel (x-z)) := by
  have hi := hf.vel_integrable x
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  simpa only [sub_sub_cancel] using hi.comp_sub_left x

private theorem vel_majorant (ha : ∀ z, |f z| ≤ A) (x z : Point) :
    ‖f (x-z) • singleKernel z‖ ≤ A * ‖singleKernel z‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ha _) (norm_nonneg _)

theorem Test.vel_continuous (hf : Test f) : Continuous (vel f) := by
  obtain ⟨A, _, ha⟩ := hf.bound
  exact continuous_of_dominated (F := fun x z => f (x-z) • singleKernel z)
    (fun x => (hf.vel_integrable x).aestronglyMeasurable)
    (fun x => Eventually.of_forall (vel_majorant ha x))
    (singleKernel_integrable.norm.const_mul A)
    (Eventually.of_forall fun z => (hf.continuous.comp
      (continuous_id.sub continuous_const)).smul continuous_const)

theorem Test.vel_bound (hf : Test f) (ha : ∀ z, |f z| ≤ A) (x : Point) :
    ‖vel f x‖ ≤ A * ∫ z, ‖singleKernel z‖ := by
  rw [vel, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono (hf.vel_integrable x).norm
    (singleKernel_integrable.norm.const_mul A) (vel_majorant ha x))

theorem vel_add (hf : Test f) (hg : Test g) : vel (f + g) = vel f + vel g := by
  funext x
  simp only [vel, Pi.add_apply, add_smul]
  exact integral_add (hf.vel_integrable x) (hg.vel_integrable x)

theorem vel_sub (hf : Test f) (hg : Test g) : vel (f - g) = vel f - vel g := by
  funext x
  simp only [vel, Pi.sub_apply, sub_smul]
  exact integral_sub (hf.vel_integrable x) (hg.vel_integrable x)

private def interaction (f : Field) (x z : Point) :=
  f (x-z) • f x • singleKernel z

private theorem interaction_integrable (hf : Test f) :
    Integrable (Function.uncurry (interaction f)) (volume.prod volume) := by
  obtain ⟨A, _, ha⟩ := hf.bound
  have hc : Continuous (fun p : Point × Point => f (p.1-p.2)) :=
    hf.continuous.comp (continuous_fst.sub continuous_snd)
  exact (hf.integrable.smul_prod singleKernel_integrable).bdd_smul A hc.aestronglyMeasurable
    (Eventually.of_forall fun p => ha _)

private theorem interaction_eq (f : Field) (x : Point) :
    (∫ z, interaction f x z) = f x • vel f x := by
  simp_rw [interaction, smul_comm (f (_ - _)) (f x), integral_smul]
  rfl

private theorem interaction_odd (f : Field) (z : Point) :
    (∫ x, interaction f x (-z)) = -(∫ x, interaction f x z) := by
  rw [Measure.volume_eq_prod ℝ ℝ, ← integral_sub_right_eq_self (fun x => interaction f x (-z)) z,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  simp only [interaction, sub_neg_eq_add, sub_add_cancel, singleKernel_odd, smul_neg]
  rw [smul_comm]

private theorem self_integrable (hf : Test f) : Integrable (fun z => f z • vel f z) := by
  have hi := (interaction_integrable hf).integral_prod_left
  simpa only [Function.uncurry_apply_pair, interaction_eq] using hi

/-- The autocorrelation in the separation variable is even. The odd kernel
then cancels the full self-interaction, with Fubini justified absolutely. -/
theorem vel_skew (hf : Test f) : (∫ z, f z • vel f z) = 0 := by
  simp_rw [← interaction_eq]
  rw [integral_integral_swap (interaction_integrable hf)]
  apply neg_eq_self.mp
  rw [← integral_neg]
  simp_rw [← interaction_odd]
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact integral_neg_eq_self (fun z => ∫ x, interaction f x z ∂(volume.prod volume)) _

theorem vel_skew_fst (hf : Test f) : (∫ z, f z * (vel f z).1) = 0 := by
  have he : (∫ z, f z * (vel f z).1) = (∫ z, f z • vel f z).1 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm (self_integrable hf)
  rw [he, vel_skew hf, Prod.fst_zero]

theorem vel_skew_snd (hf : Test f) : (∫ z, f z * (vel f z).2) = 0 := by
  have he : (∫ z, f z * (vel f z).2) = (∫ z, f z • vel f z).2 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm (self_integrable hf)
  rw [he, vel_skew hf, Prod.snd_zero]

end LogEuler.Plane.Dipole
