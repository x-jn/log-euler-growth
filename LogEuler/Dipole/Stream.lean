/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Dipole.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Heat averages and the stream function for compact smooth test fields. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace LogEuler.Plane.Dipole

open Steady

variable {A B h : ℝ} {f g : Field}

theorem Test.bound (hf : Test f) : ∃ C : ℝ, 0 < C ∧ ∀ z, |f z| ≤ C := by
  obtain ⟨C, h⟩ := hf.cpt.exists_bound_of_continuous hf.continuous
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun z => (h z).trans (le_max_right _ _)⟩

private theorem normalize (hf : Test f) : ∃ C : ℝ, ∃ g : Field, Bdd g ∧ f = C • g := by
  obtain ⟨C, hC, hb⟩ := hf.bound
  refine ⟨C, C⁻¹ • f, ⟨measurable_const.smul hf.continuous.measurable, ?_⟩,
    (smul_inv_smul₀ hC.ne' f).symm⟩
  intro z
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hC), inv_mul_le_iff₀ hC,
    mul_one]
  exact hb z

private theorem warm_scale (a : ℝ) (f : Field) (h : ℝ) (x : Point) :
    warm h (a • f) x = a * warm h f x := by
  simp only [warm, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem stream_smul (a : ℝ) (f : Field) : stream (a • f) = a • stream f := by
  funext x
  simp only [stream, warm_scale, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (exp _) a, integral_const_mul]

theorem Test.warm_integrable (hf : Test f) (hh : 0 < h) (x : Point) :
    Integrable (fun y => f y * green h (x-y)) := by
  obtain ⟨C, g, hg, rfl⟩ := normalize hf
  simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using
    (Steady.warm_integrable hg hh x).const_mul C

theorem Test.warm_abs (hf : Test f) (hB : ∀ z, |f z| ≤ B) (hh : 0 < h) (x : Point) :
    |warm h f x| ≤ B := by
  obtain ⟨hi, he⟩ := green_mass hh
  have hm (y : Point) : ‖f y * green h (x-y)‖ ≤ B * green h (x-y) := by
    have hp : 0 ≤ green h (x-y) := by unfold green; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (hB y) hp
  have hw := hf.warm_integrable hh x
  rw [warm, ← Real.norm_eq_abs]
  rw [Measure.volume_eq_prod ℝ ℝ] at hi he hw ⊢
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hw.norm ((hi.comp_sub_left x).const_mul B) hm).trans_eq ?_)
  rw [integral_const_mul, integral_sub_left_eq_self, he, mul_one]

theorem Test.stream_integrable (hf : Test f) (x : Point) :
    IntegrableOn (fun p : Point => exp (-p.2) * warm (p.1*p.2) f x) mixDomain := by
  obtain ⟨C, g, hg, rfl⟩ := normalize hf
  simp_rw [warm_scale, mul_left_comm (exp _) C]
  exact (Steady.stream_integrable hg x).integrable.const_mul C

private theorem unit_mass : (∫ p in mixDomain, exp (-p.2)) = 1 := by
  unfold mixDomain
  rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ mix_integrable]
  simp only [integral_exp_neg_Ioi]
  simp [Real.volume_real_Ioo]

theorem Test.stream_abs (hf : Test f) (hB : ∀ z, |f z| ≤ B) (x : Point) :
    |stream f x| ≤ B := by
  rw [stream, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (mix_integrable.integrable.mul_const B) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hf.warm_abs hB (mul_pos hp.1.1 hp.2) x) (exp_pos _).le
  rw [integral_mul_const, unit_mass, one_mul]

private theorem vel_scale (a : ℝ) (f : Field) (x : Point) :
    vel (a • f) x = a • vel f x := by
  simp only [vel, Pi.smul_apply, smul_eq_mul, mul_smul, integral_smul]

/-- The same differential as for the unit ball of bounded fields, with no
amplitude restriction on a test field. -/
theorem Test.stream_deriv (hf : Test f) (x : Point) :
    HasFDerivAt (stream f) (unrot (vel f x)) x := by
  obtain ⟨C, g, hg, rfl⟩ := normalize hf
  obtain ⟨hd, hr⟩ := Steady.stream_deriv hg
  rw [stream_smul, vel_scale, map_smul, ← hr, unrot_rot]
  exact (hd x).hasFDerivAt.const_smul C

theorem Test.stream_continuous (hf : Test f) : Continuous (stream f) :=
  continuous_iff_continuousAt.mpr fun x => (hf.stream_deriv x).continuousAt

theorem stream_add (hf : Test f) (hg : Test g) : stream (f + g) = stream f + stream g := by
  funext x
  rw [Pi.add_apply, stream, stream, stream, ← integral_add (hf.stream_integrable x).integrable
    (hg.stream_integrable x).integrable]
  refine setIntegral_congr_fun measurableSet_mixDomain ?_
  intro p hp
  have hh := mul_pos hp.1.1 hp.2
  dsimp only
  rw [← mul_add, warm, warm, warm, ← integral_add (hf.warm_integrable hh x)
    (hg.warm_integrable hh x)]
  simp only [Pi.add_apply, add_mul]

theorem stream_sub (hf : Test f) (hg : Test g) : stream (f - g) = stream f - stream g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, stream_add hf (hg.smul (-1)), stream_smul,
    neg_one_smul, sub_eq_add_neg]

private theorem warm_shift (a : Point) (f : Field) (h : ℝ) (x : Point) :
    warm h (shift a f) x = warm h f (x-a) := by
  rw [warm, warm, Measure.volume_eq_prod ℝ ℝ,
    ← integral_sub_right_eq_self (fun y => f y * green h (x-a-y)) a]
  simp only [shift, sub_sub_sub_cancel_right]

theorem stream_shift (a : Point) (f : Field) : stream (shift a f) = shift a (stream f) := by
  funext x
  simp only [stream, warm_shift, shift]

private theorem warm_refl (f : Field) (h : ℝ) (x : Point) :
    warm h (refl f) x = warm h f (mirror x) := by
  rw [warm, warm, ← integral_mirror (fun z => f z * green h (mirror x - z))]
  apply integral_congr_ae
  filter_upwards with z
  have he : sq (mirror x - mirror z) = sq (x-z) := by
    simp only [sq, Prod.fst_sub, Prod.snd_sub, mirror]
    ring
  simp only [green, he, refl]

theorem stream_refl (f : Field) : stream (refl f) = refl (stream f) := by
  funext x
  simp only [stream, warm_refl, refl]

theorem Cap.warm_nonneg (hf : Cap A f) (hh : 0 < h) (x : Point) : 0 ≤ warm h f x := by
  refine integral_nonneg fun y => mul_nonneg (hf.nn y) ?_
  unfold green
  positivity

theorem Cap.stream_nonneg (hf : Cap A f) (x : Point) : 0 ≤ stream f x := by
  refine setIntegral_nonneg measurableSet_mixDomain fun p hp =>
    mul_nonneg (exp_pos _).le (hf.warm_nonneg (mul_pos hp.1.1 hp.2) x)

end LogEuler.Plane.Dipole
