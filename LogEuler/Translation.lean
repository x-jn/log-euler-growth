/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Single
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Translation of the exact velocity law and of the horizontal strain identity. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Real
open scoped ContDiff
namespace LogEuler.Plane

variable {f : Field} {m : ℝ → ℝ} {u : Point → Point}

private theorem translate_bound {a b : ℕ} {C : ℝ}
    (h : ∀ y : Point, (1 + ‖y‖) ^ a * ‖iteratedFDeriv ℝ b f y‖ ≤ C) (x z : Point) :
    (1 + ‖z‖) ^ a * ‖iteratedFDeriv ℝ b (fun w => f (x + w)) z‖ ≤ (1 + ‖x‖) ^ a * C := by
  have hz : ‖z‖ ≤ ‖x + z‖ + ‖x‖ := by
    simpa using norm_sub_le (x + z) x
  have hw : 1 + ‖z‖ ≤ (1 + ‖x‖) * (1 + ‖x + z‖) := by
    linarith [mul_nonneg (norm_nonneg x) (norm_nonneg (x + z))]
  rw [iteratedFDeriv_comp_add_left]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw a)
    (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

theorem Rapid.translate (hf : Rapid f) (x : Point) : Rapid (fun z => f (x + z)) := by
  refine ⟨hf.1.comp (contDiff_const.add contDiff_id), fun a b => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 a b
  exact ⟨(1 + ‖x‖) ^ a * C, translate_bound hC x⟩

private theorem phase_integrable (hf : Integrable f) (k : Point) :
    Integrable (fun y => f y * cos (dot k y)) ∧
    Integrable (fun y => -(f y * sin (dot k y))) := by
  have hd : Continuous (fun y => dot k y) := by unfold dot; fun_prop
  exact ⟨hf.mul_bdd (continuous_cos.comp hd).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa using abs_cos_le_one (dot k y)),
    (hf.mul_bdd (continuous_sin.comp hd).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa using abs_sin_le_one (dot k y))).neg⟩

/-- Combining the two real Fourier components leaves only the phase difference. -/
theorem wave_phase (hf : Integrable f) (m : ℝ → ℝ) (x k : Point) :
    wave m f x k = (∫ y, f y * sin (dot k y - dot k x)) • drift m k := by
  obtain ⟨hc, hs⟩ := phase_integrable hf k
  simp only [wave, transform]
  rw [← integral_mul_const, ← integral_mul_const,
    ← integral_add (hc.mul_const _) (hs.mul_const _), ← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [sin_sub]
  ring

local instance : Measure.IsAddLeftInvariant (volume : Measure Point) := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

theorem wave_translate (hf : Integrable f) (m : ℝ → ℝ) (x z k : Point) :
    wave m (fun y => f (x + y)) z k = wave m f (x + z) k := by
  rw [wave_phase (hf.comp_add_left x), wave_phase hf]
  congr 1
  conv_rhs => rw [← integral_add_left_eq_self _ x]
  apply integral_congr_ae
  filter_upwards with y
  rw [show dot k (x + y) - dot k (x + z) = dot k y - dot k z by simp [dot]; ring]

/-- Translation covariance needs no growth or continuity hypothesis on the symbol. -/
theorem Velocity.translate_of_integrable (hv : Velocity m f u) (x : Point) :
    Velocity m (fun z => f (x + z)) (fun z => u (x + z)) := by
  refine ⟨hv.1.comp_add_left x, phase_integrable (hv.1.comp_add_left x), fun z => ?_⟩
  rw [funext (wave_translate hv.1 m x z)]
  exact hv.2.2 (x + z)

theorem Velocity.translate (hv : Velocity m f u) (hf : Rapid f) (x : Point) :
    Velocity m (fun z => f (x + z)) (fun z => u (x + z)) :=
  ⟨(hf.translate x).integrable, (hv.translate_of_integrable x).2⟩

/-- The original Fourier compression, evaluated at an arbitrary spatial base point. -/
theorem Velocity.translated_compression (hv : Velocity single f u) (hf : Rapid f) (x : Point) :
    -(fderiv ℝ u x (1, 0)).1 = compression (fun z => f (x + z)) := by
  have h := (hv.translate hf x).fderiv_horizontal (hf.translate x).moments
  rw [fderiv_comp_add_left, add_zero] at h
  exact neg_eq_iff_eq_neg.mpr h

/-- The full solution predicate is invariant under a fixed spatial translation,
including the uniform-in-time seminorms and the endpoint transport identities. -/
theorem Closed.translate {T : ℝ} {θ : History} {v : ℝ → Point → Point} (h : Closed m f T θ v)
    (x : Point) : Closed m (fun z => f (x + z)) T (fun t z => θ t (x + z))
      (fun t z => v t (x + z)) := by
  let S : ℝ × Point → ℝ × Point := fun p => (p.1, x + p.2)
  have hd : ContDiff ℝ ∞ S := contDiff_fst.prodMk (contDiff_const.add contDiff_snd)
  have hs : MapsTo S (Icc 0 T ×ˢ (univ : Set Point)) (Icc 0 T ×ˢ univ) :=
    fun _ hp => ⟨hp.1, mem_univ _⟩
  refine ⟨h.1, congrArg (fun g : Field => fun z => g (x + z)) h.2.1,
    h.2.2.1.comp hd.contDiffOn hs, h.2.2.2.1.comp hd.contDiffOn hs, ?_, ?_⟩
  · intro a b
    obtain ⟨C, hC⟩ := h.2.2.2.2.1 a b
    exact ⟨(1 + ‖x‖) ^ a * C, fun t ht => translate_bound (hC t ht) x⟩
  · intro t ht
    obtain ⟨hθ, hv, he⟩ := h.2.2.2.2.2 t ht
    refine ⟨hθ.comp (contDiff_const.add contDiff_id), hv.translate_of_integrable x, fun z => ?_⟩
    rw [fderiv_comp_add_left]
    exact he (x + z)

end LogEuler.Plane
