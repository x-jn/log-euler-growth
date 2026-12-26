/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Stability.Core

/-! Linear speed bounds for compactly supported scalars at arbitrary amplitude. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace LogEuler.Plane

variable {f : Field} {u : Point → Point} {m P : ℝ → ℝ}

theorem Rapid.const_smul (hf : Rapid f) (c : ℝ) : Rapid (c • f) := by
  refine ⟨hf.1.const_smul c, ?_⟩
  intro a b
  obtain ⟨C, hC⟩ := hf.2 a b
  refine ⟨‖c‖ * C, fun x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (hf.1.contDiffAt.of_le (by simp)),
    norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

/-- Scalar multiplication respects the real Fourier prescription, including
both integrability requirements at every frequency. -/
theorem Velocity.const_smul (hv : Velocity m f u) (c : ℝ) :
    Velocity m (c • f) (c • u) := by
  have hc (k : Point) : (fun x => (c • f) x * cos (dot k x)) =
      fun x => c * (f x * cos (dot k x)) := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hs (k : Point) : (fun x => -((c • f) x * sin (dot k x))) =
      fun x => c * -(f x * sin (dot k x)) := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_neg]
  have ht (k : Point) : transform (c • f) k = c • transform f k := by
    unfold transform
    rw [hc, hs, integral_const_mul, integral_const_mul]
    rfl
  have hw (x : Point) : wave m (c • f) x = fun k => c • wave m f x k := by
    funext k
    simp only [wave, ht, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_smul]
    congr 1
    ring
  refine ⟨hv.1.smul c, ?_, ?_⟩
  · intro k
    rw [hc, hs]
    exact ⟨(hv.2.1 k).1.const_mul c, (hv.2.1 k).2.const_mul c⟩
  intro x
  obtain ⟨hi, he⟩ := hv.2.2 x
  rw [hw]
  refine ⟨hi.smul c, ?_⟩
  rw [Pi.smul_apply, he, integral_smul, smul_comm c]

/-- The product norm makes the support ball a square of area `4 R²`. -/
private theorem unit_mass {R : ℝ} (hR : 0 < R) (hf : Rapid f)
    (hs : ∀ z, R < ‖z‖ → f z = 0) (ha : ∀ z, |f z| ≤ 1) :
    (∫ z, |f z|) ≤ 4 * R^2 := by
  let D := Icc (-R) R ×ˢ Icc (-R) R
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hz (z : Point) (hz : z ∉ D) : |f z| = 0 := by
    apply abs_eq_zero.mpr
    apply hs
    by_contra! h
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at h
    exact hz ⟨abs_le.mp h.1, abs_le.mp h.2⟩
  have hi : IntegrableOn (fun z => |f z|) D := hf.integrable.abs.integrableOn
  have hc : IntegrableOn (fun _ : Point => (1 : ℝ)) D := integrableOn_const hD.measure_ne_top
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (setIntegral_mono_on hi hc hD.measurableSet (fun z _ => ha z)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ R - -R)]
  ring

/-- The speed constant depends on the support radius and the multiplier
alone. Normalize the amplitude before using the speed estimate. -/
theorem Higher.Law.compact_speed {μ : Measure ℝ} [SFinite μ] {n : ℕ}
    (hm : Higher.Law n m μ) (he : MomentEstimate m P) : CompactSpeed m := by
  intro R hR
  obtain ⟨C, hC, hc⟩ := hm.speed he zero_le_one (4 * R^2)
  refine ⟨C, hC, ?_⟩
  intro f u hv hf hs a ha hfa x
  have hg := hf.const_smul a⁻¹
  have hG (z : Point) : |(a⁻¹ • f) z| ≤ 1 := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ha),
      ← div_eq_inv_mul, div_le_one ha]
    exact hfa z
  have hS (z : Point) (hz : R < ‖z‖) : (a⁻¹ • f) z = 0 := by
    rw [Pi.smul_apply, hs z hz, smul_zero]
  have hu := hc (hv.const_smul a⁻¹) hg hG (unit_mass hR hg hS hG) x
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le,
    ← div_eq_inv_mul, div_le_iff₀ ha] at hu
  exact hu

theorem log_compact_speed {p : ℝ} (hp : 0 < p) : CompactSpeed (logPower p) := by
  obtain ⟨n, μ, _, hm⟩ := Higher.log_law hp
  exact hm.compact_speed (Higher.log_moment hp)

theorem double_compact_speed {p : ℝ} (hp : 0 < p) : CompactSpeed (doublePower p) := by
  obtain ⟨n, μ, _, hm⟩ := Higher.double_law hp
  exact hm.compact_speed (Higher.double_moment hp)

end LogEuler.Plane
