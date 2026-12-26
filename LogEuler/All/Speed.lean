/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Higher.Theory
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Bounded velocity for the two families of logarithmic powers

Small heat times use the mass of the spatial profile. Large heat times use the
mass of the scalar and the supremum of the profile. The latter follows directly
by dilation of its absolutely integrable Fourier symbol, at every order.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter
namespace LogEuler.Plane

namespace Higher

private def symbolNorm (n : ℕ) (h : ℝ) (k : Point) : ℝ :=
  ‖symbol n h k • (k.2, -k.1)‖

private theorem symbolNorm_scale (n : ℕ) {h : ℝ} (hh : 0 < h) (k : Point) :
    symbolNorm n h ((√h)⁻¹ • k) = (√h)⁻¹ * symbolNorm n 1 k := by
  have hk : h * sq ((√h)⁻¹ • k) = sq k := by
    simp only [sq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, inv_pow, sq_sqrt hh.le]
    field_simp
  have hs : symbol n h ((√h)⁻¹ • k) = symbol n 1 k := by
    unfold symbol heatMultiplier
    rw [neg_mul, hk, neg_mul, one_mul]
  have hr : (((√h)⁻¹ • k).2, -((√h)⁻¹ • k).1) = (√h)⁻¹ • (k.2, -k.1) := by
    ext <;> simp [smul_eq_mul]
  unfold symbolNorm
  rw [hs, hr, smul_comm, norm_smul, Real.norm_of_nonneg (by positivity)]

private theorem symbolNorm_mass (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫ k, symbolNorm n h k) = (∫ k, symbolNorm n 1 k) / (h * √h) := by
  have hr : Module.finrank ℝ Point = 2 := by simp [Point, Module.finrank_prod]
  have hs : (∫ k, symbolNorm n h ((√h)⁻¹ • k)) = h * (∫ k, symbolNorm n h k) := by
    rw [Measure.volume_eq_prod ℝ ℝ,
      Measure.integral_comp_inv_smul_of_nonneg _ (symbolNorm n h) (sqrt_nonneg _),
      hr, smul_eq_mul, sq_sqrt hh.le]
  simp_rw [symbolNorm_scale n hh] at hs
  rw [integral_const_mul] at hs
  rw [← div_eq_inv_mul] at hs
  apply (eq_div_iff (by positivity : h * √h ≠ 0)).mpr
  rw [← mul_assoc, mul_comm _ h, ← hs, div_mul_cancel₀ _ (sqrt_pos.mpr hh).ne']

/-- The signed heat profile of each polynomial order has a uniform
pointwise bound at the natural inverse-cubic spatial scale. -/
theorem profile_sup (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 < h →
    ∀ z : Point, ‖profile n h z‖ ≤ B / (h * √h) := by
  let A := ‖((2 * π)^2)⁻¹‖
  have hA : 0 ≤ A := norm_nonneg _
  refine ⟨A * ∫ k, symbolNorm n 1 k, mul_nonneg hA
    (integral_nonneg fun _ => norm_nonneg _), ?_⟩
  intro h hh z
  rw [profile, norm_smul, mul_div_assoc, ← symbolNorm_mass n hh]
  apply mul_le_mul_of_nonneg_left _ hA
  refine norm_integral_le_of_norm_le (rotated_integrable n hh).norm
    (Eventually.of_forall fun k => ?_)
  rw [smul_comm (symbol n h k), norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)

private theorem slice_speed {n : ℕ} {h A L B C s : ℝ} {f : Field} (hf : Rapid f)
    (hA : 0 ≤ A) (ha : ∀ z, |f z| ≤ A) (hl : (∫ z, |f z|) ≤ L)
    (hc : Size (profile n h) h C) (hC : 0 ≤ C)
    (hb : ∀ z, ‖profile n h z‖ ≤ B / (h * √h)) (hB : 0 ≤ B)
    (hh : 0 < h) (hs : -(1/2) ≤ s) (hs' : s ≤ 1/2) (x : Point) :
    ‖slice n f h x‖ ≤ max (A*C) (L*B) * h^(s-1) := by
  have hL : 0 ≤ L := (integral_nonneg fun z => abs_nonneg (f z)).trans hl
  unfold slice
  rcases le_total h 1 with ht | ht
  · have hi := hc.1.norm
    have hshift : Integrable (fun z => ‖profile n h (x-z)‖) ∧
        (∫ z, ‖profile n h (x-z)‖) = ∫ z, ‖profile n h z‖ := by
      rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
      exact ⟨hi.comp_sub_left x, integral_sub_left_eq_self (fun z => ‖profile n h z‖) _ x⟩
    have he : (√h)⁻¹ ≤ h^(s-1) := by
      rw [sqrt_eq_rpow, ← rpow_neg hh.le]
      exact rpow_le_rpow_of_exponent_ge hh ht (by linarith)
    calc
      _ ≤ ∫ z, A * ‖profile n h (x-z)‖ := by
        refine norm_integral_le_of_norm_le (hshift.1.const_mul A) (Eventually.of_forall fun z => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (ha z) (norm_nonneg _)
      _ ≤ A * (C / √h) := by
        rw [integral_const_mul, hshift.2]
        exact mul_le_mul_of_nonneg_left hc.2.1 hA
      _ = (A*C) * (√h)⁻¹ := by rw [div_eq_mul_inv, mul_assoc]
      _ ≤ _ := mul_le_mul (le_max_left _ _) he (by positivity)
        ((mul_nonneg hA hC).trans (le_max_left _ _))
  · have he : (h * √h)⁻¹ ≤ h^(s-1) := by
      rw [sqrt_eq_rpow]
      have hpow : h * h^((1:ℝ)/2) = h^((1:ℝ)+1/2) := by
        rw [rpow_add hh, rpow_one]
      rw [hpow, ← rpow_neg hh.le]
      exact rpow_le_rpow_of_exponent_le ht (by linarith)
    calc
      _ ≤ ∫ z, |f z| * (B / (h * √h)) := by
        refine norm_integral_le_of_norm_le (hf.integrable.abs.mul_const _)
          (Eventually.of_forall fun z => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
      _ ≤ L * (B / (h * √h)) := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right hl (by positivity)
      _ = (L*B) * (h * √h)⁻¹ := by rw [div_eq_mul_inv, mul_assoc]
      _ ≤ _ := mul_le_mul (le_max_right _ _) he (by positivity)
        ((mul_nonneg hL hB).trans (le_max_right _ _))

/-- A single Mellin moment gives a uniform speed bound in terms of the
scalar amplitude and its total absolute mass. -/
theorem Law.speed_of_moment {m : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ] {n : ℕ}
    (hm : Law n m μ) {s : ℝ} (hs : -(1/2) ≤ s) (hs' : s ≤ 1/2)
    (hi : Integrable (fun h : ℝ => h^(s-1)) μ) {A : ℝ} (hA : 0 ≤ A) (L : ℝ) :
    ∃ U : ℝ, 0 < U ∧ ∀ {f : Field} {u : Point → Point}, Velocity m f u →
      Rapid f → (∀ z, |f z| ≤ A) → (∫ z, |f z|) ≤ L → ∀ x, ‖u x‖ ≤ U := by
  obtain ⟨C, hC, hc⟩ := size n
  obtain ⟨B, hB, hb⟩ := profile_sup n
  let W := fun t : ℝ => max (A*C) (L*B) * t^(s-1)
  refine ⟨max 1 (∫ t, W t ∂μ), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro f u hv hf ha hl x
  rw [(velocity hv hf hm x).2]
  refine le_trans ?_ (le_max_right _ _)
  refine norm_integral_le_of_norm_le (hi.const_mul (max (A*C) (L*B))) ?_
  filter_upwards [hm.1] with t ht
  exact slice_speed hf hA ha hl (hc t ht) (zero_le_one.trans hC) (hb t ht) hB ht hs hs' x

theorem Law.speed {m P : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ] {n : ℕ}
    (hm : Law n m μ) (he : MomentEstimate m P) {A : ℝ} (hA : 0 ≤ A) (L : ℝ) :
    ∃ U : ℝ, 0 < U ∧ ∀ {f : Field} {u : Point → Point}, Velocity m f u →
      Rapid f → (∀ z, |f z| ≤ A) → (∫ z, |f z|) ≤ L → ∀ x, ‖u x‖ ≤ U := by
  obtain ⟨_, _, hw⟩ := he
  obtain ⟨s, hs, hs', _, hi, hb⟩ := hw 1 le_rfl
  exact hm.speed_of_moment (by linarith) hs' (hm.mellin_bound hs hs' hi hb).1 hA L

end Higher

theorem log_speed {p : ℝ} (hp : 0 < p) :
    ∃ U : ℝ, 0 < U ∧ ∀ {f : Field} {u : Point → Point}, Velocity (logPower p) f u →
      Rapid f → (∀ z, |f z| ≤ 1) → (∫ z, |f z|) ≤ 16 → ∀ x, ‖u x‖ ≤ U := by
  obtain ⟨n, μ, _, hm⟩ := Higher.log_law hp
  exact hm.speed (Higher.log_moment hp) zero_le_one 16

theorem double_speed {p : ℝ} (hp : 0 < p) :
    ∃ U : ℝ, 0 < U ∧ ∀ {f : Field} {u : Point → Point}, Velocity (doublePower p) f u →
      Rapid f → (∀ z, |f z| ≤ 1) → (∫ z, |f z|) ≤ 16 → ∀ x, ‖u x‖ ≤ U := by
  obtain ⟨n, μ, _, hm⟩ := Higher.double_law hp
  exact hm.speed (Higher.double_moment hp) zero_le_one 16

end LogEuler.Plane
