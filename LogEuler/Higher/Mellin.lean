/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Higher.Core

/-!
# Mellin moments for polynomially weighted heat laws

The polynomial factor in frequency shifts the Gamma argument by the
degree. Its heat-time factor cancels that shift in the power of h.
The Mellin identity holds throughout the range n + s > 0.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace LogEuler.Plane.Higher

variable {m : ℝ → ℝ} {μ : Measure ℝ}

private def joint (n : ℕ) (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ (s-1) * ((p.2 * p.1)^n * exp (-(p.2 * p.1)))

private theorem joint_measurable (n : ℕ) (s : ℝ) : Measurable (joint n s) := by
  unfold joint
  fun_prop

private theorem joint_norm {q h : ℝ} (hq : 0 < q) (hh : 0 < h) (n : ℕ) (s : ℝ) :
    ‖joint n s (q,h)‖ = joint n s (q,h) := by
  apply Real.norm_of_nonneg
  dsimp only [joint]
  positivity

private theorem joint_heat {n : ℕ} (hm : Law n m μ) {q : ℝ} (hq : 0 < q) (s : ℝ) :
    (∫ h, joint n s (q,h) ∂μ) = q ^ (s-1) * (m (√q) / q) := by
  dsimp only [joint]
  rw [integral_const_mul, (hm.2 q hq).2]

private theorem joint_frequency {n : ℕ} {s : ℝ} (hs : 0 < (n:ℝ)+s) {h : ℝ} (hh : 0 < h) :
    (∫ q in Ioi (0 : ℝ), joint n s (q,h)) = h ^ (-s) * Gamma ((n:ℝ)+s) := by
  calc
    _ = ∫ q in Ioi (0 : ℝ), h^n * (q ^ ((n:ℝ)+s-1) * exp (-(h*q))) := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro q hq
      have hq' : 0 < q := hq
      dsimp only [joint]
      rw [mul_pow, add_sub_assoc, rpow_add hq', rpow_natCast]
      ring
    _ = _ := by
      rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs hh,
        one_div, inv_rpow hh.le, ← rpow_neg hh.le, ← mul_assoc,
        ← rpow_natCast h n, ← rpow_add hh, show (n:ℝ) + -((n:ℝ)+s) = -s by ring]

variable [SFinite μ] {n : ℕ} {s : ℝ}

/-- Exact Mellin transform, including all exponents strictly above −n. -/
theorem Law.mellin_of_add_pos (hm : Law n m μ) (hs : 0 < (n:ℝ)+s)
    (hint : IntegrableOn (fun q : ℝ => q ^ (s-1) * (m (√q) / q)) (Ioi 0)) :
    Integrable (fun h : ℝ => h ^ (-s)) μ ∧
      (∫ h, h ^ (-s) ∂μ) =
        (∫ q in Ioi (0 : ℝ), q ^ (s-1) * (m (√q) / q)) / Gamma ((n:ℝ)+s) := by
  have hg := (Gamma_pos_of_pos hs).ne'
  have hi : Integrable (joint n s) ((volume.restrict (Ioi 0)).prod μ) := by
    refine (integrable_prod_iff (joint_measurable n s).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      exact (hm.2 q hq).1.const_mul (q ^ (s-1))
    · refine hint.integrable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      rw [← joint_heat hm hq s]
      exact integral_congr_ae (hm.1.mono fun _ hh => (joint_norm hq hh n s).symm)
  have he : (fun h => ∫ q in Ioi (0 : ℝ), joint n s (q,h)) =ᵐ[μ]
      (fun h => h ^ (-s) * Gamma ((n:ℝ)+s)) := hm.1.mono fun _ hh => joint_frequency hs hh
  have hprod := hi.integral_prod_right.congr he
  constructor
  · exact (hprod.div_const (Gamma ((n:ℝ)+s))).congr
      (ae_of_all _ fun _ => mul_div_cancel_right₀ _ hg)
  · apply (eq_div_iff hg).mpr
    rw [← integral_mul_const, ← integral_congr_ae he, ← integral_prod_symm _ hi, integral_prod _ hi]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hq => joint_heat hm hq s

theorem Law.mellin (hm : Law n m μ) (hs : 0 < s)
    (hint : IntegrableOn (fun q : ℝ => q ^ (s-1) * (m (√q) / q)) (Ioi 0)) :
    Integrable (fun h : ℝ => h ^ (-s)) μ ∧
      (∫ h, h ^ (-s) ∂μ) =
        (∫ q in Ioi (0 : ℝ), q ^ (s-1) * (m (√q) / q)) / Gamma ((n:ℝ)+s) :=
  hm.mellin_of_add_pos (by positivity) hint

/-- Finite absolute moments are equivalent on the two sides of the transform. -/
theorem Law.mellin_iff (hm : Law n m μ) (hs : 0 < (n:ℝ)+s) :
    IntegrableOn (fun q : ℝ => q ^ (s-1) * (m (√q) / q)) (Ioi 0) ↔
      Integrable (fun h : ℝ => h ^ (-s)) μ := by
  refine ⟨fun hint => (hm.mellin_of_add_pos hs hint).1, fun h => ?_⟩
  have hi : Integrable (joint n s) ((volume.restrict (Ioi 0)).prod μ) := by
    refine (integrable_prod_iff' (joint_measurable n s).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hm.1] with r hr
      by_contra hn
      have he := joint_frequency hs hr
      rw [integral_undef hn] at he
      exact (mul_pos (rpow_pos_of_pos hr _) (Gamma_pos_of_pos hs)).ne he
    · refine (h.mul_const (Gamma ((n:ℝ)+s))).congr ?_
      filter_upwards [hm.1] with r hr
      rw [← joint_frequency hs hr]
      exact setIntegral_congr_fun measurableSet_Ioi (fun _ hq => (joint_norm hq hr n s).symm)
  refine hi.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
  exact joint_heat hm hq s

/-- Only the first shift in the Gamma recursion may lose a factor. -/
theorem gamma_shift_lower (n : ℕ) {x : ℝ} (hx : 1/2 ≤ x) (hx1 : x ≤ 1) :
    1/2 ≤ Gamma ((n:ℝ)+x) := by
  have hx0 : 0 < x := by linarith
  have hbase : 1 ≤ Gamma x := Gamma_one.symm.trans_le
    (Gamma_strictAntiOn_Ioc.antitoneOn ⟨hx0,hx1⟩ (by simp) hx1)
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add]
    linarith
  | succ n ih =>
    have h : 0 < (n:ℝ)+x := by positivity
    rw [Nat.cast_succ, add_right_comm, Gamma_add_one h.ne']
    cases n with
    | zero =>
      rw [Nat.cast_zero, zero_add]
      exact hx.trans (le_mul_of_one_le_right hx0.le hbase)
    | succ k =>
      exact ih.trans (le_mul_of_one_le_left (Gamma_pos_of_pos h).le
        (by rw [Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) k]))

/-- A degree-independent estimate on all moments needed for the velocity bound. -/
theorem Law.mellin_bound (hm : Law n m μ) (hs : 0 < s) (h1 : s ≤ 1/2)
    (hi : IntegrableOn (fun q : ℝ => q^((1-s)-1) * (m (√q) / q)) (Ioi 0))
    {B : ℝ} (hb : (∫ q in Ioi (0:ℝ), q^((1-s)-1) * (m (√q) / q)) ≤ B) :
    Integrable (fun h => h^(s-1)) μ ∧ (∫ h, h^(s-1) ∂μ) ≤ 2*B := by
  have ha : 0 < 1-s := by linarith
  obtain ⟨h,h'⟩ := hm.mellin ha hi
  rw [neg_sub] at h h'
  refine ⟨h,?_⟩
  have hΓ := gamma_shift_lower n (x := 1-s) (by linarith) (by linarith)
  have hp : 0 ≤ ∫ h, h^(s-1) ∂μ :=
    integral_nonneg_of_ae (hm.1.mono fun _ h => rpow_nonneg h.le _)
  rw [eq_div_iff (Gamma_pos_of_pos (by positivity : 0 < (n:ℝ)+(1-s))).ne'] at h'
  have he := (mul_le_mul_of_nonneg_left hΓ hp).trans (h'.trans_le hb)
  linarith only [he]

end LogEuler.Plane.Higher
