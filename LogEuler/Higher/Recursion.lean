/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Higher.Frequency
public import LogEuler.Higher.Transform

/-! Two physical translations insert one additional quadratic frequency factor. -/
@[expose] public section
noncomputable section
open Real MeasureTheory
namespace LogEuler.Plane.Higher

/-- The zeroth profile is the original physical velocity heat kernel. -/
theorem profile_zero_eq_velocityHeat {h : ℝ} (hh : 0 < h) :
    profile 0 h = velocityHeat h := by
  funext z
  rw [← heatVector_eq_velocityHeat hh, profile, heatVector]
  simp only [symbol, pow_zero, one_mul, smul_smul]

private def pairHeat (h : ℝ) (p : Point × Point) : ℝ :=
  -dot (velocityHeat (h/4) p.1) (velocityHeat (h/4) p.2)

private theorem pairHeat_integrable {h : ℝ} (hh : 0 < h) :
    Integrable (pairHeat h) (volume.prod volume) := by
  have hd (x y : Point) : ‖dot x y‖ ≤ 2 * (‖x‖ * ‖y‖) := by
    rw [two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul (norm_fst_le _) (norm_fst_le _) (norm_nonneg _) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul (norm_snd_le _) (norm_snd_le _) (norm_nonneg _) (norm_nonneg _)
  have hv := (velocityHeat_l1 (h := h/4) (by positivity)).1.norm
  refine ((hv.mul_prod hv).const_mul 2).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold pairHeat velocityHeat dot sq
    fun_prop
  · filter_upwards with p
    rw [pairHeat, norm_neg]
    exact hd _ _

private def pairWave (h : ℝ) (z k : Point) (p : Point × Point) : ℝ :=
  pairHeat h p * sin (dot k (z - p.1 - p.2))

private theorem pairWave_integrable {h : ℝ} (hh : 0 < h) (z k : Point) :
    Integrable (pairWave h z k) (volume.prod volume) := by
  refine (pairHeat_integrable hh).norm.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold pairWave pairHeat velocityHeat dot sq
    fun_prop
  · filter_upwards with p
    rw [pairWave, norm_mul, Real.norm_eq_abs (sin _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)

private def joint (n : ℕ) (h : ℝ) (z : Point) (p : Point × Point) (k : Point) : Point :=
  pairWave h z k p • (symbol n (h/2) k • (k.2, -k.1))

/-- One product majorant handles both physical translations and the Fourier variable. -/
private theorem joint_integrable (n : ℕ) {h : ℝ} (hh : 0 < h) (z : Point) :
    Integrable (Function.uncurry (joint n h z)) ((volume.prod volume).prod volume) := by
  refine ((pairHeat_integrable hh).norm.mul_prod
    (rotated_integrable n (half_pos hh)).norm).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    change Continuous (fun r : (Point × Point) × Point => joint n h z r.1 r.2)
    unfold joint pairWave pairHeat symbol heatMultiplier velocityHeat dot sq
    fun_prop
  · filter_upwards with r
    obtain ⟨p,k⟩ := r
    change ‖joint n h z p k‖ ≤ ‖pairHeat h p‖ * ‖symbol n (h/2) k • (k.2,-k.1)‖
    rw [joint, pairWave, norm_smul, norm_mul, Real.norm_eq_abs (sin _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)) (norm_nonneg _)

/-- Group the two spatial variables, exchange their product integral with
the inverse transform, and split the product again for each frequency. -/
private theorem nested_frequency (n : ℕ) {h : ℝ} (hh : 0 < h) (z : Point) :
    nested h (profile n (h/2)) z =
      ((2 * π)^2)⁻¹ • ∫ k : Point,
        (∫ a, ∫ b, (-dot (velocityHeat (h/4) a) (velocityHeat (h/4) b)) *
          sin (dot k (z-a-b))) • (symbol n (h/2) k • (k.2,-k.1)) := by
  have hi := joint_integrable n hh z
  have he : (fun p : Point × Point => pairHeat h p • profile n (h/2) (z-p.1-p.2)) =
      fun p => ((2 * π)^2)⁻¹ • ∫ k, joint n h z p k := by
    funext p
    rw [profile, smul_comm (pairHeat h p)]
    congr 1
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with k
    simp only [joint, pairWave, smul_smul]
    congr 1
    ring
  have hp : Integrable (fun p : Point × Point => pairHeat h p • profile n (h/2) (z-p.1-p.2))
      (volume.prod volume) := by
    rw [he]
    exact hi.integral_prod_left.smul ((2 * π)^2)⁻¹
  have hn : nested h (profile n (h/2)) z =
      ∫ p : Point × Point, pairHeat h p • profile n (h/2) (z-p.1-p.2) ∂volume.prod volume :=
    (integral_prod _ hp).symm
  rw [hn, he, integral_smul, integral_integral_swap hi]
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  unfold joint
  rw [integral_smul_const, integral_prod _ (pairWave_integrable hh z k)]
  rfl

theorem symbol_succ (n : ℕ) (h : ℝ) (k : Point) :
    symbol (n+1) h k = (h * (2:ℝ)^n) * (sq k * heatMultiplier (h/2) k) *
      symbol n (h/2) k := by
  unfold symbol heatMultiplier
  rw [pow_succ, show -h * sq k = -(h/2) * sq k + -(h/2) * sq k by ring, exp_add,
    show h * sq k = 2 * (h/2 * sq k) by ring, mul_pow]
  ring

/-- Physical recursion with the precise scale factors and the two quarter-time
velocity kernels. No sign condition on the physical profile is used. -/
theorem profile_succ (n : ℕ) {h : ℝ} (hh : 0 < h) (z : Point) :
    profile (n+1) h z = (h * (2:ℝ)^n) • nested h (profile n (h/2)) z := by
  rw [profile, nested_frequency n hh z, smul_comm (h * (2:ℝ)^n)]
  congr 1
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with k
  rw [nested_sin hh k z, symbol_succ]
  simp only [smul_smul]
  congr 1
  ring

end LogEuler.Plane.Higher
