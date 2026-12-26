/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Accumulation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Unit averages on arbitrarily many dyadic squares

Each finite family has its own smooth, compactly supported datum. The
Fourier velocity is defined on the plane and no evolution is presumed.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ContDiff NNReal
namespace LogEuler.Plane

/-- A smooth function with compact support has every weighted derivative
bound in the planar rapid-decay definition. -/
theorem rapid_of_smooth_compact {f : Field} (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Rapid f := by
  refine ⟨hd, fun a b => ?_⟩
  let w := fun x : Point => (1 + ‖x‖) ^ a
  have hd' : Continuous (fun x => iteratedFDeriv ℝ b f x) :=
    hd.continuous_iteratedFDeriv (by simp)
  have hh : HasCompactSupport (fun x => w x * ‖iteratedFDeriv ℝ b f x‖) :=
    ((hc.iteratedFDeriv (𝕜 := ℝ) b).norm).mul_left (f := w)
  have hw : Continuous w := by unfold w; fun_prop
  obtain ⟨C, h⟩ := hh.exists_bound_of_continuous (hw.mul hd'.norm)
  exact ⟨C, fun x => (le_abs_self _).trans (h x)⟩

/-- A positive half-profile, supported on [0,2], equal to one on [2⁻ⁿ,1]. -/
def halfProfile (n : ℕ) (t : ℝ) : ℝ :=
  smoothTransition (((2 : ℕ) : ℝ) ^ n * t) * smoothTransition (((2 : ℕ) : ℝ) - t)

def oddProfile (n : ℕ) (t : ℝ) : ℝ := halfProfile n t - halfProfile n (-t)

def plateauField (n : ℕ) (z : Point) : ℝ := oddProfile n z.1 * oddProfile n z.2

theorem plateau_smooth (n : ℕ) : ContDiff ℝ ∞ (plateauField n) := by
  unfold plateauField oddProfile halfProfile
  fun_prop

private theorem half_bounds (n : ℕ) (t : ℝ) :
    0 ≤ halfProfile n t ∧ halfProfile n t ≤ 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_mul_of_nonneg_right (smoothTransition.le_one _) (smoothTransition.nonneg _)).trans
      ((one_mul _).trans_le (smoothTransition.le_one _))⟩

private theorem half_zero {t : ℝ} (ht : t ≤ 0) (n : ℕ) : halfProfile n t = 0 := by
  rw [halfProfile, Nat.cast_ofNat, smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ (2 : ℝ) ^ n) ht), zero_mul]

private theorem half_two {t : ℝ} (ht : 2 ≤ t) (n : ℕ) : halfProfile n t = 0 := by
  rw [halfProfile, Nat.cast_ofNat, smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht), mul_zero]

private theorem odd_zero_of_large {t : ℝ} (ht : 2 ≤ |t|) (n : ℕ) : oddProfile n t = 0 := by
  unfold oddProfile
  rcases le_abs.mp ht with h | h
  · rw [half_two h, half_zero (by linarith : -t ≤ 0), sub_zero]
  · rw [half_two h, half_zero (by linarith : t ≤ 0), sub_zero]

theorem plateau_support (n : ℕ) :
    Function.support (plateauField n) ⊆ Icc (-2) 2 ×ˢ Icc (-2) 2 := by
  intro z hz
  change plateauField n z ≠ 0 at hz
  change z.1 ∈ Icc (-2) 2 ∧ z.2 ∈ Icc (-2) 2
  constructor
  · apply abs_le.mp
    by_contra! h
    exact hz (by rw [plateauField, odd_zero_of_large h.le, zero_mul])
  · apply abs_le.mp
    by_contra! h
    exact hz (by rw [plateauField, odd_zero_of_large h.le, mul_zero])

theorem plateau_compact (n : ℕ) : HasCompactSupport (plateauField n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
    (plateau_support n)

theorem plateau_rapid (n : ℕ) : Rapid (plateauField n) :=
  rapid_of_smooth_compact (plateau_smooth n) (plateau_compact n)

private theorem odd_abs (n : ℕ) (t : ℝ) : |oddProfile n t| ≤ 1 := by
  unfold oddProfile
  apply abs_le.mpr
  constructor <;> linarith [half_bounds n t, half_bounds n (-t)]

theorem plateau_abs (n : ℕ) (z : Point) : |plateauField n z| ≤ 1 := by
  rw [plateauField, abs_mul]
  exact (mul_le_mul_of_nonneg_right (odd_abs _ _) (abs_nonneg _)).trans
    ((one_mul _).trans_le (odd_abs _ _))

private theorem odd_neg (n : ℕ) (t : ℝ) : oddProfile n (-t) = -oddProfile n t := by
  rw [oddProfile, oddProfile, neg_neg, neg_sub]

theorem plateau_odd_first (n : ℕ) (z : Point) :
    plateauField n (-z.1, z.2) = -plateauField n z := by
  simp only [plateauField, odd_neg, neg_mul]

theorem plateau_odd_second (n : ℕ) (z : Point) :
    plateauField n (z.1, -z.2) = -plateauField n z := by
  simp only [plateauField, odd_neg, mul_neg]

private theorem odd_sign (n : ℕ) (t : ℝ) : 0 ≤ t * oddProfile n t := by
  rcases le_total 0 t with h | h
  · rw [oddProfile, half_zero (neg_nonpos.mpr h), sub_zero]
    exact mul_nonneg h (half_bounds _ _).1
  · rw [oddProfile, half_zero h, zero_sub]
    exact mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.mpr (half_bounds _ _).1)

theorem plateau_agrees (n : ℕ) : agrees (plateauField n) := by
  intro z
  rw [plateauField, mul_mul_mul_comm]
  exact mul_nonneg (odd_sign _ _) (odd_sign _ _)

private theorem odd_one {n : ℕ} {t : ℝ} (hl : (1 / 2 : ℝ) ^ n ≤ t) (hu : t ≤ 1) :
    oddProfile n t = 1 := by
  have h₀ : 0 < t := lt_of_lt_of_le (by positivity) hl
  have hm : 1 ≤ (2 : ℝ) ^ n * t := by
    rw [div_pow, one_pow, div_le_iff₀ (by positivity), mul_comm] at hl
    exact hl
  rw [oddProfile, half_zero (neg_nonpos.mpr h₀.le), sub_zero, halfProfile, Nat.cast_ofNat,
    smoothTransition.one_of_one_le hm,
    smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - t), mul_one]

theorem plateau_one (n : ℕ) : plateauField n (1, 1) = 1 := by
  have h := odd_one (n := n) (t := 1) (pow_le_one₀ (by norm_num) (by norm_num)) le_rfl
  simp only [plateauField, h, mul_one]

theorem plateau_square {j n : ℕ} (hj : j < n) {z : Point} (hz : z ∈ square j) :
    plateauField n z = 1 := by
  have hl : (1 / 2 : ℝ) ^ n ≤ width j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have hu : 2 * width j ≤ 1 := by linarith [width_le_half j]
  rw [plateauField, odd_one (hl.trans hz.1.1.le) (hz.1.2.le.trans hu),
    odd_one (hl.trans hz.2.1.le) (hz.2.2.le.trans hu), one_mul]

theorem plateau_content (n : ℕ) (j : ℕ) (hj : j < n) : content (plateauField n) j = 1 := by
  have he : EqOn (plateauField n) (fun _ => (1 : ℝ)) (square j) :=
    fun _ hz => plateau_square hj hz
  rw [content, setIntegral_congr_fun (show MeasurableSet (square j) from box_meas _ _) he, setIntegral_const,
    smul_eq_mul, mul_one, square, box_area (width_pos _) (width_pos _),
    ← pow_two, div_self (pow_ne_zero _ (width_pos _).ne')]

theorem plateau_exists (n : ℕ) :
    ∃ f : Field, Rapid f ∧ HasCompactSupport f ∧ (∀ z, |f z| ≤ 1) ∧
      (∀ z : Point, f (-z.1,z.2) = - f z) ∧ (∀ z : Point, f (z.1,-z.2) = - f z) ∧
      agrees f ∧ (∀ j < n, content f j = 1) :=
  ⟨plateauField n, plateau_rapid n, plateau_compact n, plateau_abs n, plateau_odd_first n,
    plateau_odd_second n, plateau_agrees n, plateau_content n⟩

theorem plateau_nonzero (n : ℕ) : plateauField n ≠ 0 := by
  intro h
  have he := plateau_one n
  rw [h, Pi.zero_apply] at he
  exact zero_ne_one he

theorem plateau_velocity (n : ℕ) : ∃! u, Velocity single (plateauField n) u :=
  (plateau_rapid n).moments.existsUnique_velocity (plateau_rapid n).integrable

/-- The bound concerns the Fourier velocity generated by this datum at one
instant. In particular the sequence certifies quadratic initial compression. -/
theorem plateau_velocity_lower (n : ℕ) :
    ∃ u, Velocity single (plateauField n) u ∧ ContDiff ℝ ∞ u ∧
      gain * ((n : ℝ) * ((n : ℝ) + 1) / 2) ≤ -(fderiv ℝ u 0 (1, 0)).1 := by
  obtain ⟨u, hu, _⟩ := plateau_velocity n
  refine ⟨u, hu, hu.smooth_single (plateau_rapid n).moments, ?_⟩
  simpa only [one_mul] using
    consecutive_square_bound hu (plateau_rapid n) (plateau_agrees n) n 1
      (fun j hj => (plateau_content n j hj).ge)

private theorem transition_lipschitz : ∃ C : ℝ≥0, LipschitzWith C smoothTransition := by
  have h : ContDiffOn ℝ 1 smoothTransition (Icc 0 1) := smoothTransition.contDiff.contDiffOn
  obtain ⟨C, hC⟩ := h.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hc := hC.to_restrict.comp (LipschitzWith.projIcc zero_le_one)
  refine ⟨C, ?_⟩
  simpa only [mul_one, Function.comp_def, domRestrict_apply, smoothTransition.projIcc] using hc

private theorem product_lipschitz {E : Type*} [PseudoMetricSpace E]
    {f g : E → ℝ} {A B : ℝ≥0} (hf : LipschitzWith A f) (hg : LipschitzWith B g)
    (hf' : ∀ x, |f x| ≤ 1) (hg' : ∀ x, |g x| ≤ 1) :
    LipschitzWith (A + B) (fun x => f x * g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h1 := hf.dist_le_mul x y
  have h2 := hg.dist_le_mul x y
  simp only [Real.dist_eq] at h1 h2 ⊢
  rw [NNReal.coe_add, add_mul]
  calc
    _ = |(f x - f y) * g x + f y * (g x - g y)| := congrArg abs (by ring)
    _ ≤ |(f x - f y) * g x| + |f y * (g x - g y)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        ((mul_le_mul_of_nonneg_left (hg' x) (abs_nonneg _)).trans ((mul_one _).trans_le h1))
        ((mul_le_mul_of_nonneg_right (hf' y) (abs_nonneg _)).trans ((one_mul _).trans_le h2))

private theorem half_lipschitz (n : ℕ) {C : ℝ≥0} (h : LipschitzWith C smoothTransition) :
    LipschitzWith (C * 2 ^ n + C) (halfProfile n) := by
  have h1 : LipschitzWith (2 ^ n) (fun x : ℝ => (2 : ℝ) ^ n * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n),
      Real.dist_eq]
    norm_num
  have h2 : LipschitzWith 1 (fun x : ℝ => 2 - x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, Real.dist_eq]
    norm_num
  have hu (x : ℝ) : |smoothTransition x| ≤ 1 :=
    (abs_of_nonneg (smoothTransition.nonneg _)).trans_le (smoothTransition.le_one _)
  have hp := product_lipschitz (h.comp h1) (h.comp h2) (fun _ => hu _) (fun _ => hu _)
  rw [mul_one] at hp
  exact hp

/-- The same constant bounds the gradients of the whole sequence after
normalization by the reciprocal of the smallest saturated scale. -/
theorem plateau_gradient_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ z : Point, ‖fderiv ℝ (plateauField n) z‖ ≤ C * 2 ^ n := by
  obtain ⟨C, hC⟩ := transition_lipschitz
  refine ⟨8 * C + 1, by positivity, fun n z => ?_⟩
  let K : ℝ≥0 := C * 2 ^ n + C
  have hh := half_lipschitz n hC
  have hn : LipschitzWith 1 (fun x : ℝ => -x) := LipschitzWith.id.neg
  have ho : LipschitzWith (K + K) (oddProfile n) := by
    have hm := hh.sub (hh.comp hn)
    rw [mul_one] at hm
    exact hm
  have hp : LipschitzWith ((K + K) + (K + K)) (plateauField n) := by
    have h1 : LipschitzWith 1 (fun z : Point => z.1) := LipschitzWith.prod_fst
    have h2 : LipschitzWith 1 (fun z : Point => z.2) := LipschitzWith.prod_snd
    have hm := product_lipschitz (ho.comp h1) (ho.comp h2)
      (fun _ => odd_abs _ _) (fun _ => odd_abs _ _)
    rw [mul_one] at hm
    exact hm
  apply (norm_fderiv_le_of_lipschitz ℝ hp).trans
  unfold K
  push_cast
  have hn' : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hn' C.coe_nonneg]

/-- The factor 2ⁿ is necessary already along the line y = 1. -/
theorem plateau_gradient_lower (n : ℕ) :
    ∃ z : Point, (2 : ℝ) ^ n ≤ ‖fderiv ℝ (plateauField n) z‖ := by
  let b : ℝ := (1 / 2 : ℝ) ^ n
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let F : ℝ → ℝ := fun t => plateauField n (t, 1)
  let D : ℝ → ℝ := fun t => fderiv ℝ (plateauField n) (t, 1) (1, 0)
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    have ht : HasDerivAt (fun s : ℝ => (s, (1 : ℝ))) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (1 : ℝ))
    exact ((plateau_smooth n).differentiable (by simp) (t, 1)).hasFDerivAt.comp_hasDerivAt t ht
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope F D hb hc.continuousOn (fun s _ => hd s)
  have hzero : F 0 = 0 := by simp [F, plateauField, oddProfile]
  have hone : F b = 1 := by
    rw [show F b = oddProfile n b * oddProfile n 1 from rfl,
      odd_one (show (1 / 2 : ℝ) ^ n ≤ b from le_rfl) hb', odd_one hb' le_rfl, mul_one]
  have he : D t = 2 ^ n := by
    rw [ht, hzero, hone, sub_zero, sub_zero, show b = (1 / 2 : ℝ) ^ n from rfl,
      div_pow, one_pow, one_div, one_div, inv_inv]
  refine ⟨(t, 1), ?_⟩
  calc
    _ = D t := he.symm
    _ ≤ ‖D t‖ := le_abs_self _
    _ ≤ ‖fderiv ℝ (plateauField n) (t, 1)‖ * ‖((1, 0) : Point)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = _ := by simp [Prod.norm_def]

/-- Supremum in the norm induced by the maximum norm on the coordinate pair.
The derivative range is nonempty and bounded at every level. -/
def plateauGradient (n : ℕ) : ℝ := sSup (Set.range (fun z => ‖fderiv ℝ (plateauField n) z‖))

theorem plateau_gradient_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (2 : ℝ) ^ n ≤ plateauGradient n ∧
      plateauGradient n ≤ C * 2 ^ n := by
  obtain ⟨C, hC, h⟩ := plateau_gradient_upper
  refine ⟨C, hC, fun n => ?_⟩
  have hle : ∀ r ∈ Set.range (fun z => ‖fderiv ℝ (plateauField n) z‖), r ≤ C * 2 ^ n := by
    rintro _ ⟨z, rfl⟩
    exact h n z
  obtain ⟨z, hz⟩ := plateau_gradient_lower n
  exact ⟨hz.trans (le_csSup ⟨_, hle⟩ ⟨z, rfl⟩), csSup_le (Set.range_nonempty _) hle⟩

/-- Quadratic dependence on the logarithm of the actual gradient supremum
is realized by smooth unit-height data of uniformly bounded support. -/
theorem plateau_log_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∃ u, Velocity single (plateauField n) u ∧
      c * (1 + log (plateauGradient n)) ^ 2 ≤ -(fderiv ℝ u 0 (1, 0)).1 := by
  obtain ⟨C, hC, h⟩ := plateau_gradient_bounds
  refine ⟨gain / (2 * (C + 2) ^ 2), div_pos gain_pos (by positivity), fun n hn => ?_⟩
  obtain ⟨u, hu, _, hs⟩ := plateau_velocity_lower n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hg : 1 ≤ plateauGradient n := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (h n).1
  have hl : 1 + log (plateauGradient n) ≤ (C + 2) * n := by
    have hh := log_le_log (zero_lt_one.trans_le hg) (h n).2
    rw [log_mul hC.ne' (by positivity), log_pow] at hh
    have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [log_le_self hC.le, mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hn' hC.le]
  refine ⟨u, hu, le_trans ?_ hs⟩
  calc
    _ ≤ gain / (2 * (C + 2) ^ 2) * ((C + 2) * n) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [log_nonneg hg]) hl 2)
        (div_pos gain_pos (by positivity)).le
    _ = gain * ((n : ℝ) ^ 2 / 2) := by
      have hp : 0 < C + 2 := by positivity
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) gain_pos.le

end LogEuler.Plane
