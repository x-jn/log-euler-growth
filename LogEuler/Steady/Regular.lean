/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Steady.Core

/-! Smoothness of a saturated fixed point by differentiating its velocity convolution. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Steady

private def dir (g : Field) (d : Point) : Field := fun x => fderiv ℝ g x d

/-- Uniform bounds are needed in space, with no uniformity in the order or direction. -/
private def Good : ℕ → Field → Prop
  | 0, g => Continuous g ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M
  | n+1, g => Good n g ∧ Differentiable ℝ g ∧ ∀ d : Point, Good n (dir g d)

variable {n : ℕ} {g f k : Field}

private theorem Good.base (h : Good n g) : Good 0 g := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

private theorem Good.add (hf : Good n f) (hg : Good n g) : Good n (f + g) := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨cf, A, hA, ha⟩ := hf
    obtain ⟨cg, B, hB, hb⟩ := hg
    exact ⟨cf.add cg, A+B, add_nonneg hA hB,
      fun x => (norm_add_le _ _).trans (add_le_add (ha x) (hb x))⟩
  | succ n ih =>
    refine ⟨ih hf.1 hg.1, hf.2.1.add hg.2.1, fun d => ?_⟩
    have h : dir (f+g) d = dir f d + dir g d := by
      funext x
      unfold dir
      rw [fderiv_add (hf.2.1 x) (hg.2.1 x)]
      rfl
    rw [h]
    exact ih (hf.2.2 d) (hg.2.2 d)

private theorem Good.mul (hf : Good n f) (hg : Good n g) : Good n (f * g) := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨cf, A, hA, ha⟩ := hf
    obtain ⟨cg, B, hB, hb⟩ := hg
    refine ⟨cf.mul cg, A*B, mul_nonneg hA hB, fun x => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (ha x) (hb x) (norm_nonneg _) hA
  | succ n ih =>
    refine ⟨ih hf.1 hg.1, hf.2.1.mul hg.2.1, fun d => ?_⟩
    have h : dir (f*g) d = f * dir g d + g * dir f d := by
      funext x
      unfold dir
      rw [fderiv_mul (hf.2.1 x) (hg.2.1 x)]
      rfl
    rw [h]
    exact (ih hf.1 (hg.2.2 d)).add (ih hg.1 (hf.2.2 d))

private theorem components (D : Point →L[ℝ] ℝ) (v : Point) :
    D v = D (1,0) * v.1 + D (0,1) * v.2 := by
  calc
    D v = D (v.1 • ((1,0) : Point) + v.2 • ((0,1) : Point)) := by
      congr 1
      ext <;> simp
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

private theorem Good.smooth (hg : Good n g) : ContDiff ℝ n g := by
  induction n generalizing g with
  | zero => simpa only [Nat.cast_zero, contDiff_zero] using hg.1
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨hg.2.1, by simp, ?_⟩
    have h : fderiv ℝ g = dir g (1,0) • (fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ) +
        dir g (0,1) • (fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      funext x
      apply ContinuousLinearMap.ext
      exact components (fderiv ℝ g x)
    rw [h]
    exact ((ih (hg.2.2 (1,0))).smul contDiff_const).add
      ((ih (hg.2.2 (0,1))).smul contDiff_const)

private theorem Good.bound (hg : Good (n+1) g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖fderiv ℝ g x‖ ≤ B := by
  obtain ⟨A, hA, ha⟩ := (hg.2.2 (1,0)).base.2
  obtain ⟨B, hB, hb⟩ := (hg.2.2 (0,1)).base.2
  refine ⟨A+B, add_nonneg hA hB, fun x => ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg hA hB) fun v => ?_⟩
  rw [components _ v, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (ha x) (norm_fst_le v) (norm_nonneg _) hA
  · rw [norm_mul]
    exact mul_le_mul (hb x) (norm_snd_le v) (norm_nonneg _) hB

private def conv (k g : Field) : Field := fun x => ∫ z, k z * g (x-z)

private theorem conv_integrable (hk : Integrable k) (hg : Good 0 g) (x : Point) :
    Integrable (fun z => k z * g (x-z)) := by
  obtain ⟨hc, B, _, hb⟩ := hg
  refine (hk.norm.mul_const B).mono'
    (hk.aestronglyMeasurable.mul
      (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

private theorem conv_base (hk : Integrable k) (hg : Good 0 g) : Good 0 (conv k g) := by
  obtain ⟨B, _, hb⟩ := hg.2
  have hi := hk.norm.mul_const B
  have hm (x : Point) : ∀ᵐ z : Point, ‖k z * g (x-z)‖ ≤ ‖k z‖ * B := by
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have hb' (x : Point) := norm_integral_le_of_norm_le hi (hm x)
  refine ⟨?_, _, (norm_nonneg _).trans (hb' 0), hb'⟩
  exact continuous_of_dominated (F := fun x z => k z * g (x-z))
    (fun x => (conv_integrable hk hg x).aestronglyMeasurable) hm hi
    (Eventually.of_forall fun z => continuous_const.mul
      (hg.1.comp (continuous_id.sub continuous_const)))

private theorem conv_deriv (hk : Integrable k) (hg : Good (n+1) g) (x : Point) :
    Integrable (fun z => k z • fderiv ℝ g (x-z)) ∧
    HasFDerivAt (conv k g) (∫ z, k z • fderiv ℝ g (x-z)) x := by
  obtain ⟨B, _, hb⟩ := hg.bound
  have hi := hk.norm.mul_const B
  have hc : Continuous (fderiv ℝ g) := hg.smooth.continuous_fderiv (by simp)
  have hm : AEStronglyMeasurable (fun z => k z • fderiv ℝ g (x-z)) volume :=
    hk.aestronglyMeasurable.smul (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hb' (z y : Point) : ‖k z • fderiv ℝ g (y-z)‖ ≤ ‖k z‖ * B := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  refine ⟨hi.mono' hm (Eventually.of_forall fun z => hb' z x), ?_⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y z => k z * g (y-z)) (F' := fun y z => k z • fderiv ℝ g (y-z))
    univ_mem
    (Eventually.of_forall fun y => (conv_integrable hk hg.base y).aestronglyMeasurable)
    (conv_integrable hk hg.base x) hm (Eventually.of_forall fun z y _ => hb' z y)
    hi (Eventually.of_forall fun z y _ => ?_)
  exact ((hg.2.1 (y-z)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const z)).const_mul (k z)

private theorem Good.conv (hg : Good n g) (hk : Integrable k) : Good n (conv k g) := by
  induction n generalizing g with
  | zero => exact conv_base hk hg
  | succ n ih =>
    refine ⟨ih hg.1, fun x => (conv_deriv hk hg x).2.differentiableAt, fun d => ?_⟩
    have h : dir (Steady.conv k g) d = Steady.conv k (dir g d) := by
      funext x
      unfold dir
      rw [(conv_deriv hk hg x).2.fderiv,
        ContinuousLinearMap.integral_apply (conv_deriv hk hg x).1 d]
      rfl
    rw [h]
    exact ih (hg.2.2 d)

private theorem stream_good (hg : Good n g) (hr : rot (stream g) = vel g) (d : Point) :
    Good n (dir (stream g) d) := by
  let L : Point →L[ℝ] ℝ :=
    d.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - d.2 • ContinuousLinearMap.fst ℝ ℝ ℝ
  have h : dir (stream g) d = conv (fun z => L (singleKernel z)) g := by
    funext x
    have hi : Integrable (fun z => g (x-z) • singleKernel z) := by
      obtain ⟨hc, B, _, hb⟩ := hg.base
      exact singleKernel_integrable.bdd_smul B
        (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun z => hb (x-z))
    calc
      dir (stream g) d x = L (rot (stream g) x) := by
        change fderiv ℝ (stream g) x d = d.1 * fderiv ℝ (stream g) x (1,0) -
          d.2 * (-fderiv ℝ (stream g) x (0,1))
        rw [components _ d]
        ring
      _ = L (∫ z, g (x-z) • singleKernel z) := by rw [hr]; rfl
      _ = _ := by
        rw [← L.integral_comp_comm hi]
        apply integral_congr_ae
        filter_upwards with z
        rw [map_smul, smul_eq_mul, mul_comm]
  rw [h]
  exact hg.conv (L.integrable_comp singleKernel_integrable)

private theorem dir_comp {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hg : Differentiable ℝ g)
    (d : Point) : dir (F ∘ g) d = (deriv F ∘ g) * dir g d := by
  funext x
  unfold dir
  rw [(((contDiff_infty_iff_deriv.mp hF).1 (g x)).hasDerivAt.comp_hasFDerivAt x
    (hg x).hasFDerivAt).fderiv]
  rfl

private theorem compact_comp (hg : Differentiable ℝ g) (hh : ∀ d, Good n (dir g d))
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) : Good n (F ∘ g) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨B, hb⟩ := hc.exists_bound_of_continuous hF.continuous
    exact ⟨hF.continuous.comp hg.continuous, B, (norm_nonneg _).trans (hb 0), fun x => hb (g x)⟩
  | succ n ih =>
    obtain ⟨hd, hs⟩ := contDiff_infty_iff_deriv.mp hF
    have h' (d : Point) : Good n (dir g d) := (hh d).1
    refine ⟨ih h' hF hc, hd.comp hg, fun d => ?_⟩
    rw [dir_comp hF hg]
    exact (ih h' hs hc.deriv).mul (h' d)

theorem sigmoid_tail {ε : ℝ} (he : 0 < ε) :
    HasCompactSupport (deriv (fun t => sigmoid (t/ε))) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -ε) (b := ε))
  intro x hx
  rcases lt_or_ge x (-ε) with h|h
  · have heq : (fun t => sigmoid (t/ε)) =ᶠ[𝓝 x] (fun _ => (-1 : ℝ)) := by
      filter_upwards [Iio_mem_nhds h] with t ht
      have ht' : t/ε ≤ -1 := (div_le_iff₀ he).mpr (by linarith [show t < -ε from ht])
      rw [sigmoid, smoothTransition.zero_of_nonpos (by linarith : t/ε ≤ 0),
        smoothTransition.one_of_one_le (by linarith : 1 ≤ -(t/ε))]
      norm_num
    exact heq.deriv_eq.trans (deriv_const x _)
  · have h' : ε < x := lt_of_not_ge (fun hx' => hx ⟨h, hx'⟩)
    have heq : (fun t => sigmoid (t/ε)) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds h'] with t ht
      have ht' : 1 ≤ t/ε := (le_div_iff₀ he).mpr (by simpa using (show ε < t from ht).le)
      rw [sigmoid, smoothTransition.one_of_one_le ht',
        smoothTransition.zero_of_nonpos (by linarith : -(t/ε) ≤ 0), sub_zero]
    exact heq.deriv_eq.trans (deriv_const x _)

/-- Smoothness for the saturated fixed point. Every spatial derivative may be
passed onto the profile in the velocity convolution against the fixed L¹ kernel. -/
theorem bootstrap {g : Field} {ε : ℝ} (he : 0 < ε) (hg : Bdd g) (hu : g = Update ε g)
    (hd : Differentiable ℝ (stream g)) (hr : rot (stream g) = vel g) : ContDiff ℝ ∞ g := by
  let F : ℝ → ℝ := fun t => sigmoid (t/ε)
  have hs : ContDiff ℝ ∞ F := by unfold F sigmoid; fun_prop
  obtain ⟨hdF, hsF⟩ := contDiff_infty_iff_deriv.mp hs
  have heq : g = F ∘ stream g := hu
  have hdg : Differentiable ℝ g := by rw [heq]; exact hdF.comp hd
  have hall (n : ℕ) : Good n g := by
    induction n with
    | zero => exact ⟨hdg.continuous, 1, zero_le_one, fun x => by
        rw [Real.norm_eq_abs]; exact hg.2 x⟩
    | succ n ih =>
      have h := stream_good ih hr
      refine ⟨ih, hdg, fun d => ?_⟩
      rw [heq, dir_comp hs hd]
      exact (compact_comp hd h hsF (sigmoid_tail he)).mul (h d)
  exact contDiff_infty.mpr fun n => (hall n).smooth

end LogEuler.Plane.Steady
