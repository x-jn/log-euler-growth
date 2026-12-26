/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.VelocityMix
public import LogEuler.VelocityHeat
public import LogEuler.MixNorm
public import LogEuler.Uniqueness

/-!
# A planar convolution formula and uniqueness for the exact single logarithm

The Gaussian formulas give a velocity kernel in L¹. Its absolute integral
controls differences of velocities uniformly on the plane and supplies the
multiplier estimate used by the maximum principle on a closed time slab.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace LogEuler.Plane

/-- Fourier and spatial formulas for the rotated heat gradient. -/
theorem heatVector_eq_velocityHeat {h : ℝ} (hh : 0 < h) (z : Point) :
    heatVector h z = velocityHeat h z := by
  let g := fun k : Point => (heatMultiplier h k * sin (dot k z)) • (k.2, -k.1)
  have hi : Integrable g := heatVector_freq_integrable hh z
  apply Prod.ext
  · have he : (∫ k, (g k).1) = (∫ k, g k).1 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hi
    change ((2 * π)^2)⁻¹ * (∫ k, g k).1 = _
    rw [← he, ← velocityHeat_first hh z]
    congr 1
    apply integral_congr_ae
    filter_upwards with k
    simp only [g, Prod.smul_fst, smul_eq_mul]
    ring
  · have he : (∫ k, (g k).2) = (∫ k, g k).2 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hi
    change ((2 * π)^2)⁻¹ * (∫ k, g k).2 = _
    rw [← he, ← velocityHeat_second hh z]
    congr 1
    apply integral_congr_ae
    filter_upwards with k
    simp only [g, Prod.smul_snd, smul_eq_mul]
    ring

/-- Physical-space velocity kernel, with weight on the open parameter strip. -/
def singleKernel (z : Point) : Point :=
  ∫ p in mixDomain, exp (-p.2) • velocityHeat (p.1 * p.2) z

/-- Radial coefficient at squared radius `q`. The chosen value at zero is used
only in a product with the zero vector. -/
def singleRadial (q : ℝ) : ℝ :=
  if 0 < q then
    ∫ p in mixDomain, exp (-p.2) *
      (exp (-q / (4 * (p.1*p.2))) / (8 * π * (p.1*p.2)^2))
  else 0

private def radialTerm (q : ℝ) (p : Point) : ℝ :=
  exp (-p.2) * (exp (-q / (4 * (p.1*p.2))) / (8 * π * (p.1*p.2)^2))

private theorem heat_coefficient_bound {q h : ℝ} (hq : 0 < q) (hh : 0 < h) :
    exp (-q / (4 * h)) / (8 * π * h^2) ≤ 4 / (π * q^2) := by
  have he := Real.pow_div_factorial_le_exp (q / (4 * h)) (by positivity) 2
  norm_num at he
  rw [neg_div, exp_neg]
  calc
    _ ≤ ((q / (4 * h)) ^ 2 / 2)⁻¹ / (8 * π * h ^ 2) :=
      div_le_div_of_nonneg_right (by
        simpa only [one_div] using one_div_le_one_div_of_le (by positivity) he) (by positivity)
    _ = _ := by field_simp; ring

private theorem radialTerm_integrable {q : ℝ} (hq : 0 < q) :
    IntegrableOn (radialTerm q) mixDomain := by
  refine (mix_integrable.integrable.mul_const (4 / (π * q^2))).mono' ?_ ?_
  · unfold radialTerm
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
  have hh := mul_pos hp.1.1 hp.2
  unfold radialTerm
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (heat_coefficient_bound hq hh) (exp_pos _).le

private theorem integral_mix_pos {g : Point → ℝ} (hi : IntegrableOn g mixDomain)
    (hp : ∀ p ∈ mixDomain, 0 < g p) : 0 < ∫ p in mixDomain, g p := by
  have hn : 0 ≤ᵐ[volume.restrict mixDomain] g := by
    filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p ha using (hp p ha).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn hi,
    Set.inter_eq_self_of_subset_right (show mixDomain ⊆ Function.support g from
      fun p h => (hp p h).ne')]
  have ho : IsOpen mixDomain := isOpen_Ioo.prod isOpen_Ioi
  have hne : mixDomain.Nonempty := ⟨(1/2, 1), ⟨by norm_num, by norm_num⟩, by norm_num⟩
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact ho.measure_pos _ hne

theorem singleRadial_pos {q : ℝ} (hq : 0 < q) : 0 < singleRadial q := by
  rw [singleRadial, ite_eq_left hq]
  apply integral_mix_pos (radialTerm_integrable hq)
  intro p hp
  have hh := mul_pos hp.1.1 hp.2
  unfold radialTerm
  positivity

/-- The radial velocity coefficient is strictly decreasing at every positive scale. -/
theorem singleRadial_strictAnti : StrictAntiOn singleRadial (Ioi 0) := by
  intro q hq r hr hqr
  change 0 < q at hq
  change 0 < r at hr
  rw [singleRadial, singleRadial, ite_eq_left hq, ite_eq_left hr, ← sub_pos]
  change 0 < (∫ p in mixDomain, radialTerm q p) - ∫ p in mixDomain, radialTerm r p
  rw [← integral_sub (radialTerm_integrable hq).integrable (radialTerm_integrable hr).integrable]
  apply integral_mix_pos ((radialTerm_integrable hq).sub (radialTerm_integrable hr))
  intro p hp
  have hh := mul_pos hp.1.1 hp.2
  rw [Pi.sub_apply, sub_pos]
  unfold radialTerm
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (exp_lt_exp.mpr
      (div_lt_div_of_pos_right (neg_lt_neg hqr) (by positivity))) (by positivity)) (exp_pos _)

/-- Every parameter integral defining the vector kernel converges absolutely,
including at the origin where the integrand vanishes. -/
theorem singleKernel_point_integrable (z : Point) :
    IntegrableOn (fun p : Point => exp (-p.2) • velocityHeat (p.1 * p.2) z) mixDomain := by
  rcases (sq_nn z).eq_or_lt with hz | hz
  · have h₁ : z.1 = 0 := by unfold sq at hz; nlinarith [sq_nonneg z.2]
    have h₂ : z.2 = 0 := by unfold sq at hz; nlinarith [sq_nonneg z.1]
    simp [velocityHeat, h₁, h₂]
  simp_rw [velocityHeat, smul_smul]
  exact (radialTerm_integrable hz).integrable.smul_const (z.2, -z.1)

theorem singleKernel_radial (z : Point) :
    singleKernel z = singleRadial (sq z) • (z.2, -z.1) := by
  rcases (sq_nn z).eq_or_lt with hz | hz
  · have h₁ : z.1 = 0 := by unfold sq at hz; nlinarith [sq_nonneg z.2]
    have h₂ : z.2 = 0 := by unfold sq at hz; nlinarith [sq_nonneg z.1]
    simp [singleKernel, velocityHeat, h₁, h₂]
  simp only [singleKernel, velocityHeat, Nat.cast_ofNat, smul_smul, integral_smul_const, singleRadial, ite_eq_left hz]

theorem singleKernel_odd (z : Point) : singleKernel (-z) = -singleKernel z := by
  rw [singleKernel_radial, singleKernel_radial]
  simp [sq]

private def blend (p z : Point) : Point :=
  exp (-p.2) • velocityHeat (p.1 * p.2) z

private theorem blend_norm_bound {p : Point} (hp : p ∈ mixDomain) :
    (∫ z, ‖blend p z‖) ≤ exp (-p.2) * (2 / √(p.1 * p.2)) := by
  have hh := mul_pos hp.1.1 hp.2
  simp_rw [blend, norm_smul, Real.norm_of_nonneg (exp_pos _).le, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (velocityHeat_l1 hh).2 (exp_pos _).le

private theorem blend_integrable :
    Integrable (Function.uncurry blend) ((volume.restrict mixDomain).prod volume) := by
  have hm : AEStronglyMeasurable (Function.uncurry blend)
      ((volume.restrict mixDomain).prod volume) := by
    change AEStronglyMeasurable (fun q : Point × Point => blend q.1 q.2) _
    unfold blend velocityHeat sq
    fun_prop
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
    exact (velocityHeat_l1 (mul_pos hp.1.1 hp.2)).1.smul (exp (-p.2))
  · refine mix_norm_integrable.integrable.mono' hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact blend_norm_bound hp

/-- The exact logarithmic velocity kernel is absolutely integrable on the full plane. -/
theorem singleKernel_integrable : Integrable singleKernel :=
  blend_integrable.integral_prod_right

/-- An explicit L¹ bound for the maximum norm on pairs. -/
theorem singleKernel_l1 : (∫ z, ‖singleKernel z‖) ≤ 4 * √π := by
  have hi := blend_integrable
  have hn : Integrable (Function.uncurry (fun p z => ‖blend p z‖))
      ((volume.restrict mixDomain).prod volume) := hi.norm
  calc
    _ ≤ ∫ z, ∫ p in mixDomain, ‖blend p z‖ :=
      integral_mono singleKernel_integrable.norm hi.integral_norm_prod_right
        (fun _ => norm_integral_le_integral_norm _)
    _ = ∫ p in mixDomain, ∫ z, ‖blend p z‖ := (integral_integral_swap hn).symm
    _ ≤ ∫ p in mixDomain, exp (-p.2) * (2 / √(p.1 * p.2)) := by
      refine integral_mono_ae hi.integral_norm_prod_left mix_norm_integrable.integrable ?_
      filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
      exact blend_norm_bound hp
    _ = _ := mix_norm_eq

variable {f g : Field} {u v : Point → Point}

private theorem rapid_uniform_bound (hf : Rapid f) : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C := by
  obtain ⟨C,h⟩ := hf.2 0 0
  exact ⟨C, fun z => by simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using h z⟩

theorem singleKernel_pair_integrable (hf : Rapid f) (x : Point) :
    Integrable (fun z => f (x - z) • singleKernel z) := by
  obtain ⟨C, hb⟩ := rapid_uniform_bound hf
  have hc : Continuous (fun z => f (x - z)) :=
    hf.1.continuous.comp (continuous_const.sub continuous_id)
  exact singleKernel_integrable.bdd_smul C hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => hb (x - z))

private theorem velocity_pair_fubini (hf : Rapid f) (x : Point) :
    Integrable (Function.uncurry (fun p z => f (x - z) • blend p z))
      ((volume.restrict mixDomain).prod volume) := by
  obtain ⟨C, hb⟩ := rapid_uniform_bound hf
  have hc : Continuous (fun t : Point × Point => f (x - t.2)) :=
    hf.1.continuous.comp (continuous_const.sub continuous_snd)
  exact blend_integrable.bdd_smul C hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => hb (x - t.2))

private theorem reflect_integral (F : Point → Point) (x : Point) :
    (∫ z, F (x - z)) = ∫ z, F z := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact integral_sub_left_eq_self F _ x

/-- No limiting prescription at infinity or principal value is needed for velocity. -/
theorem Velocity.single_kernel (hv : Velocity single f u) (hf : Rapid f) (x : Point) :
    u x = ∫ z, f (x - z) • singleKernel z := by
  rw [(hv.single_heat hf x).2]
  calc
    _ = ∫ p in mixDomain, ∫ z, f (x - z) • blend p z := by
      apply setIntegral_congr_fun measurableSet_mixDomain
      intro p hp
      have hh := mul_pos hp.1.1 hp.2
      dsimp only
      rw [← reflect_integral (fun z => f z • heatVector (p.1 * p.2) (x - z)) x,
        ← integral_smul]
      apply integral_congr_ae
      filter_upwards with z
      rw [sub_sub_cancel, heatVector_eq_velocityHeat hh, smul_comm]
      rfl
    _ = ∫ z, ∫ p in mixDomain, f (x - z) • blend p z :=
      integral_integral_swap (velocity_pair_fubini hf x)
    _ = _ := by simp_rw [integral_smul]; rfl

/-- Cancellation on the whole plane follows from reflection and oddness. -/
theorem singleKernel_integral : (∫ z, singleKernel z) = 0 := by
  have he := reflect_integral singleKernel 0
  simp only [zero_sub, singleKernel_odd, integral_neg] at he
  apply Prod.ext
  · have h := congrArg Prod.fst he
    simp only [Prod.fst_neg] at h
    rw [Prod.fst_zero]
    linarith
  · have h := congrArg Prod.snd he
    simp only [Prod.snd_neg] at h
    rw [Prod.snd_zero]
    linarith

theorem Velocity.single_cancel (hv : Velocity single f u) (hf : Rapid f) (x : Point) :
    u x = ∫ z, (f (x - z) - f x) • singleKernel z := by
  have hc : Integrable (fun z => f x • singleKernel z) := singleKernel_integrable.smul (f x)
  simp_rw [sub_smul, integral_sub (singleKernel_pair_integrable hf x) hc, integral_smul,
    singleKernel_integral, smul_zero, sub_zero]
  exact hv.single_kernel hf x

/-- The multiplier is Lipschitz for differences in the uniform norm.
The constant is independent of support, gradients and time. -/
theorem Velocity.single_difference (hu : Velocity single f u) (hv : Velocity single g v)
    (hf : Rapid f) (hg : Rapid g) {A : ℝ} (ha : 0 ≤ A) (hA : ∀ y, |f y - g y| ≤ A) (x : Point) :
    ‖u x - v x‖ ≤ 4 * √π * A := by
  rw [hu.single_kernel hf x, hv.single_kernel hg x,
    ← integral_sub (singleKernel_pair_integrable hf x) (singleKernel_pair_integrable hg x)]
  calc
    _ ≤ ∫ z, A * ‖singleKernel z‖ := by
      refine norm_integral_le_of_norm_le (singleKernel_integrable.norm.const_mul A) ?_
      filter_upwards with z
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul, mul_comm A]
      exact mul_le_mul_of_nonneg_right singleKernel_l1 ha

theorem velocityBound_single : VelocityBound single := by
  refine ⟨4 * √π, by positivity, ?_⟩
  intro f g u v hf hg hu hv A ha hA x
  exact hu.single_difference hv hf hg ha hA x

/-- Smooth solutions of the single-logarithmic equation agree on each common slab. -/
theorem unique_single : Unique single :=
  unique_of_velocityBound velocityBound_single

end LogEuler.Plane
