/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Steady.Core
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Compact truncation of a steady profile

Multiplication by a slowly varying cutoff nearly commutes with the exact
velocity operator. The error tends to zero uniformly by integrability of
the kernel, with no assumption on its first moment or on decay of the
untruncated profile.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ContDiff
namespace LogEuler.Plane.Steady

variable {g χ : Field} {M a t : ℝ}

def base (x : Point) : ℝ := smoothTransition (3 - sq x)

theorem base_compact : HasCompactSupport base := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := (-2:ℝ)) (b := 2)).prod (isCompact_Icc (a := (-2:ℝ)) (b := 2))) ?_
  intro z hz
  have h : sq z < 3 := by
    by_contra! h
    exact hz (smoothTransition.zero_of_nonpos (sub_nonpos.mpr h))
  unfold sq at h
  change (-2 ≤ z.1 ∧ z.1 ≤ 2) ∧ (-2 ≤ z.2 ∧ z.2 ≤ 2)
  constructor
  · exact ⟨by nlinarith [sq_nonneg z.2], by nlinarith [sq_nonneg z.2]⟩
  · exact ⟨by nlinarith [sq_nonneg z.1], by nlinarith [sq_nonneg z.1]⟩

theorem base_smooth : ContDiff ℝ ∞ base := by
  unfold base sq
  fun_prop

def cut (t : ℝ) (x : Point) : ℝ := base (t • x)

theorem cut_range (t : ℝ) (x : Point) : cut t x ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem cut_smooth (t : ℝ) : ContDiff ℝ ∞ (cut t) :=
  base_smooth.comp (t • (1 : Point →L[ℝ] Point)).contDiff

theorem cut_one (ht : t ∈ Ioc (0:ℝ) 1) {x : Point} (hx : ‖x‖ ≤ 1) : cut t x = 1 := by
  have hz : ‖t • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_right ht.1.le hx).trans ht.2
  have h1 := (norm_fst_le _).trans hz
  have h2 := (norm_snd_le _).trans hz
  rw [Real.norm_eq_abs, abs_le] at h1 h2
  apply smoothTransition.one_of_one_le
  unfold sq
  nlinarith

theorem small_cut (ha : 0 < a) :
    ∃ t ∈ Ioc (0:ℝ) 1, ∀ x, ‖fderiv ℝ (cut t) x‖ ≤ a := by
  have hb := rapid_of_smooth_compact base_smooth base_compact
  have hs := hb.slope_nonneg
  let t := min 1 (a / (1 + slope base))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have he : t * (1 + slope base) ≤ a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨t, ⟨ht, min_le_left _ _⟩, ?_⟩
  intro x
  let S := t • (1 : Point →L[ℝ] Point)
  have hS : ‖S‖ ≤ t := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm ht.le ?_
    intro d hd
    change ‖t • d‖ ≤ t
    rw [norm_smul, Real.norm_of_nonneg ht.le, hd, mul_one]
  have hF := (base_smooth.differentiable (by simp) (S x)).hasFDerivAt.comp x S.hasFDerivAt
  change ‖fderiv ℝ (base ∘ S) x‖ ≤ a
  rw [hF.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul (hb.le_slope _) hS (norm_nonneg _) hs).trans (by linarith)

/-- The cutoff difference is bounded by its oscillation and by its slope
times the separation. The absolute value allows a two-sided limit at zero. -/
def errorTerm (a : ℝ) (z : Point) : ℝ :=
  min 1 (|a| * ‖z‖) * ‖singleKernel z‖

theorem error_measurable (a : ℝ) : AEStronglyMeasurable (errorTerm a) volume := by
  have h : Continuous (fun z : Point => min 1 (|a| * ‖z‖)) := by fun_prop
  exact h.aestronglyMeasurable.mul singleKernel_integrable.norm.aestronglyMeasurable

theorem error_bound (a : ℝ) (z : Point) : ‖errorTerm a z‖ ≤ ‖singleKernel z‖ := by
  unfold errorTerm
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)

theorem choose_precision (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a ∈ Ioc (0:ℝ) 1, a * (4 * √π) + M * (∫ z, errorTerm a z) ≤ δ := by
  have hi : Tendsto (fun a => ∫ z, errorTerm a z) (𝓝 (0:ℝ)) (𝓝 (∫ _z : Point, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖singleKernel z‖)
      (Eventually.of_forall error_measurable)
      (Eventually.of_forall fun a => Eventually.of_forall (error_bound a))
      singleKernel_integrable.norm ?_
    filter_upwards with z
    have hc : Continuous (fun a => errorTerm a z) := by unfold errorTerm; fun_prop
    simpa [errorTerm] using hc.tendsto 0
  rw [integral_zero] at hi
  have ht : Tendsto (fun a => a * (4 * √π) + M * (∫ z, errorTerm a z)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := ((tendsto_id (α := ℝ) (x := 𝓝 (0:ℝ))).mul_const (4 * √π)).add (hi.const_mul M)
    simpa only [id_eq, zero_mul, mul_zero, zero_add] using h.mono_left nhdsWithin_le_nhds
  have hu : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨a, ha, h⟩ := (hu.and (ht.eventually (gt_mem_nhds hδ))).exists
  exact ⟨a, ha, h.le⟩

theorem vel_integrable (hg : Bdd g) (x : Point) :
    Integrable (fun z => g (x-z) • singleKernel z) := by
  have hm : Measurable (fun z => g (x-z)) := hg.1.comp (measurable_const.sub measurable_id)
  exact singleKernel_integrable.bdd_smul 1 hm.aestronglyMeasurable
    (Eventually.of_forall fun z => hg.2 (x-z))

theorem vel_bound (hg : Bdd g) (x : Point) : ‖vel g x‖ ≤ 4 * √π := by
  refine le_trans (norm_integral_le_of_norm_le singleKernel_integrable.norm ?_) singleKernel_l1
  filter_upwards with z
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg.2 _)

theorem bounded_mul (hg : Bdd g) (hd : ContDiff ℝ ∞ χ)
    (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1) : Bdd (g * χ) := by
  refine ⟨hg.1.mul hd.continuous.measurable, fun z => ?_⟩
  rw [Pi.mul_apply, abs_mul, abs_of_nonneg (hc z).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hc z).2).trans (hg.2 z)

theorem commutator (hg : Bdd g) (hd : ContDiff ℝ ∞ χ)
    (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1) (hdχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ a) (x : Point) :
    ‖vel (g * χ) x - χ x • vel g x‖ ≤ ∫ z, errorTerm a z := by
  have hi := vel_integrable (bounded_mul hg hd hc) x
  have hj : Integrable (fun z => χ x • g (x-z) • singleKernel z) :=
    (vel_integrable hg x).smul (χ x)
  rw [vel, vel, ← integral_smul, ← integral_sub hi hj]
  refine norm_integral_le_of_norm_le
    (singleKernel_integrable.norm.mono' (error_measurable a)
      (Eventually.of_forall (error_bound a))) ?_
  filter_upwards with z
  have hdiff : |χ (x-z) - χ x| ≤ min 1 (|a| * ‖z‖) := by
    refine le_min (abs_le.mpr ⟨?_, ?_⟩) ?_
    · linarith only [(hc (x-z)).1, (hc x).2]
    · linarith only [(hc (x-z)).2, (hc x).1]
    have h := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd.differentiable (by simp) y) (fun y _ => hdχ y)
      (mem_univ x) (mem_univ (x-z))
    rw [Real.norm_eq_abs, sub_right_comm, sub_self, zero_sub, norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  change ‖(g (x-z) * χ (x-z)) • singleKernel z - χ x • (g (x-z) • singleKernel z)‖ ≤ _
  rw [smul_smul, ← sub_smul, norm_smul, Real.norm_eq_abs,
    show g (x-z) * χ (x-z) - χ x * g (x-z) = g (x-z) * (χ (x-z) - χ x) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) (hg.2 _)).trans hdiff) (norm_nonneg _)

theorem product_slope (hg : Bdd g) (hd : ContDiff ℝ ∞ g)
    (hb : ∀ x, ‖fderiv ℝ g x‖ ≤ M) (hχ : ContDiff ℝ ∞ χ)
    (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1) (hdχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ a) (ha : a ≤ 1) :
    slope (g * χ) ≤ M+1 := by
  apply slope_le
  intro x
  rw [fderiv_mul (hd.differentiable (by simp) x) (hχ.differentiable (by simp) x)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hc x).1, add_comm M]
  exact add_le_add
    ((mul_le_of_le_one_left (norm_nonneg _) (hg.2 x)).trans ((hdχ x).trans ha))
    ((mul_le_of_le_one_left (norm_nonneg _) (hc x).2).trans (hb x))

theorem product_advection (hm : 1 ≤ M) (hg : Bdd g) (hd : ContDiff ℝ ∞ g)
    (hb : ∀ x, ‖fderiv ℝ g x‖ ≤ M) (ha : ∀ x, fderiv ℝ g x (vel g x) = 0)
    (hχ : ContDiff ℝ ∞ χ) (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hdχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ a) (x : Point) :
    |fderiv ℝ (g * χ) x (vel (g * χ) x)| ≤ a * (4 * √π) + M * (∫ z, errorTerm a z) := by
  let v := vel (g * χ) x
  have h1 : |fderiv ℝ χ x v| ≤ a * (4 * √π) := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ χ x).le_opNorm v).trans
      (mul_le_mul (hdχ x) (vel_bound (bounded_mul hg hχ hc) x)
        (norm_nonneg _) ((norm_nonneg _).trans (hdχ x)))
  have h2 : |fderiv ℝ g x v| ≤ M * (∫ z, errorTerm a z) := by
    have hv : fderiv ℝ g x (v - χ x • vel g x) = fderiv ℝ g x v := by
      rw [map_sub, map_smul, ha x, smul_zero, sub_zero]
    rw [← hv, ← Real.norm_eq_abs]
    exact ((fderiv ℝ g x).le_opNorm _).trans
      (mul_le_mul (hb x) (commutator hg hχ hc hdχ x)
        (norm_nonneg _) (zero_le_one.trans hm))
  rw [fderiv_mul (hd.differentiable (by simp) x) (hχ.differentiable (by simp) x)]
  change |g x * fderiv ℝ χ x v + χ x * fderiv ℝ g x v| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (hc x).1]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hg.2 x)).trans h1)
    ((mul_le_of_le_one_left (abs_nonneg _) (hc x).2).trans h2)

theorem profile_sign (hg : Profile g) : agrees g := by
  have hy (x y : ℝ) (hx : 0 < x) : 0 ≤ y * g (x,y) := by
    rcases lt_trichotomy 0 y with h | h | h
    · exact mul_nonneg h.le (hg.2.2.1 _ ⟨hx,h⟩)
    · rw [← h, zero_mul]
    have hb := hg.2.2.1 (x,-y) ⟨hx,neg_pos.mpr h⟩
    rw [(hg.2.1 x y).2, neg_nonneg] at hb
    exact mul_nonneg_of_nonpos_of_nonpos h.le hb
  rintro ⟨x,y⟩
  change 0 ≤ x * y * g (x,y)
  rw [mul_assoc]
  rcases lt_trichotomy 0 x with h | h | h
  · exact mul_nonneg h.le (hy x y h)
  · rw [← h, zero_mul]
  have hb := hy (-x) y (neg_pos.mpr h)
  rw [(hg.2.1 x y).1, mul_neg, neg_nonneg] at hb
  exact mul_nonneg_of_nonpos_of_nonpos h.le hb

/-- The prescribed square is left unchanged. The cutoff radius can depend
on the tolerance, while the slope increases by at most one. -/
theorem truncate {g : Field} {M r : ℝ} (hm : 1 ≤ M) (hr : 0 < r) (hr' : r ≤ 1)
    (hg : Profile g) (hd : ContDiff ℝ ∞ g) (hb : ∀ x, ‖fderiv ℝ g x‖ ≤ M)
    (ha : ∀ x, fderiv ℝ g x (vel g x) = 0) (hp : ∀ z : Point, r ≤ z.1 → r ≤ z.2 → g z = 1)
    (δ : ℝ) (hδ : 0 < δ) : ∃ A : Field, Flat A (M+1) δ ∧
      ∀ z : Point, r ≤ z.1 → z.1 ≤ 1 → r ≤ z.2 → z.2 ≤ 1 → A z = 1 := by
  obtain ⟨a, ha', he⟩ := choose_precision M hδ
  obtain ⟨t, ht, ht'⟩ := small_cut ha'.1
  have hc : HasCompactSupport (g * cut t) :=
    (base_compact.comp_smul ht.1.ne').mul_left (f := g)
  have h1 (z : Point) (hx : r ≤ z.1) (hx' : z.1 ≤ 1) (hy : r ≤ z.2) (hy' : z.2 ≤ 1) :
      (g * cut t) z = 1 := by
    have hz : ‖z‖ ≤ 1 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hr.trans_le hx),
        abs_of_pos (hr.trans_le hy)]
      exact max_le hx' hy'
    rw [Pi.mul_apply, hp z hx hy, cut_one ht hz, mul_one]
  refine ⟨g * cut t, ⟨?_, product_slope hg.1 hd hb (cut_smooth t) (cut_range t) ht' ha'.2,
    fun x => (product_advection hm hg.1 hd hb ha (cut_smooth t) (cut_range t) ht' x).trans he⟩, h1⟩
  refine ⟨rapid_of_smooth_compact (hd.mul (cut_smooth t)) hc, hc, ?_, ?_,
    (bounded_mul hg.1 (cut_smooth t) (cut_range t)).2, h1 (1,1) hr' le_rfl hr' le_rfl⟩
  · intro x y
    obtain ⟨hx,hy⟩ := hg.2.1 x y
    simp [hx, hy, cut, base, sq]
  · intro z
    rw [Pi.mul_apply, ← mul_assoc]
    exact mul_nonneg (profile_sign hg z) (cut_range t z).1

end LogEuler.Plane.Steady
