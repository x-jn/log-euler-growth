/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Tail.HeatSize
public import LogEuler.Laplace.Laws
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The Euler endpoint without regularizing the low frequencies. Lebesgue
measure on the open heat-time ray has no finite negative power moment.
The weighted spatial integral instead splits at heat time `R²`. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Real Filter
namespace LogEuler.Plane
open Picard Picard.Tail

/-- The exponent-zero symbol gives the original potential `1/q` for positive
squared frequency. -/
theorem euler_law : HeatLaw (doublePower 0) (volume.restrict (Ioi 0)) := by
  refine ⟨ae_restrict_mem measurableSet_Ioi, fun q hq => ?_⟩
  have hn := neg_lt_zero.mpr hq
  have he : (fun h : ℝ => exp (-(h*q))) = (fun h : ℝ => exp (-q*h)) := by
    funext h
    rw [neg_mul, mul_comm h]
  rw [he]
  refine ⟨integrableOn_exp_mul_Ioi hn 0, ?_⟩
  rw [integral_exp_mul_Ioi hn, mul_zero, Real.exp_zero, neg_div_neg_eq]
  simp only [doublePower, rpow_zero]

namespace Euler

private theorem coeff_integral {q : ℝ} (hq : 0 < q) :
    (∫ h in Ioi (0:ℝ), exp (-q / (4*h)) / (8*π*h^2)) = 1 / (2*π*q) := by
  let g := fun r : ℝ => exp ((-q/4) * r) / (8*π)
  have hn : -q/4 < 0 := by linarith
  refine Eq.trans ?_ ((integral_comp_rpow_Ioi g (show (-1:ℝ) ≠ 0 by norm_num)).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro h hh
    have hp := mem_Ioi.mp hh
    dsimp only [g]
    rw [abs_neg, abs_one, one_mul, show (-1:ℝ)-1 = -(2:ℝ) by norm_num,
      rpow_neg hp.le, rpow_two, rpow_neg_one, smul_eq_mul,
      show -q/4 * h⁻¹ = -q/(4*h) by ring]
    ring
  · unfold g
    rw [integral_div, integral_exp_mul_Ioi hn, mul_zero, Real.exp_zero]
    field_simp
    ring

/-- The heat integral agrees pointwise with the Biot–Savart kernel and
converges absolutely. The chosen value at the origin is zero. -/
theorem kernel_formula (z : Point) :
    IntegrableOn (fun h => velocityHeat h z) (Ioi 0) ∧
    heatKernel (volume.restrict (Ioi 0)) z =
      (1 / (2*π*sq z)) • (z.2,-z.1) := by
  rcases (sq_nn z).eq_or_lt with hz | hz
  · have h₁ : z.1 = 0 := by unfold sq at hz; nlinarith [sq_nonneg z.2]
    have h₂ : z.2 = 0 := by unfold sq at hz; nlinarith [sq_nonneg z.1]
    simp [velocityHeat, heatKernel, h₁, h₂]
  have hi : IntegrableOn (fun h => exp (-sq z / (4*h)) / (8*π*h^2)) (Ioi 0) := by
    by_contra hn
    have hzero := integral_undef hn
    rw [coeff_integral hz] at hzero
    exact (show 0 < 1 / (2*π*sq z) by positivity).ne' hzero
  refine ⟨hi.integrable.smul_const (z.2,-z.1), ?_⟩
  rw [heatKernel, integral_smul_const, coeff_integral hz]

private def density (R : ℝ) (x : Point) (h : ℝ) (z : Point) : ℝ :=
  weightR R (x-z) * ‖velocityHeat h z‖

private def mass (R : ℝ) (x : Point) (h : ℝ) : ℝ := ∫ z, density R x h z

private theorem weight_nonneg (R : ℝ) (z : Point) : 0 ≤ weightR R z :=
  inv_nonneg.mpr (by positivity)

private theorem density_nonneg (R : ℝ) (x : Point) (h : ℝ) (z : Point) :
    0 ≤ density R x h z := mul_nonneg (weight_nonneg _ _) (norm_nonneg _)

private theorem density_meas (R : ℝ) (x : Point) :
    Measurable (Function.uncurry (density R x)) := by
  change Measurable (fun p : ℝ × Point => density R x p.1 p.2)
  unfold density weightR velocityHeat sq
  fun_prop

private theorem compare {D : Set ℝ} (hD : MeasurableSet D) {g : ℝ → ℝ}
    (hg : IntegrableOn g D) (R : ℝ) (x : Point) (hb : ∀ h ∈ D, mass R x h ≤ g h) :
    IntegrableOn (mass R x) D ∧ (∫ h in D, mass R x h) ≤ ∫ h in D, g h := by
  have hm : Measurable (mass R x) :=
    ((density_meas R x).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have he := (ae_restrict_mem (μ := volume) hD).mono hb
  have hi : IntegrableOn (mass R x) D := by
    refine hg.integrable.mono' hm.aestronglyMeasurable ?_
    filter_upwards [he] with h hh
    rw [Real.norm_of_nonneg (show 0 ≤ mass R x h from integral_nonneg (density_nonneg R x h))]
    exact hh
  exact ⟨hi, integral_mono_ae hi hg he⟩

private theorem short_time {R : ℝ} (hR : 0 < R) (x : Point) :
    IntegrableOn (mass R x) (Ioc 0 (R^2)) ∧
      (∫ h in Ioc 0 (R^2), mass R x h) ≤ 4*R := by
  have he : -1 < -(1/2 : ℝ) := by norm_num
  have hi : IntegrableOn (fun h : ℝ => h^(-(1/2:ℝ))) (Ioc 0 (R^2)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (sq_nonneg R)).mp
      (intervalIntegral.intervalIntegrable_rpow' he)
  have hb (h : ℝ) (hh : h ∈ Ioc 0 (R^2)) : mass R x h ≤ 2 * h^(-(1/2:ℝ)) := by
    rw [rpow_neg hh.1.le, ← sqrt_eq_rpow, ← div_eq_mul_inv]
    exact (weighted_heat_two_bounds hh.1 hR x).2.1
  obtain ⟨hj,hl⟩ := compare measurableSet_Ioc (hi.integrable.const_mul 2) R x hb
  refine ⟨hj, hl.trans_eq ?_⟩
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (sq_nonneg R),
    integral_rpow (Or.inl he), show -(1/2:ℝ)+1 = 1/2 by norm_num,
    zero_rpow (by norm_num : (1/2:ℝ) ≠ 0), ← sqrt_eq_rpow, sqrt_sq hR.le]
  ring

private theorem long_time {R : ℝ} (hR : 0 < R) (x : Point) :
    IntegrableOn (mass R x) (Ioi (R^2)) ∧
      (∫ h in Ioi (R^2), mass R x h) ≤ 2 * (∫ z, weight z) * R := by
  have he : -(1+1/2 : ℝ) < -1 := by norm_num
  have hp : 0 < R^2 := by positivity
  have hi := integrableOn_Ioi_rpow_of_lt he hp
  have hb (h : ℝ) (hh : h ∈ Ioi (R^2)) :
      mass R x h ≤ ((∫ z, weight z) * R^2) * h^(-(1+1/2:ℝ)) := by
    have hpos := hp.trans (mem_Ioi.mp hh)
    rw [rpow_neg hpos.le, rpow_add hpos, rpow_one, ← sqrt_eq_rpow, ← div_eq_mul_inv]
    exact (weighted_heat_two_bounds hpos hR x).2.2
  obtain ⟨hj,hl⟩ := compare measurableSet_Ioi
    (hi.integrable.const_mul ((∫ z, weight z) * R^2)) R x hb
  refine ⟨hj, hl.trans_eq ?_⟩
  rw [integral_const_mul, integral_Ioi_rpow_of_lt he hp,
    show -(1+1/2:ℝ) + 1 = -(1/2:ℝ) by norm_num, rpow_neg hp.le,
    ← sqrt_eq_rpow, sqrt_sq hR.le]
  field_simp

def bound : ℝ := 4 + 2 * ∫ z, weight z

theorem bound_ge : 1 ≤ bound := by
  have hw : 0 ≤ ∫ z, weight z := integral_nonneg fun z => (weight_pos z).le
  unfold bound
  linarith

private theorem mass_estimate {R : ℝ} (hR : 0 < R) (x : Point) :
    IntegrableOn (mass R x) (Ioi 0) ∧ (∫ h in Ioi 0, mass R x h) ≤ bound * R := by
  obtain ⟨hl, h₁⟩ := short_time hR x
  obtain ⟨hu, h₂⟩ := long_time hR x
  rw [← Ioc_union_Ioi_eq_Ioi (sq_nonneg R)]
  refine ⟨hl.union hu, ?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hl hu]
  exact (add_le_add h₁ h₂).trans_eq (by unfold bound; ring)

local notation "νE" => volume.restrict (Ioi (0:ℝ))

private theorem density_integrable {R : ℝ} (hR : 0 < R) (x : Point) :
    Integrable (Function.uncurry (density R x)) ((νE).prod volume) := by
  refine (integrable_prod_iff (density_meas R x).aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    exact (weighted_heat_two_bounds (mem_Ioi.mp hh) hR x).1
  · apply (mass_estimate hR x).1.integrable.congr
    filter_upwards with h
    apply integral_congr_ae
    exact Eventually.of_forall fun z => (Real.norm_of_nonneg (density_nonneg R x h z)).symm

private theorem velocity_meas :
    Measurable (fun p : ℝ × Point => velocityHeat p.1 p.2) := by
  unfold velocityHeat sq
  fun_prop

/-- A scale-uniform estimate for translated weighted integrals, with an
explicit coefficient independent of the translation and the scale. -/
theorem kernel_bound : KernelBound (heatKernel νE) bound := by
  have ha : AEStronglyMeasurable (heatKernel νE) volume := by
    have hr : AEStronglyMeasurable (fun p : Point × ℝ => velocityHeat p.2 p.1)
        (volume.prod νE) := (velocity_meas.comp measurable_swap).aestronglyMeasurable
    exact hr.integral_prod_right'
  refine ⟨ha, ?_⟩
  intro R hR x
  have hr := zero_lt_one.trans_le hR
  have hp := density_integrable hr x
  let g := fun z => weightR R (x-z) * ‖heatKernel νE z‖
  have hw : Measurable (fun z => weightR R (x-z)) := by unfold weightR; fun_prop
  have hg (z : Point) : g z ≤ ∫ h in Ioi 0, density R x h z := by
    unfold density
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_integral_le_integral_norm (μ := νE) (fun h => velocityHeat h z))
      (weight_nonneg R _)
  have hi : Integrable g := by
    refine hp.integral_prod_right.mono' (hw.aestronglyMeasurable.mul ha.norm) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (show 0 ≤ g z from
      mul_nonneg (weight_nonneg R _) (norm_nonneg _))]
    exact hg z
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ z, ∫ h in Ioi 0, density R x h z := integral_mono hi hp.integral_prod_right hg
    _ = ∫ h in Ioi 0, mass R x h := (integral_integral_swap hp).symm
    _ ≤ _ := (mass_estimate hr x).2

private theorem joint_pair {f : Field} (hf : Rapid f) (x : Point) :
    Integrable (Function.uncurry (fun h z => f (x-z) • velocityHeat h z))
      ((νE).prod volume) := by
  obtain ⟨C, hc⟩ := hf.2 4 0
  have hdecay (y : Point) : ‖f y‖ ≤ C * weight y := by
    rw [weight_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    simpa only [norm_iteratedFDeriv_zero] using hc y
  have ha : Continuous (fun p : ℝ × Point => f (x-p.2)) :=
    hf.1.continuous.comp (continuous_const.sub continuous_snd)
  refine ((density_integrable zero_lt_one x).const_mul C).mono'
    (ha.aestronglyMeasurable.smul velocity_meas.aestronglyMeasurable) ?_
  filter_upwards with p
  change ‖f (x-p.2) • velocityHeat p.1 p.2‖ ≤ C * (weight (x-p.2) * ‖velocityHeat p.1 p.2‖)
  rw [norm_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hdecay _) (norm_nonneg _)

theorem convolution_integrable {f : Field} (hf : Rapid f) (x : Point) :
    Integrable (fun h => sliceV f h x) νE ∧
    Integrable (fun z => f (x-z) • heatKernel νE z) := by
  have hp := joint_pair hf x
  constructor
  · refine hp.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    exact (sliceV_trans (mem_Ioi.mp hh) f x).symm
  · refine hp.integral_prod_right.congr ?_
    exact Eventually.of_forall fun z =>
      integral_smul (μ := νE) (f (x-z)) (fun h => velocityHeat h z)

/-- Absolute Fubini for the Euler velocity. -/
theorem convolution {f : Field} (hf : Rapid f) (x : Point) :
    (∫ t in Ioi 0, sliceV f t x) = ∫ z, f (x-z) • heatKernel νE z := by
  calc
    _ = ∫ h in Ioi 0, ∫ z, f (x-z) • velocityHeat h z := by
      apply setIntegral_congr_fun measurableSet_Ioi
      exact fun h hh => sliceV_trans (mem_Ioi.mp hh) f x
    _ = ∫ z, ∫ h in Ioi 0, f (x-z) • velocityHeat h z := integral_integral_swap (joint_pair hf x)
    _ = _ := by simp_rw [integral_smul]; rfl

theorem represents : Represents (heatKernel νE) (doublePower 0) := by
  intro f hf
  obtain ⟨u,hv,_⟩ := hf.moments.existsUnique_velocity_of_bound
    (SymbolBound.doublePower_bound (le_refl 0)) hf.integrable
  have hu : u = fun x => ∫ z, f (x-z) • heatKernel νE z := funext fun x =>
    (hv.heat_law hf euler_law x).2.trans (convolution hf x)
  rw [← hu]
  exact hv

end Euler

/-- Weighted kernel data for the original Euler endpoint of the double
logarithmic family, including the prescribed zero-mode convention. -/
theorem euler_kernel :
    ∃ (K : Kernel) (M : ℝ), 1 ≤ M ∧ KernelBound K M ∧ Represents K (doublePower 0) :=
  ⟨_, _, Euler.bound_ge, Euler.kernel_bound, Euler.represents⟩

end LogEuler.Plane
