/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Core
public import LogEuler.HeatLipschitz
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The heat-time velocity ratios as actual translated strain slices. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Feed

variable {f : Field} {h : ℝ}

private theorem mixed_sup (hh : 0 < h) :
    ∃ B : ℝ, ∀ z, ‖mixedHeat h z‖ ≤ B := by
  let C := 1 / (8 * π * h * √h)
  refine ⟨‖-(64 * π * h)‖ * (C * C), fun z => ?_⟩
  have hb := velocityHeat_double_sup hh z
  rw [mixedHeat_factor, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ((norm_fst_le _).trans hb)
    ((norm_snd_le _).trans hb) (norm_nonneg _) ((norm_nonneg _).trans hb)) (norm_nonneg _)

private theorem mixed_swap (h : ℝ) (x y : Point) :
    mixedHeat h (y-x) = mixedHeat h (x-y) := by
  rw [← neg_sub x y]
  simp only [mixedHeat, sq, Prod.fst_neg, Prod.snd_neg, neg_mul_neg, neg_sq]

private theorem first_derivative (hh : 0 < h) (b : ℝ) (y : Point) (t : ℝ) :
    HasDerivAt (fun s => -(velocityHeat h ((s,b)-y)).1)
      (mixedHeat h (y-(t,b))) t := by
  have he := (((hasDerivAt_id' t).sub_const y.1).fun_pow 2).add_const ((b-y.2)^2)
  have hd := (((he.neg.div_const (4*h)).exp.div_const (8*π*h^2)).mul_const (b-y.2)).neg
  rw [mixed_swap]
  simp only [velocityHeat, mixedHeat, sq, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, smul_eq_mul]
  convert hd using 1
  norm_num
  field_simp
  ring

private theorem second_derivative (hh : 0 < h) (a : ℝ) (y : Point) (t : ℝ) :
    HasDerivAt (fun s => (velocityHeat h ((a,s)-y)).2)
      (mixedHeat h (y-(a,t))) t := by
  have he := (((hasDerivAt_id' t).sub_const y.2).fun_pow 2).const_add ((a-y.1)^2)
  have hd := ((he.neg.div_const (4*h)).exp.div_const (8*π*h^2)).mul_const (-(a-y.1))
  rw [mixed_swap]
  simp only [velocityHeat, mixedHeat, sq, Prod.fst_sub, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
  convert hd using 1
  norm_num
  field_simp
  ring

private theorem trace_zero (ho : OddOdd f) (b : Bool) (K : Field)
    (hk : ∀ y, K (axisFlip b y) = K y) : (∫ y, f y * K y) = 0 := by
  have he (y : Point) : f (axisFlip b y) = -f y := by
    cases b
    · exact (ho y.1 y.2).2
    · exact (ho y.1 y.2).1
  have h := (axisFlip_volume b).integral_comp (axisFlip b).toHomeomorph.measurableEmbedding
    (fun y => f y * K y)
  simp only [he, hk, neg_mul, integral_neg] at h
  exact neg_eq_self.mp h

/-- With sign absorbed into the projection, both coordinate derivatives are
the same mixed heat slice. At the initial point of the line the projected
kernel is invariant under reflection, so the velocity trace vanishes. -/
private theorem ratio (hf : Rapid f) (ho : OddOdd f) (hh : 0 < h) {d : ℝ} (hd : 0 < d)
    (b : Bool) (P : ℝ → Point) (L : Point →L[ℝ] ℝ)
    (hz : ∀ y, L (velocityHeat h (P 0 - axisFlip b y)) = L (velocityHeat h (P 0 - y)))
    (hk : ∀ y t, HasDerivAt (fun s => L (velocityHeat h (P s-y)))
      (mixedHeat h (y-P t)) t) :
    ∃ a ∈ Icc 0 d, L (sliceV f h (P d)) / d = physicalSlice (fun z => f (P a+z)) h := by
  let F (t : ℝ) (y : Point) := f y * L (velocityHeat h (P t-y))
  let D (t : ℝ) (y : Point) := f y * mixedHeat h (y-P t)
  have hi (t : ℝ) : Integrable (F t) := by
    have h' := L.integrable_comp (heatVector_pair_integrable hf.integrable (P t) hh)
    simpa only [F, map_smul, smul_eq_mul, heatVector_eq_velocityHeat hh] using h'
  have he (t : ℝ) : L (sliceV f h (P t)) = ∫ y, F t y := by
    rw [sliceV, ← L.integral_comp_comm (heatVector_pair_integrable hf.integrable (P t) hh)]
    simp only [F, map_smul, smul_eq_mul, heatVector_eq_velocityHeat hh]
  have h₀ : (∫ y, F 0 y) = 0 :=
    trace_zero ho b (fun y => L (velocityHeat h (P 0-y))) hz
  obtain ⟨B, hB⟩ := mixed_sup hh
  have hder (t : ℝ) : HasDerivAt (fun s => ∫ y, F s y)
      (physicalSlice (fun z => f (P t+z)) h) t := by
    obtain ⟨hi', he'⟩ := slice_shift_kernel hf hh (P t)
    rw [he']
    have hbound : ∀ᵐ y : Point, ∀ s ∈ (univ : Set ℝ), ‖D s y‖ ≤ ‖f y‖ * B := by
      filter_upwards with y s _
      unfold D
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := t) (F := F) (F' := D)
      univ_mem (Eventually.of_forall fun s => (hi s).aestronglyMeasurable) (hi t)
      hi'.aestronglyMeasurable hbound (hf.integrable.norm.mul_const B)
      (Eventually.of_forall fun y s _ => (hk y s).const_mul (f y))).2
  obtain ⟨a, ha, h⟩ := exists_hasDerivAt_eq_slope (fun s => ∫ y, F s y)
    (fun s => physicalSlice (fun z => f (P s+z)) h) hd
    (continuous_iff_continuousAt.mpr fun s => (hder s).continuousAt).continuousOn
    (fun s _ => hder s)
  rw [h₀, sub_zero, sub_zero, ← he] at h
  exact ⟨a, Ioo_subset_Icc_self ha, h.symm⟩

/-- At each positive heat time, the two velocity quotients of an odd-odd
field are signed strain averages at actual points of the coordinate segments. -/
theorem slice_ratios {f : Field} (hf : Rapid f) (ho : OddOdd f) {h : ℝ} (hh : 0 < h)
    {x : Point} (hx : 0 < x.1) (hy : 0 < x.2) :
    ∃ a ∈ Icc 0 x.1, ∃ b ∈ Icc 0 x.2,
      (sliceV f h x).1 / x.1 = -physicalSlice (fun z => f ((a,x.2) + z)) h ∧
      (sliceV f h x).2 / x.2 = physicalSlice (fun z => f ((x.1,b) + z)) h := by
  obtain ⟨a, ha, he⟩ := ratio hf ho hh hx true (fun t => (t,x.2))
    (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) (by intro y; simp [velocityHeat, sq])
    (first_derivative hh x.2)
  obtain ⟨b, hb, hd⟩ := ratio hf ho hh hy false (fun t => (x.1,t))
    (ContinuousLinearMap.snd ℝ ℝ ℝ) (by intro y; simp [velocityHeat, sq])
    (second_derivative hh x.1)
  refine ⟨a, ha, b, hb, ?_, hd⟩
  apply neg_eq_iff_eq_neg.mp
  rw [← neg_div]
  exact he

end LogEuler.Plane.Feed
