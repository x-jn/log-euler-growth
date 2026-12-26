/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Local.Core
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Recover the transport equation from the fixed point. The evolution parameter lies in
the closed unit interval. Uniqueness from the terminal point identifies the shorter paths,
and the one-sided chain rule recovers the equation at their common endpoint. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology NNReal
namespace LogEuler.Plane.Picard

variable {K : Kernel} {f : Field} {M τ : ℝ} {P : Map} {t : ℝ}

private theorem core_time {x : Point} (hτ : 0 < τ) (ht : t ∈ Ioo (-τ) τ) :
    (t/τ, x) ∈ tube := by
  refine ⟨abs_lt.mp ?_, mem_univ _⟩
  rw [abs_div, abs_of_pos hτ, div_lt_iff₀ hτ, one_mul]
  exact abs_lt.mpr ht

private theorem unit_time {a : ℝ} (ha : a ∈ unit) (ht : t ∈ Ioo (-τ) τ) :
    a * t ∈ Ioo (-τ) τ := by
  rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans_lt (abs_lt.mpr ht)

private theorem mul_unit {a b : ℝ} (ha : a ∈ unit) (hb : b ∈ unit) : a * b ∈ unit :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩

theorem Fixed.pull_zero (he : Fixed K f τ P) : pull P f τ 0 = f := by
  funext x
  unfold pull
  rw [zero_div, he _ zero_mem (0,x) (by unfold tube; simp)]
  simp [step]

private def track (P : Map) (τ t : ℝ) (x : Point) (r : ℝ) : Point :=
  P r (t / τ,x)

private def trajectory (K : Kernel) (u : History) (t : ℝ) (x : ℝ → Point) (a : ℝ) : Point :=
  conv K u (a*t) (x a)

private def slab (τ : ℝ) : Set Space := Ioo (-τ) τ ×ˢ univ

private theorem slab_open (τ : ℝ) : IsOpen (slab τ) := isOpen_Ioo.prod isOpen_univ

private theorem flow_smooth_pull (h : Ready K f τ M) (hs : Smooth P) :
    ContDiffOn ℝ ∞ (Function.uncurry (pull P f τ)) (slab τ) := by
  change ContDiffOn ℝ ∞ (f ∘ (P 0 ∘ (fun p : Space => (p.1/τ, p.2)))) _
  apply h.2.1.1.comp_contDiffOn
  exact (hs.2.1 _ zero_mem).comp (by fun_prop) (fun _ hp => core_time h.2.2.1 hp.1)

private theorem pull_meas (h : Ready K f τ M) (hs : Smooth P)
    (ht : t ∈ Ioo (-τ) τ) (x : Point) :
    AEStronglyMeasurable (fun z => pull P f τ t (x-z)) volume := by
  have hc : ContinuousOn (fun z => pull P f τ t (x-z)) univ :=
    (flow_smooth_pull h hs).continuousOn.comp'
      (f := fun z => (t,x-z)) (by fun_prop) (fun _ _ => ⟨ht, mem_univ _⟩)
  exact (continuousOn_univ.mp hc).aestronglyMeasurable

private theorem pull_bound (h : Ready K f τ M) (P : Map) (t : ℝ) (x : Point) :
    ‖pull P f τ t x‖ ≤ M := by
  rw [Real.norm_eq_abs]
  exact h.2.2.2.2.2.1 _

private theorem conv_cont (h : Ready K f τ M) (hs : Smooth P) :
    ContinuousOn (Function.uncurry (conv K (pull P f τ))) (slab τ) := by
  change ContinuousOn (fun p : Space => ∫ z, pull P f τ p.1 (p.2-z) • K z) _
  apply continuousOn_of_dominated (bound := fun z => M * ‖K z‖)
  · exact fun p hp => (pull_meas h hs hp.1 p.2).smul h.1.aestronglyMeasurable
  · intro p _
    filter_upwards with z
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (pull_bound h P _ _) (norm_nonneg _)
  · exact h.1.norm.const_mul _
  · filter_upwards with z
    exact ((flow_smooth_pull h hs).continuousOn.comp' (s := slab τ) (f := fun p : Space => (p.1,p.2-z))
      (by fun_prop) (fun _ hp => ⟨hp.1, mem_univ _⟩)).smul continuousOn_const

private theorem conv_lip (h : Ready K f τ M) (hs : Smooth P) (hc : Control P)
    (ht : t ∈ Ioo (-τ) τ) (x y : Point) :
    ‖conv K (pull P f τ) t x - conv K (pull P f τ) t y‖ ≤ 2 * M ^ 2 * ‖x-y‖ := by
  have hi (w : Point) : Integrable (fun z => pull P f τ t (w-z) • K z) :=
    h.1.bdd_smul M (pull_meas h hs ht w) (Eventually.of_forall fun _ => pull_bound h P _ _)
  have hM : 0 ≤ M := zero_le_one.trans h.2.2.2.1
  rw [conv, conv, ← integral_sub (hi x) (hi y)]
  calc
    _ ≤ ∫ z, (M * (2 * ‖x-y‖)) * ‖K z‖ := by
      refine norm_integral_le_of_norm_le (h.1.norm.const_mul _) ?_
      filter_upwards with z
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply le_trans (h.2.2.2.2.2.2.1 _ _)
      apply mul_le_mul_of_nonneg_left _ hM
      have H := hc _ zero_mem (t/τ,x-z) (core_time h.2.2.1 ht)
        (t/τ,y-z) (core_time h.2.2.1 ht)
      simpa [Prod.norm_def, sub_sub_sub_cancel_right] using H
    _ ≤ _ := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left h.2.2.2.2.1 (by positivity : 0 ≤ M * (2 * ‖x-y‖))).trans
        (le_of_eq (by ring))

private theorem track_cont (h : Ready K f τ M) (hs : Smooth P)
    (ht : t ∈ Ioo (-τ) τ) (x : Point) : ContinuousOn (track P τ t x) unit :=
  hs.1.comp' (f := fun r => (r, (t/τ,x))) (by fun_prop)
    (fun _ hr => ⟨hr, core_time h.2.2.1 ht⟩)

private theorem track_integral (h : Ready K f τ M) (he : Fixed K f τ P)
    (ht : t ∈ Ioo (-τ) τ) (x : Point) {r : ℝ} (hr : r ∈ unit) :
    track P τ t x r =
      x - t • ∫ a in r..(1:ℝ), trajectory K (pull P f τ) t (track P τ t x) a := by
  unfold track
  rw [he r hr (t/τ,x) (core_time h.2.2.1 ht), step, average,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hr.2]
  simp only [density, inner, trajectory, conv, pull, mul_div_cancel₀ t h.2.2.1.ne', mul_div_assoc]

private theorem track_one (h : Ready K f τ M) (he : Fixed K f τ P)
    (ht : t ∈ Ioo (-τ) τ) (x : Point) : track P τ t x 1 = x := by
  rw [track_integral h he ht x one_mem]
  simp

private theorem track_deriv (h : Ready K f τ M) (hs : Smooth P) (he : Fixed K f τ P)
    (ht : t ∈ Ioo (-τ) τ) (x : Point) {r : ℝ} (hr : r ∈ unit) :
    HasDerivWithinAt (track P τ t x)
      (t • conv K (pull P f τ) (r*t) (track P τ t x r)) unit r := by
  let v := trajectory K (pull P f τ) t (track P τ t x)
  have hv : ContinuousOn v unit :=
    (conv_cont h hs).comp' (f := fun a => (a*t, track P τ t x a))
      ((by fun_prop : ContinuousOn (fun a => a*t) unit).prodMk (track_cont h hs ht x))
      (fun _ ha => ⟨unit_time ha ht, mem_univ _⟩)
  let W := fun a => v (min 1 (max 0 a))
  have hW : Continuous W := continuousOn_univ.mp <|
    hv.comp' (f := fun a => min 1 (max 0 a)) (by fun_prop)
      (fun _ _ => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩)
  have eW {a : ℝ} (ha : a ∈ unit) : W a = v a := by
    simp only [W, max_eq_right ha.1, min_eq_right ha.2]
  have eI (a : ℝ) (ha : a ∈ unit) : track P τ t x a = x - t • ∫ b in a..1, W b := by
    rw [track_integral h he ht x ha]
    congr 2
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha.2]
    exact fun _ hb => (eW ⟨ha.1.trans hb.1, hb.2⟩).symm
  have hd := intervalIntegral.integral_hasDerivAt_left (a := r) (b := 1)
    (hW.intervalIntegrable _ _) hW.stronglyMeasurable.stronglyMeasurableAtFilter hW.continuousAt
  have H := ((hd.hasDerivWithinAt (s := unit)).const_smul t).const_sub x
  rw [smul_neg, neg_neg, eW hr] at H
  exact H.congr eI (eI r hr)

/-- A trajectory terminating at `(t,x)` solves the characteristic equation in rescaled time. -/
theorem Fixed.characteristic (he : Fixed K f τ P) (h : Ready K f τ M) (hs : Smooth P)
    (ht : t ∈ Ioo (-τ) τ) (x : Point) {r : ℝ} (hr : r ∈ unit) :
    HasDerivWithinAt (fun a => P a (t/τ,x))
      (t • conv K (pull P f τ) (r*t) (P r (t/τ,x))) unit r :=
  track_deriv h hs he ht x hr

/-- Consistency of the backward characteristics on nested intervals with the same origin. -/
theorem Fixed.flow_law (he : Fixed K f τ P) (h : Ready K f τ M) (hc : Control P)
    (hs : Smooth P) (ht : t ∈ Ioo (-τ) τ) (x : Point) {r q : ℝ} (hr : r ∈ unit)
    (hq : q ∈ unit) :
    P q (r*t / τ, P r (t/τ,x)) = P (q*r) (t/τ,x) := by
  let G := track P τ (r*t) (track P τ t x r)
  let H := fun a => track P τ t x (a*r)
  let v := fun (a : ℝ) (y : Point) => (r*t) • conv K (pull P f τ) (a*(r*t)) y
  let L : ℝ≥0 := ⟨|r*t| * (2 * M^2), by positivity⟩
  have hv (a : ℝ) (ha : a ∈ Ioc (0:ℝ) 1) : LipschitzOnWith L (v a) univ := by
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro y z
    change dist ((r*t) • _) ((r*t) • _) ≤ |r*t| * (2*M^2) * dist y z
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (conv_lip h hs hc (unit_time (Ioc_subset_Icc_self ha) (unit_time hr ht)) y z)
      (abs_nonneg _)
  have hG : ContinuousOn G unit := track_cont h hs (unit_time hr ht) _
  have hH : ContinuousOn H unit :=
    (track_cont h hs ht x).comp' (f := fun a => a*r) (by fun_prop) (fun _ ha => mul_unit ha hr)
  have hG' (a : ℝ) (ha : a ∈ Ioc (0:ℝ) 1) : HasDerivWithinAt G (v a (G a)) (Iic a) a :=
    (track_deriv h hs he (unit_time hr ht) _ (Ioc_subset_Icc_self ha)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsLE ha.1) (Icc_subset_Icc_right ha.2))
  have hH' (a : ℝ) (ha : a ∈ Ioc (0:ℝ) 1) : HasDerivWithinAt H (v a (H a)) (Iic a) a := by
    have d := (track_deriv h hs he ht x (mul_unit (Ioc_subset_Icc_self ha) hr)).scomp a
      (((hasDerivAt_id' a).mul_const r).hasDerivWithinAt (s := unit))
      (fun _ hb => mul_unit hb hr)
    apply HasDerivWithinAt.mono_of_mem_nhdsWithin (t := unit) _
      (mem_of_superset (Icc_mem_nhdsLE ha.1) (Icc_subset_Icc_right ha.2))
    simpa only [one_mul, smul_smul, mul_assoc, Function.comp_def, v, H] using d
  have hend : G 1 = H 1 := by
    simp only [G, H, track_one h he (unit_time hr ht), one_mul]
  exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ) hv hG hG'
    (fun _ _ => mem_univ _) hH hH' (fun _ _ => mem_univ _) hend hq

/-- The pullback is constant along each backward characteristic. -/
theorem Fixed.pull_along (he : Fixed K f τ P) (h : Ready K f τ M) (hc : Control P)
    (hs : Smooth P) (ht : t ∈ Ioo (-τ) τ) (x : Point) {r : ℝ} (hr : r ∈ unit) :
    pull P f τ (r*t) (P r (t/τ,x)) = pull P f τ t x := by
  unfold pull
  rw [he.flow_law h hc hs ht x hr zero_mem, zero_mul]

private theorem pull_differentiable (h : Ready K f τ M) (hs : Smooth P)
    (ht : t ∈ Ioo (-τ) τ) (x : Point) :
    HasFDerivAt (Function.uncurry (pull P f τ))
      (fderiv ℝ (Function.uncurry (pull P f τ)) (t,x)) (t,x) :=
  ((flow_smooth_pull h hs).contDiffAt ((slab_open τ).mem_nhds ⟨ht, mem_univ _⟩)).differentiableAt
    (by simp) |>.hasFDerivAt

private theorem material_nonzero (h : Ready K f τ M) (hc : Control P) (hs : Smooth P)
    (he : Fixed K f τ P) (ht : t ∈ Ioo (-τ) τ) (ht' : t ≠ 0) (x : Point) :
    fderiv ℝ (Function.uncurry (pull P f τ)) (t,x)
      (1, conv K (pull P f τ) t x) = 0 := by
  let path := fun r => (r*t, track P τ t x r)
  let u := conv K (pull P f τ) t x
  let d := fderiv ℝ (Function.uncurry (pull P f τ)) (t,x)
  have hp : HasDerivWithinAt path (t, t • u) unit 1 := by
    have H := (((hasDerivAt_id' (1:ℝ)).mul_const t).hasDerivWithinAt (s := unit)).prodMk
      (track_deriv h hs he ht x one_mem)
    simpa only [one_mul, track_one h he ht x] using H
  have hd : HasFDerivAt (Function.uncurry (pull P f τ)) d (path 1) := by
    simp only [path, one_mul, track_one h he ht x]
    exact pull_differentiable h hs ht x
  have hz : HasDerivWithinAt (fun _ => pull P f τ t x) (d (t, t • u)) unit 1 :=
    (hd.comp_hasDerivWithinAt 1 hp).congr
      (fun _ hr => (he.pull_along h hc hs ht x hr).symm)
      (he.pull_along h hc hs ht x one_mem).symm
  have hU : UniqueDiffWithinAt ℝ unit 1 := uniqueDiffOn_Icc zero_lt_one 1 one_mem
  have hz' : d (t, t • u) = 0 := (hz.derivWithin hU).symm.trans
    ((hasDerivWithinAt_const 1 unit (pull P f τ t x)).derivWithin hU)
  apply (smul_right_inj ht').mp
  rw [← map_smul, smul_zero]
  simpa only [Prod.smul_mk, smul_eq_mul, mul_one] using hz'

/-- At the initial time the material equation follows by continuity,
since differentiating a characteristic parametrized by `r*t` only gives `0 = 0` there. -/
private theorem material_zero (h : Ready K f τ M) (hc : Control P) (hs : Smooth P)
    (he : Fixed K f τ P) (ht : t ∈ Ioo (-τ) τ) (x : Point) :
    fderiv ℝ (Function.uncurry (pull P f τ)) (t,x)
      (1, conv K (pull P f τ) t x) = 0 := by
  by_cases ht' : t ≠ 0
  · exact material_nonzero h hc hs he ht ht' x
  have heq : t = 0 := by simpa using ht'
  subst t
  let D := fun p : Space => fderiv ℝ (Function.uncurry (pull P f τ)) p
      (1, Function.uncurry (conv K (pull P f τ)) p)
  have hD : ContinuousOn D (slab τ) :=
    ((flow_smooth_pull h hs).continuousOn_fderiv_of_isOpen (slab_open τ) (by simp)).clm_apply
      (continuousOn_const.prodMk (conv_cont h hs))
  have H : ContinuousAt (fun a => D (a,x)) 0 :=
    (hD.continuousAt ((slab_open τ).mem_nhds ⟨ht, mem_univ _⟩)).comp
      (f := fun a => (a,x)) (by fun_prop)
  have hz : (fun a => D (a,x)) =ᶠ[𝓝[≠] (0:ℝ)] (fun _ => 0) := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)] with a ha ha'
    exact material_nonzero h hc hs he ha' ha x
  exact tendsto_nhds_unique (H.continuousWithinAt (s := {(0:ℝ)}ᶜ))
    (tendsto_const_nhds.congr' hz.symm)

/-- The fixed point solves the classical transport equation on the whole open time slab. -/
theorem Fixed.transport (he : Fixed K f τ P) (h : Ready K f τ M) (hc : Control P)
    (hs : Smooth P) (t : ℝ) (ht : t ∈ Ioo (-τ) τ) (x : Point) :
    HasDerivAt (fun s => pull P f τ s x)
      (-(fderiv ℝ (pull P f τ t) x (conv K (pull P f τ) t x))) t := by
  let u := conv K (pull P f τ) t x
  let d := fderiv ℝ (Function.uncurry (pull P f τ)) (t,x)
  have hd := pull_differentiable h hs ht x
  have hdt : HasDerivAt (fun s => pull P f τ s x) (d (1,0)) t :=
    hd.comp_hasDerivAt (l := Function.uncurry (pull P f τ)) (l' := d)
      (f := fun s => (s, x)) t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have hdx : fderiv ℝ (pull P f τ t) x u = d (0,u) := by
    have ha := hd.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    exact congrArg (fun l : Point →L[ℝ] ℝ => l u) ha.fderiv
  have hsum : d (1,0) + d (0,u) = 0 := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact material_zero h hc hs he ht x
  rw [hdx, ← eq_neg_of_add_eq_zero_left hsum]
  exact hdt

end LogEuler.Plane.Picard
