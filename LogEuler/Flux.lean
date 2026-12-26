/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Single
import LogEuler.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A one-sided transport estimate on a contracting quadrant square. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Pointwise ContDiff Topology
namespace LogEuler.Plane
namespace Flux

private def box (a : ℝ) : Set Point := Icc (0, 0) (a, a)

private theorem scaled_box {a : ℝ} (ha : 0 < a) : a • box 1 = box a := by
  ext ⟨x, y⟩
  rw [mem_smul_set_iff_inv_smul_mem₀ ha.ne']
  change ((0 ≤ a⁻¹ * x ∧ 0 ≤ a⁻¹ * y) ∧ (a⁻¹ * x ≤ 1 ∧ a⁻¹ * y ≤ 1)) ↔
    ((0 ≤ x ∧ 0 ≤ y) ∧ (x ≤ a ∧ y ≤ a))
  simp only [le_inv_mul_iff₀ ha, inv_mul_le_iff₀ ha, mul_one, mul_zero]

private theorem pullback (g : Field) {a : ℝ} (ha : 0 < a) :
    (∫ z in box 1, a^2 * g (a • z)) = ∫ z in box a, g z := by
  have hdim : Module.finrank ℝ Point = 2 := by
    simp [Point, Module.finrank_prod]
  let _ : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume g (box 1) ha,
    hdim, scaled_box ha, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Use the fundamental theorem of calculus along each fixed spatial
parameter, then Fubini. No differentiability at the time faces is required. -/
private theorem monotone_mass {t : ℝ} (ht : 0 ≤ t) {F G : History}
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 t ×ˢ box 1))
    (hd : ContinuousOn (Function.uncurry G) (Icc 0 t ×ˢ box 1))
    (he : ∀ s ∈ Ioo 0 t, ∀ z, HasDerivAt (fun r => F r z) (G s z) s)
    (hb : ∀ s ∈ Icc 0 t, (∫ z in box 1, G s z) ≤ 0) :
    (∫ z in box 1, F t z) ≤ ∫ z in box 1, F 0 z := by
  have hi : Integrable (Function.uncurry G)
      ((volume.restrict (Icc 0 t)).prod (volume.restrict (box 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hd.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hf (s : ℝ) (hs : s ∈ Icc 0 t) : IntegrableOn (F s) (box 1) := by
    have hs' : ContinuousOn (F s) (box 1) :=
      hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hz => ⟨hs, hz⟩)
    exact hs'.integrableOn_compact isCompact_Icc
  have hsub (z : Point) (hz : z ∈ box 1) :
      (∫ s in Icc 0 t, G s z) = F t z - F 0 z := by
    have hF : ContinuousOn (fun s => F s z) (Icc 0 t) :=
      hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, hz⟩)
    have hG : ContinuousOn (fun s => G s z) (Icc 0 t) :=
      hd.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, hz⟩)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF
      (fun s hs => he s hs z) (hG.intervalIntegrable_of_Icc ht)
  apply sub_nonpos.mp
  rw [← integral_sub (hf t ⟨ht, le_rfl⟩) (hf 0 ⟨le_rfl, ht⟩),
    ← setIntegral_congr_fun (show MeasurableSet (box 1) from measurableSet_Icc) hsub,
    ← integral_integral_swap hi]
  exact setIntegral_nonpos measurableSet_Icc hb

/-- Only the two outer faces contribute to this flux. -/
private theorem outward {A : Point → Point} (hd : Differentiable ℝ A)
    {G : Field} (hi : IntegrableOn G (box 1))
    (hdiv : ∀ z, (fderiv ℝ A z (1, 0)).1 + (fderiv ℝ A z (0, 1)).2 = -G z)
    (hleft : ∀ y, (A (0, y)).1 = 0) (hbottom : ∀ x, (A (x, 0)).2 = 0)
    (hright : ∀ y, 0 ≤ (A (1, y)).1) (htop : ∀ x, 0 ≤ (A (x, 1)).2) :
    (∫ z in box 1, G z) ≤ 0 := by
  let D₁ := fun z => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ A z)
  let D₂ := fun z => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ A z)
  have he : (fun z => D₁ z (1, 0) + D₂ z (0, 1)) = fun z => -G z := funext hdiv
  have hi' : IntegrableOn (fun z => D₁ z (1, 0) + D₂ z (0, 1)) (box 1) := by
    rw [he]
    exact hi.neg
  have hf := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fun z => (A z).1) (fun z => (A z).2) D₁ D₂ (0, 0) (1, 1)
    ⟨zero_le_one, zero_le_one⟩ hd.continuous.fst.continuousOn hd.continuous.snd.continuousOn
    (fun z _ => (hd z).hasFDerivAt.fst) (fun z _ => (hd z).hasFDerivAt.snd) hi'
  rw [he, integral_neg] at hf
  simp only [hbottom, hleft, intervalIntegral.integral_zero, sub_zero] at hf
  apply neg_nonneg.mp
  rw [show box 1 = Icc (0, 0) (1, 1) from rfl, hf]
  exact add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun x _ => htop x)
    (intervalIntegral.integral_nonneg zero_le_one fun y _ => hright y)

private def side (R U s : ℝ) : ℝ := R - U*s

private def mass (R U : ℝ) (θ : History) (s : ℝ) (z : Point) : ℝ :=
  side R U s ^ 2 * (1 - θ s (side R U s • z))

private def relative (R U : ℝ) (u : ℝ → Point → Point) (s : ℝ) (z : Point) : Point :=
  u s (side R U s • z) + U • z

private def rate (R U : ℝ) (θ : History) (u : ℝ → Point → Point) (s : ℝ) (z : Point) : ℝ :=
  side R U s ^ 2 * fderiv ℝ (θ s) (side R U s • z) (relative R U u s z) -
    2 * U * side R U s * (1 - θ s (side R U s • z))

private def current (R U : ℝ) (θ : History) (u : ℝ → Point → Point) (s : ℝ) (z : Point) : Point :=
  (side R U s * (1 - θ s (side R U s • z))) • relative R U u s z

variable {m : ℝ → ℝ} {f : Field} {T t s : ℝ} {θ : History} {u : ℝ → Point → Point}

private theorem continuous_pulled (h : Closed m f T θ u) (ht : t ≤ T) (R U : ℝ) :
    ContinuousOn (Function.uncurry (mass R U θ)) (Icc 0 t ×ˢ box 1) ∧
    ContinuousOn (Function.uncurry (rate R U θ u)) (Icc 0 t ×ˢ box 1) := by
  let X := fun r : ℝ × Point => (r.1, side R U r.1 • r.2)
  have hx : ContinuousOn X (Icc 0 t ×ˢ box 1) := by unfold X side; fun_prop
  have hm : MapsTo X (Icc 0 t ×ˢ box 1) (Icc 0 T ×ˢ univ) :=
    fun _ hp => ⟨Icc_subset_Icc_right ht hp.1, mem_univ _⟩
  have hc := h.2.2.1.continuousOn.comp hx hm
  have hv := h.2.2.2.1.continuousOn.comp hx hm
  have hd := h.continuous_spatial_derivative.comp hx hm
  have ha : ContinuousOn (fun r : ℝ × Point => side R U r.1) (Icc 0 t ×ˢ box 1) :=
    by unfold side; fun_prop
  have hw : ContinuousOn (Function.uncurry (relative R U u)) (Icc 0 t ×ˢ box 1) :=
    hv.add ((continuous_const (y := U)).smul continuous_snd).continuousOn
  exact ⟨(ha.pow 2).mul (continuousOn_const.sub hc),
    ((ha.pow 2).mul (hd.clm_apply hw)).sub
      ((continuousOn_const.mul ha).mul (continuousOn_const.sub hc))⟩

/-- Differentiate along the contracting frame, retaining the relative
velocity as a vector. -/
private theorem along_frame (h : Closed m f T θ u) (hs : s ∈ Ioo 0 T)
    (R U : ℝ) (z : Point) :
    HasDerivAt (fun r => mass R U θ r z) (rate R U θ u s z) s := by
  let y := side R U s • z
  let D := fderiv ℝ (Function.uncurry θ) (s, y)
  have hn := Icc_mem_nhds hs.1 hs.2
  have hD : HasFDerivAt (Function.uncurry θ) D (s, y) :=
    ((h.2.2.1.contDiffAt (prod_mem_nhds hn univ_mem)).differentiableAt (by simp)).hasFDerivAt
  have hsl := h.2.2.2.2.2 s (Ioo_subset_Icc_self hs)
  have htime : D (1, 0) = -fderiv ℝ (θ s) y (u s y) :=
    (hD.comp_hasDerivAt (l := Function.uncurry θ) (l' := D) s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))).unique
      ((hsl.2.2 y).hasDerivAt hn)
  have hspace (v : Point) : D (0, v) = fderiv ℝ (θ s) y v := by
    have hc := hD.comp (g := Function.uncurry θ) (g' := D) y
      ((hasFDerivAt_const (𝕜 := ℝ) s y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
    exact DFunLike.congr_fun (hc.unique ((hsl.1.differentiable (by simp)) y).hasFDerivAt) v
  have he : D (1, (-U) • z) = -fderiv ℝ (θ s) y (relative R U u s z) := by
    change D (1, (-U) • z) = -fderiv ℝ (θ s) y (u s y + U • z)
    rw [show ((1 : ℝ), (-U) • z) = (1, 0) + (0, (-U) • z) by simp, map_add, htime,
      hspace, neg_smul, map_neg, map_add]
    ring
  have ha : HasDerivAt (side R U) (-U) s := by
    have hh := ((hasDerivAt_id' s).const_mul U).const_sub R
    rw [mul_one] at hh
    exact hh
  have hm : HasDerivAt (fun r => θ r (side R U r • z)) (D (1, (-U) • z)) s :=
    hD.comp_hasDerivAt (l := Function.uncurry θ) (l' := D) s
      ((hasDerivAt_id' s).prodMk (ha.smul_const z))
  rw [he] at hm
  have hd := (ha.fun_pow 2).mul (hm.const_sub 1)
  have hr : rate R U θ u s z = (↑(2:ℕ) * side R U s ^ (2 - 1 : ℕ) * (-U)) *
      (1 - θ s (side R U s • z)) + side R U s ^ 2 *
      (- -fderiv ℝ (θ s) y (relative R U u s z)) := by
    unfold rate y
    ring
  rw [hr]
  exact hd

private theorem expand (D : Point →L[ℝ] ℝ) (v : Point) :
    D v = v.1 * D (1, 0) + v.2 * D (0, 1) := by
  calc
    D v = D (v.1 • (1, 0) + v.2 • (0, 1)) := by congr 1; ext <;> simp
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The Jacobian in the mass derivative cancels the divergence of the
contracting frame. The remaining trace vanishes by the exact Fourier law. -/
private theorem current_div (h : Closed m f T θ u) (hm : SymbolBound m)
    (hs : s ∈ Icc 0 T) (R U : ℝ) :
    Differentiable ℝ (current R U θ u s) ∧ ∀ z,
      (fderiv ℝ (current R U θ u s) z (1, 0)).1 +
      (fderiv ℝ (current R U θ u s) z (0, 1)).2 = -rate R U θ u s z := by
  have hv := (h.2.2.2.2.2 s hs).2.1
  have hmoment := (h.rapid_at hs).moments
  have hg := (h.rapid_at hs).1.differentiable (by simp)
  have hu := (hv.smooth_of_bound hm hmoment).differentiable (by simp)
  let a := side R U s
  have hderiv (z : Point) :=
    let hq := (hasFDerivAt_id (𝕜 := ℝ) z).const_smul a
    let hd := (((hg (a • z)).hasFDerivAt.comp z hq).const_sub 1).const_mul a
    let hw := ((hu (a • z)).hasFDerivAt.comp z hq).add
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul U)
    hd.smul hw
  refine ⟨fun z => (hderiv z).differentiableAt, ?_⟩
  intro z
  have he (v : Point) : fderiv ℝ (current R U θ u s) z v =
      (a * (1 - θ s (a • z))) • (fderiv ℝ (u s) (a • z) (a • v) + U • v) +
      (a * (-fderiv ℝ (θ s) (a • z) (a • v))) • relative R U u s z :=
    DFunLike.congr_fun (hderiv z).fderiv v
  have hz := add_eq_zero_iff_eq_neg.mp (hv.divergence_of_bound hm hmoment (a • z))
  rw [he, he, rate, expand _ (relative R U u s z)]
  simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  rw [hz]
  unfold a
  ring

private def speed : ℝ := 4 * √π

private theorem speed_bound (h : Closed single f T θ u) (hs : s ∈ Icc 0 T)
    (hb : ∀ z, |θ s z| ≤ 1) (x : Point) : ‖u s x‖ ≤ speed := by
  rw [(h.2.2.2.2.2 s hs).2.1.single_kernel (h.rapid_at hs) x]
  refine (norm_integral_le_of_norm_le singleKernel_integrable.norm ?_).trans singleKernel_l1
  filter_upwards with z
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb _)

private theorem no_influx {R U : ℝ} (h : Closed m f T θ u) (hm : SymbolBound m)
    (huniq : Unique m) (hub : ∀ x, ‖u s x‖ ≤ U) (ho : OddOdd f)
    (ha : ∀ z, |f z| ≤ 1) (hs : s ∈ Icc 0 T) (hl : 0 ≤ side R U s)
    (hi : IntegrableOn (rate R U θ u s) (box 1)) :
    (∫ z in box 1, rate R U θ u s z) ≤ 0 := by
  have hb := (h.bound_iff hs zero_le_one).mpr ha
  have hu (x : Point) : -U ≤ (u s x).1 ∧ -U ≤ (u s x).2 := by
    have hv := hub x
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hv
    exact ⟨(abs_le.mp hv.1).1, (abs_le.mp hv.2).1⟩
  have hn (z : Point) : 0 ≤ side R U s * (1 - θ s (side R U s • z)) :=
    mul_nonneg hl (sub_nonneg.mpr (abs_le.mp (hb _)).2)
  obtain ⟨hd, he⟩ := current_div h hm hs R U
  refine outward hd hi he ?_ ?_ ?_ ?_
  · intro y
    have hx := (h.axes huniq ho hs (side R U s * y)).1
    simp [current, relative, hx]
  · intro x
    have hy := (h.axes huniq ho hs (side R U s * x)).2
    simp [current, relative, hy]
  · intro y
    rw [current, Prod.smul_fst, smul_eq_mul]
    apply mul_nonneg (hn _)
    rw [relative, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
    exact neg_le_iff_add_nonneg.mp (hu _).1
  · intro x
    rw [current, Prod.smul_snd, smul_eq_mul]
    apply mul_nonneg (hn _)
    rw [relative, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    exact neg_le_iff_add_nonneg.mp (hu _).2

private theorem contract {R U : ℝ} (h : Closed m f T θ u) (hm : SymbolBound m)
    (huniq : Unique m) (hU : 0 ≤ U) (hu : ∀ s ∈ Icc 0 T, ∀ x, ‖u s x‖ ≤ U)
    (ho : OddOdd f)
    (ha : ∀ z, |f z| ≤ 1) (ht : t ∈ Icc 0 T) (hl : 0 < side R U t) :
    (∫ z in box (side R U t), 1 - θ t z) ≤ ∫ z in box R, 1 - f z := by
  have hR : 0 < R := by
    unfold side at hl
    linarith [mul_nonneg hU ht.1]
  obtain ⟨hc, hd⟩ := continuous_pulled h ht.2 R U
  have hmass : (∫ z in box 1, mass R U θ t z) ≤ ∫ z in box 1, mass R U θ 0 z := by
    refine monotone_mass ht.1 hc hd ?_ ?_
    · intro s hs z
      exact along_frame h ⟨hs.1, hs.2.trans_le ht.2⟩ R U z
    · intro s hs
      have hl' : 0 ≤ side R U s := by
        unfold side at hl ⊢
        exact hl.le.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hs.2 hU) _)
      have hg : ContinuousOn (rate R U θ u s) (box 1) :=
        hd.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hz => ⟨hs, hz⟩)
      have hs' := Icc_subset_Icc_right ht.2 hs
      exact no_influx h hm huniq (hu s hs') ho ha hs' hl' (hg.integrableOn_compact isCompact_Icc)
  rw [← pullback (fun z => 1 - θ t z) hl, ← pullback (fun z => 1 - f z) hR]
  refine hmass.trans_eq ?_
  simp [mass, side, h.2.1]

end Flux

open Flux

/-- The deficit in a contracting quadrant square is nonincreasing. The
symbol bound gives the divergence identity, and uniqueness propagates
the vanishing normal velocities on the axes. -/
theorem Closed.deficit_box_of_symbol {m : ℝ → ℝ} {f : Field} {T : ℝ} {θ : History}
    {u : ℝ → Point → Point} (h : Closed m f T θ u) (hm : SymbolBound m) (huniq : Unique m)
    {U : ℝ} (hU : 0 ≤ U) (hu : ∀ s ∈ Icc 0 T, ∀ x, ‖u s x‖ ≤ U)
    (ho : OddOdd f) (ha : ∀ z, |f z| ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) {r R : ℝ} (hr : 0 < r) (hsmall : r + U * t ≤ R) :
    (∫ z in Icc (0:ℝ) r ×ˢ Icc (0:ℝ) r, 1 - θ t z) ≤
      (∫ z in Icc (0:ℝ) R ×ˢ Icc (0:ℝ) R, 1 - f z) := by
  have hl : r ≤ side R U t := by unfold side; linarith
  have hc : Continuous (fun z => 1 - θ t z) :=
    continuous_const.sub (h.rapid_at ht).1.continuous
  have hn (z : Point) : 0 ≤ 1 - θ t z :=
    sub_nonneg.mpr (abs_le.mp ((h.bound_iff ht zero_le_one).mpr ha z)).2
  rw [Icc_prod_Icc, Icc_prod_Icc]
  refine le_trans ?_ (contract h hm huniq hU hu ho ha ht (hr.trans_le hl))
  exact setIntegral_mono_set (hc.continuousOn.integrableOn_compact isCompact_Icc)
    (Eventually.of_forall hn) (Eventually.of_forall fun _ hz =>
      Icc_subset_Icc_right (show (r, r) ≤ (side R U t, side R U t)
        from ⟨hl, hl⟩) hz)

/-- Deficit can only leave a contracting square based at the origin.
The same speed works at every initial radius. -/
theorem Closed.deficit_box {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}
    (h : Closed single f T θ u) (ho : OddOdd f) (ha : ∀ z, |f z| ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) {r R : ℝ} (hr : 0 < r) (hsmall : r + 4 * √π * t ≤ R) :
    (∫ z in Icc (0:ℝ) r ×ˢ Icc (0:ℝ) r, 1 - θ t z) ≤
      (∫ z in Icc (0:ℝ) R ×ˢ Icc (0:ℝ) R, 1 - f z) := by
  exact h.deficit_box_of_symbol SymbolBound.single_bound unique_single (U := speed)
    (by unfold speed; positivity)
    (fun s hs => speed_bound h hs ((h.bound_iff hs zero_le_one).mpr ha)) ho ha ht hr hsmall

/-- The deficit in the half square is bounded by the initial deficit in
the unit square while the square contracting at speed `4 * √π`
still contains the half square. -/
theorem Closed.deficit {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}
    (h : Closed single f T θ u) (ho : OddOdd f) (ha : ∀ z, |f z| ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hsmall : 4 * Real.sqrt Real.pi * t ≤ 1/2) :
    (∫ z in Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2), (1 - θ t z)) ≤
      (∫ z in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, (1 - f z)) := by
  exact h.deficit_box ho ha ht (by norm_num) (by linarith)

end LogEuler.Plane
