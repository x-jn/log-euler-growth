/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Differentiation
public import LogEuler.Moments
public import LogEuler.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Conservation for genuinely transported planar scalars.
Cutting off in scalar value near zero gives compactly supported currents
on an entire time slab without choosing a spatial boundary condition. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
namespace LogEuler.Plane

variable {m : ℝ → ℝ} {f : Field} {T t s : ℝ} {θ : History} {u : ℝ → Point → Point}
  {Φ : ℝ → ℝ}

namespace Mass

private def box (R : ℝ) := Icc ((-R, -R) : Point) (R, R)

/-- Integration in time at each spatial point followed by absolute Fubini.
Only open-slab derivatives are needed. -/
private theorem integrate_rate {R : ℝ} (ht : 0 ≤ t) {F G : History}
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 t ×ˢ box R))
    (hd : ContinuousOn (Function.uncurry G) (Icc 0 t ×ˢ box R))
    (he : ∀ s ∈ Ioo 0 t, ∀ z, HasDerivAt (fun r => F r z) (G s z) s)
    (hb : ∀ s ∈ Icc 0 t, (∫ z in box R, G s z) = 0) :
    (∫ z in box R, F t z) = ∫ z in box R, F 0 z := by
  have hi : Integrable (Function.uncurry G)
      ((volume.restrict (Icc 0 t)).prod (volume.restrict (box R))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hd.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hf (s : ℝ) (hs : s ∈ Icc 0 t) : IntegrableOn (F s) (box R) := by
    have hs' : ContinuousOn (F s) (box R) :=
      hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hz => ⟨hs, hz⟩)
    exact hs'.integrableOn_compact isCompact_Icc
  have hsub (z : Point) (hz : z ∈ box R) :
      (∫ s in Icc 0 t, G s z) = F t z - F 0 z := by
    have hF : ContinuousOn (fun s => F s z) (Icc 0 t) :=
      hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, hz⟩)
    have hG : ContinuousOn (fun s => G s z) (Icc 0 t) :=
      hd.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, hz⟩)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF
      (fun s hs => he s hs z) (hG.intervalIntegrable_of_Icc ht)
  apply sub_eq_zero.mp
  rw [← integral_sub (hf t ⟨ht, le_rfl⟩) (hf 0 ⟨le_rfl, ht⟩),
    ← setIntegral_congr_fun (show MeasurableSet (box R) from measurableSet_Icc) hsub,
    ← integral_integral_swap hi, setIntegral_congr_fun measurableSet_Icc hb]
  simp

/-- A current vanishing outside the open box has zero total divergence. -/
private theorem zero_flux {R : ℝ} (hR : 0 ≤ R) {A : Point → Point}
    (hd : Differentiable ℝ A) {G : Field} (hi : IntegrableOn G (box R))
    (hdiv : ∀ z, (fderiv ℝ A z (1, 0)).1 + (fderiv ℝ A z (0, 1)).2 = -G z)
    (hz : ∀ z, R ≤ ‖z‖ → A z = 0) : (∫ z in box R, G z) = 0 := by
  let D₁ := fun z => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ A z)
  let D₂ := fun z => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ A z)
  have he : (fun z => D₁ z (1, 0) + D₂ z (0, 1)) = fun z => -G z := funext hdiv
  have hi' : IntegrableOn (fun z => D₁ z (1, 0) + D₂ z (0, 1)) (box R) := by
    rw [he]
    exact hi.neg
  have hf := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fun z => (A z).1) (fun z => (A z).2) D₁ D₂ (-R, -R) (R, R)
    ⟨neg_le_self hR, neg_le_self hR⟩ hd.continuous.fst.continuousOn hd.continuous.snd.continuousOn
    (fun z _ => (hd z).hasFDerivAt.fst) (fun z _ => (hd z).hasFDerivAt.snd) hi'
  have h₁ (y : ℝ) : A (R, y) = 0 := hz _ (by simp [Prod.norm_def, abs_of_nonneg hR])
  have h₂ (y : ℝ) : A (-R, y) = 0 := hz _ (by simp [Prod.norm_def, abs_of_nonneg hR])
  have h₃ (x : ℝ) : A (x, R) = 0 := hz _ (by simp [Prod.norm_def, abs_of_nonneg hR])
  have h₄ (x : ℝ) : A (x, -R) = 0 := hz _ (by simp [Prod.norm_def, abs_of_nonneg hR])
  rw [he, integral_neg] at hf
  simpa [box, h₁, h₂, h₃, h₄] using hf

private def rate (Φ : ℝ → ℝ) (θ : History) (u : ℝ → Point → Point) (s : ℝ) (z : Point) : ℝ :=
  deriv Φ (θ s z) * (-fderiv ℝ (θ s) z (u s z))

private def current (Φ : ℝ → ℝ) (θ : History) (u : ℝ → Point → Point) (s : ℝ) (z : Point) :
    Point := Φ (θ s z) • u s z

private theorem expand (D : Point →L[ℝ] ℝ) (v : Point) :
    D v = v.1 * D (1, 0) + v.2 * D (0, 1) := by
  calc
    D v = D (v.1 • (1, 0) + v.2 • (0, 1)) := by congr 1; ext <;> simp
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The ordinary chain rule and the trace cancellation in the original
Fourier convention give the conservation law for any C¹ observable. -/
private theorem divergence (h : Closed m f T θ u) (hm : SymbolBound m)
    (hΦ : ContDiff ℝ 1 Φ) (hs : s ∈ Icc 0 T) :
    Differentiable ℝ (current Φ θ u s) ∧ ∀ z,
      (fderiv ℝ (current Φ θ u s) z (1, 0)).1 +
      (fderiv ℝ (current Φ θ u s) z (0, 1)).2 = -rate Φ θ u s z := by
  have hv := (h.2.2.2.2.2 s hs).2.1
  have hmoment := (h.rapid_at hs).moments
  have hg := (h.rapid_at hs).1.differentiable (by simp)
  have hu := (hv.smooth_of_bound hm hmoment).differentiable (by simp)
  have hderiv (z : Point) :=
    (((hΦ.differentiable one_ne_zero (θ s z)).hasDerivAt.comp_hasFDerivAt z
      (hg z).hasFDerivAt).smul (hu z).hasFDerivAt)
  refine ⟨fun z => (hderiv z).differentiableAt, ?_⟩
  intro z
  have he (v : Point) : fderiv ℝ (current Φ θ u s) z v =
      Φ (θ s z) • fderiv ℝ (u s) z v +
      (deriv Φ (θ s z) * fderiv ℝ (θ s) z v) • u s z :=
    DFunLike.congr_fun (hderiv z).fderiv v
  have hz := add_eq_zero_iff_eq_neg.mp (hv.divergence_of_bound hm hmoment z)
  rw [he, he, rate, expand _ (u s z)]
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  rw [hz]
  ring

private theorem compact_box (h : Closed m f T θ u) (hm : SymbolBound m)
    (hΦ : ContDiff ℝ 1 Φ) (ht : t ∈ Icc 0 T) {R : ℝ} (hR : 0 ≤ R)
    (hz : ∀ r ∈ Icc 0 T, ∀ z, R ≤ ‖z‖ → Φ (θ r z) = 0) :
    (∫ z in box R, Φ (θ t z)) = ∫ z in box R, Φ (θ 0 z) := by
  have hsub : (Icc 0 t ×ˢ box R) ⊆ (Icc 0 T ×ˢ (univ : Set Point)) :=
    prod_mono (Icc_subset_Icc_right ht.2) (subset_univ _)
  have hc := h.2.2.1.continuousOn.mono hsub
  have hu := h.2.2.2.1.continuousOn.mono hsub
  have hd : ContinuousOn (Function.uncurry (rate Φ θ u)) (Icc 0 t ×ˢ box R) :=
    ((hΦ.continuous_deriv le_rfl).comp_continuousOn hc).mul
      ((h.continuous_spatial_derivative.mono hsub).clm_apply hu).neg
  refine integrate_rate (F := fun s z => Φ (θ s z)) ht.1
    (hΦ.continuous.comp_continuousOn hc) hd ?_ ?_
  · intro r hr z
    have hi : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le ht.2⟩
    have hq := (h.2.2.2.2.2 r (Ioo_subset_Icc_self hi)).2.2 z
    exact (hΦ.differentiable one_ne_zero (θ r z)).hasDerivAt.comp r
      (hq.hasDerivAt (Icc_mem_nhds hi.1 hi.2))
  · intro r hr
    have hi := Icc_subset_Icc_right ht.2 hr
    obtain ⟨hd', he⟩ := divergence h hm hΦ hi
    have hg : ContinuousOn (rate Φ θ u r) (box R) :=
      hd.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hr, hx⟩)
    refine zero_flux hR hd' (hg.integrableOn_compact isCompact_Icc) he ?_
    intro z hzr
    rw [current, hz r hi z hzr, zero_smul]

private theorem mem_box (z : Point) (R : ℝ) : z ∈ box R ↔ ‖z‖ ≤ R := by
  change ((-R ≤ z.1 ∧ -R ≤ z.2) ∧ (z.1 ≤ R ∧ z.2 ≤ R)) ↔ _
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff, abs_le, abs_le]
  tauto

/-- It suffices that the observable vanish on an interval around zero.
Uniform spatial decay on the slab gives a single box for all times. -/
private theorem truncated (h : Closed m f T θ u) (hm : SymbolBound m)
    (hΦ : ContDiff ℝ 1 Φ) {δ : ℝ} (hδ : 0 < δ) (hz : ∀ x, |x| ≤ δ → Φ x = 0)
    (ht : t ∈ Icc 0 T) :
    Integrable (fun z => Φ (θ t z)) ∧
    (∫ z, Φ (θ t z)) = ∫ z, Φ (f z) := by
  obtain ⟨C, hC⟩ := h.2.2.2.2.1 1 0
  let R := max 0 (C / δ)
  have hR : 0 ≤ R := le_max_left _ _
  have hvan (r : ℝ) (hr : r ∈ Icc 0 T) (z : Point) (hRz : R ≤ ‖z‖) : Φ (θ r z) = 0 := by
    have hb := hC r hr z
    rw [pow_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hb
    have hbound := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hRz)
    apply hz
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + ‖z‖)
    linarith
  have hzero (r : ℝ) (hr : r ∈ Icc 0 T) : ∀ z ∉ box R, Φ (θ r z) = 0 := by
    intro z hz'
    exact hvan r hr z (lt_of_not_ge (mt (mem_box z R).mpr hz')).le
  have hs : Function.support (fun z => Φ (θ t z)) ⊆ box R :=
    fun z h' => Classical.byContradiction fun hz' => h' (hzero t ht z hz')
  have hc : Continuous (fun z => Φ (θ t z)) := hΦ.continuous.comp (h.rapid_at ht).1.continuous
  refine ⟨(integrableOn_iff_integrable_of_support_subset hs).mp
    (hc.continuousOn.integrableOn_compact isCompact_Icc), ?_⟩
  have he := compact_box h hm hΦ ht hR hvan
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hzero t ht),
    setIntegral_eq_integral_of_forall_compl_eq_zero (hzero 0 ⟨le_rfl, h.1.le⟩), h.2.1] at he
  exact he

/-- Cut off in scalar value. The transition is identically zero for
|r| ≤ 1/(n+1) and eventually one at every nonzero r. -/
private def cut (Φ : ℝ → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  Φ r * smoothTransition ((((n : ℝ) + 1) * r) ^ 2 - 1)

private theorem cut_zero (Φ : ℝ → ℝ) (n : ℕ) (r : ℝ)
    (hr : |r| ≤ 1 / ((n : ℝ) + 1)) : cut Φ n r = 0 := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hh : |((n : ℝ) + 1) * r| ≤ |(1 : ℝ)| := by
    rw [abs_mul, abs_of_pos hp, abs_one, mul_comm]
    exact (le_div_iff₀ hp).mp hr
  have hd := sq_le_sq.mpr hh
  rw [one_pow] at hd
  rw [cut, smoothTransition.zero_of_nonpos (sub_nonpos.mpr hd), mul_zero]

private theorem cut_smooth (hΦ : ∀ r : ℝ, r ≠ 0 → ContDiffAt ℝ 1 Φ r) (n : ℕ) :
    ContDiff ℝ 1 (cut Φ n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases hr : r = 0
  · subst r
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hp) hp] with r hr
    exact cut_zero Φ n r (abs_lt.mpr hr).le
  · have hs : ContDiff ℝ 1 (fun x : ℝ => smoothTransition ((((n : ℝ) + 1) * x) ^ 2 - 1)) :=
      by fun_prop
    exact (hΦ r hr).mul hs.contDiffAt

private theorem cut_limit (h0 : Φ 0 = 0) (r : ℝ) :
    Tendsto (fun n : ℕ => cut Φ n r) atTop (𝓝 (Φ r)) := by
  by_cases hr : r = 0
  · simp [hr, cut, h0]
  have hp := abs_pos.mpr hr
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / |r|))]
    with n hn
  have hh : 2 ≤ |((n : ℝ) + 1) * r| := by
    rw [abs_mul, abs_of_pos (show 0 < (n : ℝ) + 1 by positivity)]
    linarith [(div_le_iff₀ hp).mp hn]
  have hs : 1 ≤ (((n : ℝ) + 1) * r) ^ 2 - 1 := by
    nlinarith [sq_abs (((n : ℝ) + 1) * r)]
  rw [cut, smoothTransition.one_of_one_le hs, mul_one]

private theorem integral_limit {g : Field} (hg : Rapid g)
    (hΦ : ∀ r : ℝ, r ≠ 0 → ContDiffAt ℝ 1 Φ r) (h0 : Φ 0 = 0)
    (hi : Integrable (fun z => Φ (g z))) :
    Tendsto (fun n : ℕ => ∫ z, cut Φ n (g z)) atTop (𝓝 (∫ z, Φ (g z))) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖Φ (g z)‖)
    (fun n => ((cut_smooth hΦ n).continuous.comp hg.1.continuous).aestronglyMeasurable)
    hi.norm ?_ (Eventually.of_forall fun z => cut_limit h0 (g z))
  intro n
  filter_upwards with z
  rw [cut, norm_mul, Real.norm_of_nonneg (smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (smoothTransition.le_one _)

end Mass

/-- Conservation for an integrable scalar observable that vanishes at
zero and is C¹ away from zero. No growth condition on the velocity at
spatial infinity is needed. -/
theorem Closed.renormalized (h : Closed m f T θ u) (hm : SymbolBound m)
    (hΦ : ∀ r : ℝ, r ≠ 0 → ContDiffAt ℝ 1 Φ r) (h0 : Φ 0 = 0)
    (ht : t ∈ Icc 0 T) (hf : Integrable (fun z => Φ (f z)))
    (hi : Integrable (fun z => Φ (θ t z))) :
    (∫ z, Φ (θ t z)) = ∫ z, Φ (f z) := by
  have hg : Rapid f := h.2.1 ▸ h.rapid_at (t := 0) ⟨le_rfl, h.1.le⟩
  have he (n : ℕ) : (∫ z, Mass.cut Φ n (θ t z)) = ∫ z, Mass.cut Φ n (f z) :=
    (Mass.truncated h hm (Mass.cut_smooth hΦ n) (by positivity) (Mass.cut_zero Φ n) ht).2
  have ht' := Mass.integral_limit (h.rapid_at ht) hΦ h0 hi
  simp_rw [he] at ht'
  exact tendsto_nhds_unique ht' (Mass.integral_limit hg hΦ h0 hf)

private theorem abs_away (r : ℝ) (hr : r ≠ 0) :
    ContDiffAt ℝ 1 (fun y : ℝ => |y|) r := by
  rcases lt_or_gt_of_ne hr with h | h
  · apply (contDiffAt_id.neg).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    exact abs_of_neg hy
  · apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact abs_of_pos hy

/-- Conservation of the absolute scalar mass on the entire plane. -/
theorem Closed.mass_of_symbol (h : Closed m f T θ u) (hm : SymbolBound m)
    (ht : t ∈ Icc 0 T) : (∫ z, |θ t z|) = ∫ z, |f z| := by
  have hf : Rapid f := h.2.1 ▸ h.rapid_at (t := 0) ⟨le_rfl, h.1.le⟩
  exact h.renormalized hm abs_away abs_zero ht hf.integrable.abs (h.rapid_at ht).integrable.abs

/-- The bounded-speed version follows from the same identity without
using the speed bound. -/
theorem Closed.mass (h : Closed m f T θ u) (hm : SymbolBound m)
    {B : ℝ} (_hu : ∀ t ∈ Icc 0 T, ∀ z, ‖u t z‖ ≤ B)
    (ht : t ∈ Icc 0 T) : (∫ z, |θ t z|) = ∫ z, |f z| := by
  exact h.mass_of_symbol hm ht

theorem Rapid.integrable_square (hf : Rapid f) : Integrable (fun z => f z ^ 2) := by
  obtain ⟨C, hc⟩ := hf.2 0 0
  simp_rw [pow_two]
  refine hf.integrable.bdd_mul (c := C) hf.integrable.aestronglyMeasurable ?_
  exact Eventually.of_forall fun z => by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hc z

/-- Conservation of the integral of the square of the scalar. -/
theorem Closed.square_mass (h : Closed m f T θ u) (hm : SymbolBound m)
    (ht : t ∈ Icc 0 T) : (∫ z, θ t z ^ 2) = ∫ z, f z ^ 2 := by
  have hf : Rapid f := h.2.1 ▸ h.rapid_at (t := 0) ⟨le_rfl, h.1.le⟩
  exact h.renormalized hm (Φ := fun r => r ^ 2) (fun _ _ => by fun_prop) (by norm_num)
    ht hf.integrable_square (h.rapid_at ht).integrable_square

/-! ### Distribution of the scalar -/

namespace Mass

private theorem cut_monotone (hpos : ∀ r, 0 ≤ Φ r) (r : ℝ) :
    Monotone fun n : ℕ => cut Φ n r := by
  intro i j hij
  apply mul_le_mul_of_nonneg_left _ (hpos r)
  apply smoothTransition.monotone
  apply sub_le_sub_right
  apply sq_le_sq.mpr
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i : ℝ) + 1),
    abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1)]
  exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hij) _) (abs_nonneg _)

private theorem positive_limit {g : Field} (hg : Rapid g)
    (hΦ : ∀ r : ℝ, r ≠ 0 → ContDiffAt ℝ 1 Φ r) (h0 : Φ 0 = 0)
    (hpos : ∀ r, 0 ≤ Φ r) :
    Tendsto (fun n : ℕ => ∫⁻ z, ENNReal.ofReal (cut Φ n (g z))) atTop
      (𝓝 (∫⁻ z, ENNReal.ofReal (Φ (g z)))) := by
  refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
  · intro n
    exact ((cut_smooth hΦ n).continuous.comp hg.1.continuous).aemeasurable.ennreal_ofReal
  · exact Eventually.of_forall fun z _ _ hij =>
      ENNReal.ofReal_le_ofReal (cut_monotone hpos (g z) hij)
  · exact Eventually.of_forall fun z =>
      (ENNReal.continuous_ofReal.tendsto _).comp (cut_limit h0 (g z))

end Mass

/-- Extended integrals of nonnegative observables agree, including the case
of infinite mass. No integrability assumption at either endpoint is used. -/
theorem Closed.renormalized_nonnegative (h : Closed m f T θ u) (hm : SymbolBound m)
    (hΦ : ∀ r : ℝ, r ≠ 0 → ContDiffAt ℝ 1 Φ r) (h0 : Φ 0 = 0)
    (hpos : ∀ r, 0 ≤ Φ r) (ht : t ∈ Icc 0 T) :
    (∫⁻ z, ENNReal.ofReal (Φ (θ t z))) = ∫⁻ z, ENNReal.ofReal (Φ (f z)) := by
  have hg : Rapid f := h.2.1 ▸ h.rapid_at (t := 0) ⟨le_rfl, h.1.le⟩
  refine tendsto_nhds_unique_of_eventuallyEq
    (Mass.positive_limit (h.rapid_at ht) hΦ h0 hpos)
    (Mass.positive_limit hg hΦ h0 hpos) ?_
  filter_upwards with n
  have he := Mass.truncated h hm (Mass.cut_smooth hΦ n) (by positivity) (Mass.cut_zero Φ n) ht
  have he' := (Mass.truncated h hm (Mass.cut_smooth hΦ n) (by positivity)
    (Mass.cut_zero Φ n) (t := 0) ⟨le_rfl, h.1.le⟩).1
  rw [h.2.1] at he'
  have hn (g : Field) : 0 ≤ᵐ[volume] fun z => Mass.cut Φ n (g z) :=
    Eventually.of_forall fun z => mul_nonneg (hpos _) (smoothTransition.nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal he.1 (hn (θ t)),
    ← ofReal_integral_eq_lintegral_ofReal he' (hn f), he.2]

namespace Mass

private def level (a : ℝ) (n : ℕ) (r : ℝ) := smoothTransition ((n : ℝ) * (r - a))

private theorem level_monotone (a r : ℝ) : Monotone fun n : ℕ => level a n r := by
  intro i j hij
  by_cases h : a ≤ r
  · exact smoothTransition.monotone (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hij) (sub_nonneg.mpr h))
  · dsimp only [level]
    rw [smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg i) (sub_nonpos.mpr (le_of_not_ge h)))]
    exact smoothTransition.nonneg _

private theorem level_limit (a : ℝ) {g : Field} (hg : Continuous g) :
    Tendsto (fun n : ℕ => ∫⁻ z, ENNReal.ofReal (level a n (g z))) atTop
      (𝓝 (volume {z | a < g z})) := by
  let E := {z | a < g z}
  have hs : MeasurableSet E := measurableSet_lt measurable_const hg.measurable
  rw [← lintegral_indicator_one hs]
  refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
  · intro n
    have hc : Continuous (level a n) := by unfold level; fun_prop
    exact (hc.comp hg).aemeasurable.ennreal_ofReal
  · exact Eventually.of_forall fun z _ _ hij =>
      ENNReal.ofReal_le_ofReal (level_monotone a (g z) hij)
  · filter_upwards with z
    apply tendsto_const_nhds.congr'
    by_cases hz : z ∈ E
    · have hp : 0 < g z - a := sub_pos.mpr hz
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
        (1 / (g z - a)))] with n hn
      rw [indicator_of_mem hz, Pi.one_apply, level, smoothTransition.one_of_one_le
        ((div_le_iff₀ hp).mp hn), ENNReal.ofReal_one]
    · have hp : g z - a ≤ 0 := sub_nonpos.mpr (le_of_not_gt hz)
      filter_upwards with n
      rw [indicator_of_notMem hz, level, smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hp), ENNReal.ofReal_zero]

end Mass

/-- Distribution functions of continuous observables, including the
possibly infinite positive-level-set measure at threshold zero. -/
theorem Closed.level_measure (h : Closed m f T θ u) (hm : SymbolBound m)
    (hc : Continuous Φ) (hΦ : ∀ r : ℝ, r ≠ 0 → ContDiffAt ℝ 1 Φ r)
    (h0 : Φ 0 = 0) (ht : t ∈ Icc 0 T) {a : ℝ} (ha : 0 ≤ a) :
    volume {z | a < Φ (θ t z)} = volume {z | a < Φ (f z)} := by
  have hg : Rapid f := h.2.1 ▸ h.rapid_at (t := 0) ⟨le_rfl, h.1.le⟩
  refine tendsto_nhds_unique_of_eventuallyEq
    (Mass.level_limit a (hc.comp (h.rapid_at ht).1.continuous))
    (Mass.level_limit a (hc.comp hg.1.continuous)) ?_
  filter_upwards with n
  have hd : ContDiff ℝ 1 (Mass.level a n) := by unfold Mass.level; fun_prop
  have hz : Mass.level a n (Φ 0) = 0 := by
    rw [Mass.level, h0, zero_sub]
    exact smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (neg_nonpos.mpr ha))
  exact h.renormalized_nonnegative hm (Φ := Mass.level a n ∘ Φ)
    (fun r hr => hd.contDiffAt.comp r (hΦ r hr)) hz
    (fun r => smoothTransition.nonneg _) ht

/-- The areas of all absolute superlevel sets are invariant. -/
theorem Closed.absolute_superlevel (h : Closed m f T θ u) (hm : SymbolBound m)
    (ht : t ∈ Icc 0 T) {a : ℝ} (ha : 0 ≤ a) :
    volume {z | a < |θ t z|} = volume {z | a < |f z|} :=
  h.level_measure hm continuous_id.abs abs_away abs_zero ht ha

/-! ### Positive powers and smooth observables -/

/-- Every positive absolute moment is finite, including powers below one.
Choose the Schwartz seminorm after fixing the exponent. -/
theorem Rapid.absolute_moment_integrable (hf : Rapid f) {p : ℝ} (hp : 0 < p) :
    Integrable (fun z => |f z| ^ p) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / p)
  have hnp := (div_lt_iff₀ hp).mp hn
  have hdim : Module.finrank ℝ Point = 2 := by simp [Point, Module.finrank_prod]
  have hw : Integrable (fun z : Point => (1 + ‖z‖) ^ (-((n : ℝ) * p))) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact integrable_one_add_norm (E := Point) (μ := (volume : Measure ℝ).prod volume)
      (r := (n : ℝ) * p) (by simpa only [hdim, Nat.cast_ofNat] using hnp)
  obtain ⟨C, hC⟩ := hf.2 n 0
  have hm : Measurable (fun z => |f z| ^ p) := hf.1.continuous.abs.measurable.pow_const p
  refine (hw.const_mul (C ^ p)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  have hb := hC z
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hb
  have hle := rpow_le_rpow (by positivity) hb hp.le
  rw [mul_rpow (by positivity) (abs_nonneg _), ← rpow_natCast, ← rpow_mul (by positivity)] at hle
  rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _), rpow_neg (by positivity),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hle

/-- All positive absolute moments of the scalar are conserved. -/
theorem Closed.absolute_moment (h : Closed m f T θ u) (hm : SymbolBound m)
    (ht : t ∈ Icc 0 T) {p : ℝ} (hp : 0 < p) :
    (∫ z, |θ t z| ^ p) = ∫ z, |f z| ^ p := by
  have hf : Rapid f := h.2.1 ▸ h.rapid_at (t := 0) ⟨le_rfl, h.1.le⟩
  have hd (r : ℝ) (hr : r ≠ 0) : ContDiffAt ℝ 1 (fun x : ℝ => |x| ^ p) r := by
    have he : ContDiffAt ℝ 1 (fun x : ℝ => x ^ p) |r| :=
      Real.contDiffAt_rpow_const (n := 1) (Or.inl (abs_ne_zero.mpr hr))
    exact he.comp r (abs_away r hr)
  exact h.renormalized hm hd (by rw [abs_zero, zero_rpow hp.ne']) ht
    (hf.absolute_moment_integrable hp) ((h.rapid_at ht).absolute_moment_integrable hp)

/-- A C¹ observable vanishing at zero is bounded by a constant times
the scalar on its bounded range. -/
theorem Rapid.observable_integrable (hf : Rapid f) (hΦ : ContDiff ℝ 1 Φ) (h0 : Φ 0 = 0) :
    Integrable (fun z => Φ (f z)) := by
  obtain ⟨R, hR⟩ := hf.2 0 0
  have hg (z : Point) : ‖f z‖ ≤ R := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hR z
  have hr : 0 ≤ R := (norm_nonneg _).trans (hg 0)
  have hD : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ) R).exists_bound_of_continuousOn hD.continuousOn
  refine (hf.integrable.norm.const_mul C).mono'
    (hΦ.continuous.comp hf.1.continuous).aestronglyMeasurable ?_
  filter_upwards with z
  have he := (convex_closedBall (0 : ℝ) R).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hΦ.differentiable one_ne_zero x) hC
    (Metric.mem_closedBall_self hr) (mem_closedBall_zero_iff.mpr (hg z))
  simpa only [h0, sub_zero] using he

theorem Closed.smooth_observable (h : Closed m f T θ u) (hm : SymbolBound m)
    (hΦ : ContDiff ℝ 1 Φ) (h0 : Φ 0 = 0) (ht : t ∈ Icc 0 T) :
    (∫ z, Φ (θ t z)) = ∫ z, Φ (f z) := by
  have hf : Rapid f := h.2.1 ▸ h.rapid_at (t := 0) ⟨le_rfl, h.1.le⟩
  exact h.renormalized hm (fun _ _ => hΦ.contDiffAt) h0 ht
    (hf.observable_integrable hΦ h0) ((h.rapid_at ht).observable_integrable hΦ h0)

theorem Closed.signed_mass (h : Closed m f T θ u) (hm : SymbolBound m)
    (ht : t ∈ Icc 0 T) : (∫ z, θ t z) = ∫ z, f z :=
  h.smooth_observable hm (Φ := id) contDiff_id rfl ht

/-- The positive and negative tails are invariant separately. -/
theorem Closed.signed_superlevels (h : Closed m f T θ u) (hm : SymbolBound m)
    (ht : t ∈ Icc 0 T) {a : ℝ} (ha : 0 ≤ a) :
    volume {z | a < θ t z} = volume {z | a < f z} ∧
    volume {z | θ t z < -a} = volume {z | f z < -a} := by
  refine ⟨h.level_measure hm (Φ := id) continuous_id (fun _ _ => contDiffAt_id) rfl ht ha, ?_⟩
  have hs (r : ℝ) : a < -r ↔ r < -a := by constructor <;> intro hlt <;> linarith
  simpa only [hs] using
    h.level_measure hm (Φ := fun x => -x) continuous_id.neg
      (fun _ _ => contDiffAt_id.neg) neg_zero ht ha

end LogEuler.Plane
