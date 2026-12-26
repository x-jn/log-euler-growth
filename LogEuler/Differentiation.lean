/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Heat
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ContDiff
namespace LogEuler.Plane

/-! ## Integrability of the exact Fourier multiplier -/

private theorem cos_bound (s : ℝ) : ‖cos s‖ ≤ 1 := by
  simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one s

private theorem sin_bound (s : ℝ) : ‖sin s‖ ≤ 1 := by
  simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one s

private theorem continuous_dot_left (x : Point) : Continuous (fun k : Point => dot k x) := by
  unfold dot
  fun_prop

private theorem continuous_dot_right (k : Point) : Continuous (fun x : Point => dot k x) := by
  unfold dot
  fun_prop

private theorem cos_integrable {f : Field} (hf : Integrable f) (k : Point) :
    Integrable (fun x => f x * cos (dot k x)) :=
  hf.mul_bdd (Real.continuous_cos.comp (continuous_dot_right k)).aestronglyMeasurable
    (Eventually.of_forall fun x => cos_bound (dot k x))

private theorem sin_integrable {f : Field} (hf : Integrable f) (k : Point) :
    Integrable (fun x => -(f x * sin (dot k x))) :=
  (hf.mul_bdd (Real.continuous_sin.comp (continuous_dot_right k)).aestronglyMeasurable
    (Eventually.of_forall fun x => sin_bound (dot k x))).neg

private theorem continuous_hat {f : Field} (hf : Integrable f) : Continuous (transform f) := by
  apply Continuous.prodMk
  · apply continuous_of_dominated
      (fun k => (cos_integrable hf k).aestronglyMeasurable) _ hf.norm
      (Eventually.of_forall fun x => continuous_const.mul (Real.continuous_cos.comp (continuous_dot_left x)))
    exact fun k => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (cos_bound _)
  · apply continuous_of_dominated
      (fun k => (sin_integrable hf k).aestronglyMeasurable) _ hf.norm
      (Eventually.of_forall fun x => (continuous_const.mul (Real.continuous_sin.comp (continuous_dot_left x))).neg)
    exact fun k => Eventually.of_forall fun x => by
      rw [norm_neg, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (sin_bound _)

/-- A polynomial bound for the *numerator* of the multiplier.
There is no regularity assumption at zero. -/
def SymbolBound (m : ℝ → ℝ) : Prop :=
  Measurable m ∧ ∃ N : ℕ, ∀ r : ℝ, ‖m r‖ ≤ (1 + r ^ 2) ^ N

private theorem single_le_sq (r : ℝ) : single r ≤ r ^ 2 := by
  simpa only [single, add_sub_cancel_left] using
    Real.log_le_sub_one_of_pos (show 0 < 1 + r ^ 2 by positivity)

private theorem single_nn (r : ℝ) : 0 ≤ single r :=
  Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))

theorem SymbolBound.single_bound : SymbolBound single := by
  refine ⟨by unfold single; fun_prop, 1, fun r => ?_⟩
  rw [pow_one, Real.norm_of_nonneg (single_nn r)]
  exact (single_le_sq _).trans (le_add_of_nonneg_left zero_le_one)

private theorem symbolBound_pow {g : ℝ → ℝ} (hg : Measurable g)
    (h0 : ∀ r, 0 ≤ g r) (h1 : ∀ r, g r ≤ r ^ 2) {p : ℝ} (hp : 0 ≤ p) :
    SymbolBound (fun r => (g r) ^ p) := by
  obtain ⟨n, hn⟩ := exists_nat_ge p
  refine ⟨by fun_prop, n, fun r => ?_⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (h0 r) _), ← Real.rpow_natCast]
  exact (Real.rpow_le_rpow (h0 r) ((h1 r).trans (le_add_of_nonneg_left zero_le_one)) hp).trans
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg r)) hn)

theorem SymbolBound.logPower_bound {δ : ℝ} (hδ : 0 ≤ δ) : SymbolBound (logPower δ) :=
  symbolBound_pow single_bound.1 single_nn single_le_sq hδ

theorem SymbolBound.doublePower_bound {γ : ℝ} (hγ : 0 ≤ γ) :
    SymbolBound (doublePower γ) := by
  apply symbolBound_pow (g := fun r => Real.log (1 + single r)) _ _ _ hγ
  · exact (measurable_const.add single_bound.1).log
  · exact fun r => Real.log_nonneg (le_add_of_nonneg_right (single_nn r))
  · intro r
    apply le_trans _ (single_le_sq r)
    simpa only [add_sub_cancel_left] using
      Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (single_nn r))

variable {m : ℝ → ℝ}

private theorem measurable_drift (hm : SymbolBound m) : Measurable (drift m) := by
  have h : Measurable (fun k : Point => Real.sqrt (k.1 ^ 2 + k.2 ^ 2)) := by fun_prop
  have hp : Measurable (fun k : Point => potential m (Real.sqrt (k.1 ^ 2 + k.2 ^ 2))) := by
    unfold potential
    exact Measurable.ite (measurableSet_eq_fun h measurable_const)
      measurable_const ((hm.1.comp h).div (by fun_prop))
  exact hp.smul (measurable_snd.neg.prodMk measurable_fst)

private theorem sq_estimates (k : Point) :
    ‖k‖ ^ 2 ≤ sq k ∧ 1 + sq k ≤ (1 + ‖k‖) ^ 4 := by
  have h₁ : k.1 ^ 2 ≤ ‖k‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_fst_le k)
  have h₂ : k.2 ^ 2 ≤ ‖k‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_snd_le k)
  unfold sq
  constructor
  · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |k.1| |k.2| with h | h
    · rw [max_eq_right h, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  · nlinarith [norm_nonneg k, pow_nonneg (norm_nonneg k) 3, sq_nonneg (‖k‖ ^ 2)]

/-- The worst singularity allowed here is the Euler factor 1/|k|. -/
theorem SymbolBound.drift_growth (hm : SymbolBound m) :
    ∃ d : ℕ, ∀ k : Point, ‖drift m k‖ ≤ (1 + ‖k‖) ^ d * ‖k‖⁻¹ := by
  obtain ⟨N, hN⟩ := hm.2
  refine ⟨4 * N, fun k => ?_⟩
  by_cases hk : k = 0
  · simp [hk, drift]
  have hp : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hs : 0 < sq k := lt_of_lt_of_le (by positivity) (sq_estimates k).1
  rw [drift, norm_smul, show ‖(-k.2, k.1)‖ = ‖k‖ by simp [Prod.norm_def, max_comm]]
  change ‖potential m (√(sq k))‖ * ‖k‖ ≤ _
  rw [potential, ite_eq_right (Real.sqrt_pos.mpr hs).ne', norm_div, Real.sq_sqrt hs.le,
    Real.norm_of_nonneg hs.le, div_mul_eq_mul_div, pow_mul]
  calc
    _ ≤ ‖m (√(sq k))‖ * ‖k‖ / ‖k‖ ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (sq_estimates k).1
    _ = ‖m (√(sq k))‖ * ‖k‖⁻¹ := by
      rw [pow_two, ← div_div, mul_div_cancel_right₀ _ hp.ne', div_eq_mul_inv]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans (hN (√(sq k)))
      rw [Real.sq_sqrt hs.le]
      exact pow_le_pow_left₀ (by positivity) (sq_estimates k).2 N

/-- The quotient convention at the origin is included in this global estimate. -/
theorem norm_potential_single_le (r : ℝ) : ‖potential single r‖ ≤ 1 := by
  unfold potential single
  split
  · simp
  · rename_i h
    have hp : 0 < r ^ 2 := sq_pos_of_ne_zero h
    have hl : 0 ≤ Real.log (1 + r ^ 2) := log_nonneg (le_add_of_nonneg_right hp.le)
    rw [Real.norm_of_nonneg (div_nonneg hl hp.le), div_le_one hp]
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (show 0 < 1 + r ^ 2 by positivity)

theorem norm_drift_single_le (k : Point) : ‖drift single k‖ ≤ ‖k‖ := by
  unfold drift
  rw [norm_smul, show ‖(-k.2, k.1)‖ = ‖k‖ by simp [Prod.norm_def, max_comm]]
  exact mul_le_of_le_one_left (norm_nonneg k) (norm_potential_single_le _)

/-! ## Integrating trigonometric waves with finite moments

Differentiation changes the coefficient space from E to continuous linear maps
from the plane to E. This gives all orders by the same domination argument.
-/

private def pairing (k : Point) : Point →L[ℝ] ℝ :=
  k.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + k.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem pairing_apply (k x : Point) : pairing k x = dot k x := rfl

private theorem pairing_bound (k x : Point) : ‖pairing k x‖ ≤ 2 * (1 + ‖k‖) * ‖x‖ := by
  rw [pairing_apply, dot]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, two_mul, add_mul]
  exact add_le_add
    (mul_le_mul ((norm_fst_le k).trans (le_add_of_nonneg_left zero_le_one)) (norm_fst_le x)
      (norm_nonneg _) (by positivity))
    (mul_le_mul ((norm_snd_le k).trans (le_add_of_nonneg_left zero_le_one)) (norm_snd_le x)
      (norm_nonneg _) (by positivity))

section Oscillation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def FiniteMoments (a : Point → E) : Prop :=
  StronglyMeasurable a ∧ ∀ n : ℕ, Integrable (fun k : Point => (1 + ‖k‖) ^ n * ‖a k‖)

private def liftCoeff (a : Point → E) (k : Point) : Point →L[ℝ] E :=
  (pairing k).smulRight (a k)

private def osc (a b : Point → E) (x k : Point) : E :=
  sin (dot k x) • a k + cos (dot k x) • b k

omit [NormedSpace ℝ E] in
private theorem FiniteMoments.neg {a : Point → E} (ha : FiniteMoments a) : FiniteMoments (-a) := by
  exact ⟨ha.1.neg, fun n => by simpa only [Pi.neg_apply, norm_neg] using ha.2 n⟩

private theorem FiniteMoments.lift {a : Point → E} (ha : FiniteMoments a) :
    FiniteMoments (liftCoeff a) := by
  have hp : Continuous pairing := by unfold pairing; fun_prop
  have hsm : StronglyMeasurable (liftCoeff a) := by
    have hL : Continuous (fun p : (Point →L[ℝ] ℝ) × E =>
        ContinuousLinearMap.smulRightL ℝ ℝ ℝ Point E p.1 p.2) := by fun_prop
    exact hL.comp_stronglyMeasurable (hp.stronglyMeasurable.prodMk ha.1)
  refine ⟨hsm, fun n => ((ha.2 (n+1)).const_mul 2).mono' ?_ ?_⟩
  · exact ((show Continuous (fun k : Point => (1+‖k‖)^n) by fun_prop).stronglyMeasurable.mul
      hsm.norm).aestronglyMeasurable
  · apply Eventually.of_forall
    intro k
    have hb : ‖liftCoeff a k‖ ≤ 2 * (1 + ‖k‖) * ‖a k‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro x
      rw [liftCoeff, ContinuousLinearMap.smulRight_apply, norm_smul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (pairing_bound k x) (norm_nonneg _)
    rw [Real.norm_of_nonneg (by positivity), pow_succ]
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (1+‖k‖)^n)).trans_eq (by ring)

private theorem osc_bound (a b : Point → E) (x k : Point) :
    ‖osc a b x k‖ ≤ ‖a k‖ + ‖b k‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (sin_bound _)
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (cos_bound _)

private theorem osc_integrable {a b : Point → E} (ha : FiniteMoments a) (hb : FiniteMoments b)
    (x : Point) : Integrable (osc a b x) := by
  have hi : Integrable (fun k => ‖a k‖ + ‖b k‖) := by
    simpa only [pow_zero, one_mul] using! (ha.2 0).add (hb.2 0)
  exact hi.mono'
    ((((Real.continuous_sin.comp (continuous_dot_left x)).stronglyMeasurable.smul ha.1).add
        ((Real.continuous_cos.comp (continuous_dot_left x)).stronglyMeasurable.smul hb.1)).aestronglyMeasurable)
    (Eventually.of_forall (osc_bound _ _ _))

private theorem osc_deriv (a b : Point → E) (x k : Point) :
    HasFDerivAt (fun y => osc a b y k) (osc (liftCoeff (-b)) (liftCoeff a) x k) x := by
  have h : HasFDerivAt (fun y => dot k y) (pairing k) x := (pairing k).hasFDerivAt
  have hd := (h.sin.smul_const (a k)).add (h.cos.smul_const (b k))
  change HasFDerivAt _ (sin _ • _ + cos _ • _) _
  convert hd using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro y
    simp [liftCoeff, mul_smul, add_comm]

private theorem integral_osc_deriv {a b : Point → E} (ha : FiniteMoments a) (hb : FiniteMoments b)
    (x : Point) :
    HasFDerivAt (fun y => ∫ k, osc a b y k) (∫ k, osc (liftCoeff (-b)) (liftCoeff a) x k) x := by
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := osc a b) (F' := osc (liftCoeff (-b)) (liftCoeff a))
    (bound := fun k => ‖liftCoeff (-b) k‖ + ‖liftCoeff a k‖)
    univ_mem
    (Eventually.of_forall fun y => (osc_integrable ha hb y).aestronglyMeasurable)
    (osc_integrable ha hb x)
    (osc_integrable hb.neg.lift ha.lift x).aestronglyMeasurable
    (Eventually.of_forall fun k y _ => osc_bound _ _ y k)
    (by simpa only [pow_zero, one_mul] using! (hb.neg.lift.2 0).add (ha.lift.2 0))
    (Eventually.of_forall fun k y _ => osc_deriv a b y k)

private theorem integral_osc_smooth (n : ℕ) {a b : Point → E} (ha : FiniteMoments a)
    (hb : FiniteMoments b) : ContDiff ℝ n (fun x => ∫ k, osc a b x k) := by
  induction n generalizing E with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact (show Differentiable ℝ _ from
      fun x => (integral_osc_deriv ha hb x).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (integral_osc_deriv ha hb x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun x => ∫ k, osc a b x k) =
        (fun x => ∫ k, osc (liftCoeff (-b)) (liftCoeff a) x k) from
        funext fun x => (integral_osc_deriv ha hb x).fderiv]
    exact ih hb.neg.lift ha.lift

private theorem integral_osc_bounded (c : ℝ) (n : ℕ) {a b : Point → E}
    (ha : FiniteMoments a) (hb : FiniteMoments b) :
    ∃ C : ℝ, ∀ x : Point, ‖iteratedFDeriv ℝ n (c • fun y => ∫ k, osc a b y k) x‖ ≤ C := by
  induction n generalizing E with
  | zero =>
    refine ⟨‖c‖ * ∫ k, ‖a k‖ + ‖b k‖, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero, Pi.smul_apply, norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply norm_integral_le_of_norm_le _ (Eventually.of_forall fun k => osc_bound a b x k)
    simpa only [pow_zero, one_mul] using! (ha.2 0).add (hb.2 0)
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih hb.neg.lift ha.lift
    refine ⟨C, fun x => ?_⟩
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
    rw [show fderiv ℝ (c • fun x => ∫ k, osc a b x k) =
        c • (fun x => ∫ k, osc (liftCoeff (-b)) (liftCoeff a) x k) from
        funext fun x => ((integral_osc_deriv ha hb x).const_smul c).fderiv]
    exact hC x

end Oscillation

/-! ## Reconstruction, smoothness and incompressibility -/

private def sinCoeff (m : ℝ → ℝ) (f : Field) (k : Point) : Point :=
  (-(transform f k).1) • drift m k

private def cosCoeff (m : ℝ → ℝ) (f : Field) (k : Point) : Point :=
  (-(transform f k).2) • drift m k

private theorem wave_eq_osc (m : ℝ → ℝ) (f : Field) : wave m f = osc (sinCoeff m f) (cosCoeff m f) := by
  funext x k
  simp only [wave, osc, sinCoeff, cosCoeff, smul_smul, mul_neg, ← add_smul, neg_add, mul_comm]

/-- The factor |k|⁻¹ is locally integrable in the two-dimensional frequency plane.
At infinity it costs nothing. -/
private theorem integrable_weight_inv {w : Point → ℝ} (hw : Continuous w) (hi : Integrable w) :
    Integrable (fun k => w k * ‖k‖⁻¹) := by
  have hsm : AEStronglyMeasurable (fun k => w k * ‖k‖⁻¹) volume :=
    (hw.measurable.mul (by fun_prop : Measurable (fun k : Point => ‖k‖⁻¹))).aestronglyMeasurable
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Point) 1).exists_bound_of_continuousOn
    hw.continuousOn
  have hlow : IntegrableOn (fun k => w k * ‖k‖⁻¹) (Metric.ball 0 1) := by
    have hdim : Module.finrank ℝ Point = 2 := by
      simp [Point, Module.finrank_prod]
    have : (volume : Measure Point).IsAddHaarMeasure := by
      change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
      infer_instance
    refine integrableOn_ball_of_norm_le_rpow (by rw [hdim]; norm_num)
      (C := C) (α := 1) (by rw [hdim]; norm_num) ?_ hsm
    filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖k‖⁻¹), Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right (hC k (Metric.ball_subset_closedBall hk)) (by positivity)
  have hhigh : IntegrableOn (fun k => w k * ‖k‖⁻¹) (Metric.ball 0 1)ᶜ := by
    unfold IntegrableOn
    apply Integrable.mono' hi.norm.integrableOn hsm.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with k hk
    have hk' : 1 ≤ ‖k‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hk)
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖k‖⁻¹)]
    exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hk')
  exact integrableOn_univ.mp (by simpa using hlow.union hhigh)

private theorem coeff_moments (hm : SymbolBound m) {f : Field} (hf : Integrable f)
    (h : Moments f) {c : Point → ℝ} (hc : Continuous c)
    (hbound : ∀ k, ‖c k‖ ≤ ‖transform f k‖) :
    FiniteMoments (fun k => -(c k) • drift m k) := by
  have hsm : StronglyMeasurable (fun k => -(c k) • drift m k) :=
    hc.neg.stronglyMeasurable.smul (measurable_drift hm).stronglyMeasurable
  obtain ⟨d, hd⟩ := hm.drift_growth
  refine ⟨hsm, fun n => (integrable_weight_inv ?_ (h (n+d))).mono' ?_ ?_⟩
  · exact (show Continuous (fun k : Point => (1+‖k‖)^(n+d)) by fun_prop).mul
      (continuous_hat hf).norm
  · exact ((show Continuous (fun k : Point => (1+‖k‖)^n) by fun_prop).stronglyMeasurable.mul
      hsm.norm).aestronglyMeasurable
  · refine Eventually.of_forall fun k => ?_
    rw [Real.norm_of_nonneg (by positivity), norm_smul, norm_neg, pow_add]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul (hbound k) (hd k) (norm_nonneg _) (norm_nonneg _))
      (by positivity : 0 ≤ (1 + ‖k‖) ^ n)).trans_eq (by ring)

private theorem sinCoeff_moments (hm : SymbolBound m) {f : Field} (hf : Integrable f) (h : Moments f) :
    FiniteMoments (sinCoeff m f) :=
  coeff_moments hm hf h (continuous_hat hf).fst fun _ => norm_fst_le _

private theorem cosCoeff_moments (hm : SymbolBound m) {f : Field} (hf : Integrable f) (h : Moments f) :
    FiniteMoments (cosCoeff m f) :=
  coeff_moments hm hf h (continuous_hat hf).snd fun _ => norm_snd_le _

/-- The exact velocity law with the distinguished zero mode is well-defined. -/
theorem Moments.existsUnique_velocity_of_bound (hm : SymbolBound m) {f : Field}
    (h : Moments f) (hf : Integrable f) :
    ∃! u, Velocity m f u := by
  refine ⟨fun x => ((2 * π) ^ 2)⁻¹ • ∫ k, wave m f x k, ?_, ?_⟩
  · refine ⟨hf, fun k => ⟨cos_integrable hf k, sin_integrable hf k⟩, fun x => ⟨?_, rfl⟩⟩
    rw [wave_eq_osc]
    exact osc_integrable (sinCoeff_moments hm hf h) (cosCoeff_moments hm hf h) x
  · exact fun u hu => funext fun x => (hu.2.2 x).2

private theorem Velocity.eq_osc {f : Field} {u : Point → Point} (hv : Velocity m f u) :
    u = ((2 * π) ^ 2)⁻¹ • (fun x => ∫ k, osc (sinCoeff m f) (cosCoeff m f) x k) := by
  funext x
  rw [(hv.2.2 x).2, wave_eq_osc]
  rfl

/-- All spatial derivatives of the reconstructed velocity exist and are continuous. -/
theorem Velocity.smooth_of_bound (hm : SymbolBound m) {f : Field} {u : Point → Point}
    (hv : Velocity m f u) (h : Moments f) : ContDiff ℝ ∞ u := by
  rw [hv.eq_osc]
  exact ContDiff.const_smul (((2 * π) ^ 2)⁻¹ : ℝ) (contDiff_infty.mpr fun n =>
    integral_osc_smooth n (sinCoeff_moments hm hv.1 h) (cosCoeff_moments hm hv.1 h))

/-- Uniform spatial bounds at each fixed derivative order. -/
theorem Velocity.bounded_derivatives (hm : SymbolBound m) {f : Field} {u : Point → Point}
    (hv : Velocity m f u) (h : Moments f) (n : ℕ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n u x‖ ≤ C := by
  rw [hv.eq_osc]
  exact integral_osc_bounded _ _ (sinCoeff_moments hm hv.1 h) (cosCoeff_moments hm hv.1 h)

/-- Spatial Lipschitz control of the velocity for an individual scalar. -/
theorem Velocity.lipschitz (hm : SymbolBound m) {f : Field} {u : Point → Point}
    (hv : Velocity m f u) (h : Moments f) : ∃ C, LipschitzWith C u := by
  obtain ⟨C, hC⟩ := hv.bounded_derivatives hm h 1
  refine ⟨⟨C, le_trans (norm_nonneg _) (hC 0)⟩, lipschitzWith_of_nnNorm_fderiv_le
    ((hv.smooth_of_bound hm h).differentiable (by simp)) (fun x => ?_)⟩
  change ‖fderiv ℝ u x‖ ≤ C
  rw [← norm_iteratedFDeriv_one]
  exact hC x

private theorem osc_entry (m : ℝ → ℝ) (f : Field) (x v k : Point)
    (p : Point →L[ℝ] ℝ) :
    p (osc (liftCoeff (-cosCoeff m f)) (liftCoeff (sinCoeff m f)) x k v) =
      dot k v * ((transform f k).2 * sin (dot k x) - (transform f k).1 * cos (dot k x)) *
        p (drift m k) := by
  simp [osc, liftCoeff, sinCoeff, cosCoeff, pairing_apply]
  ring

/-- The integral for a derivative entry is absolutely convergent. -/
theorem Moments.integrable_fderiv_entry (hm : SymbolBound m) {f : Field}
    (h : Moments f) (hf : Integrable f) (x v : Point) (p : Point →L[ℝ] ℝ) :
    Integrable (fun k : Point =>
        dot k v * ((transform f k).2 * sin (dot k x) - (transform f k).1 * cos (dot k x)) *
        p (drift m k)) := by
  have hi := osc_integrable (cosCoeff_moments hm hf h).neg.lift (sinCoeff_moments hm hf h).lift x
  exact (p.integrable_comp (hi.apply_continuousLinearMap v)).congr
    (Eventually.of_forall fun k => osc_entry m f x v k p)

/-- A physical-space derivative in any direction, projected on any real covector.
The scalar coefficient multiplying the drift is the negative phased real part. -/
theorem Velocity.fderiv_entry_of_bound (hm : SymbolBound m) {f : Field} {u : Point → Point}
    (hv : Velocity m f u) (h : Moments f) (x v : Point) (p : Point →L[ℝ] ℝ) :
    p (fderiv ℝ u x v) = ((2 * π) ^ 2)⁻¹ * ∫ k : Point,
        dot k v * ((transform f k).2 * sin (dot k x) - (transform f k).1 * cos (dot k x)) *
        p (drift m k) := by
  have hs := sinCoeff_moments hm hv.1 h
  have hc := cosCoeff_moments hm hv.1 h
  have hd := (integral_osc_deriv hs hc x).const_smul (((2 * π) ^ 2)⁻¹ : ℝ)
  have hi := osc_integrable hc.neg.lift hs.lift x
  rw [hv.eq_osc, hd.fderiv]
  change p (((2 * π) ^ 2)⁻¹ •
    (∫ k, osc (liftCoeff (-cosCoeff m f)) (liftCoeff (sinCoeff m f)) x k) v) = _
  rw [map_smul,
    ContinuousLinearMap.integral_apply hi, ← p.integral_comp_comm (hi.apply_continuousLinearMap v),
    smul_eq_mul]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun k => osc_entry m f x v k p

/-- Trace cancellation holds at every point, with the exact original symbol. -/
theorem Velocity.divergence_of_bound (hm : SymbolBound m) {f : Field} {u : Point → Point}
    (hv : Velocity m f u) (h : Moments f) (x : Point) :
    (fderiv ℝ u x (1, 0)).1 + (fderiv ℝ u x (0, 1)).2 = 0 := by
  change ContinuousLinearMap.fst ℝ ℝ ℝ (fderiv ℝ u x (1, 0)) +
    ContinuousLinearMap.snd ℝ ℝ ℝ (fderiv ℝ u x (0, 1)) = 0
  rw [add_eq_zero_iff_eq_neg, hv.fderiv_entry_of_bound hm h, hv.fderiv_entry_of_bound hm h,
    ← mul_neg, ← integral_neg]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun k => ?_
  simp [dot, drift]
  ring

/-! ## The exact horizontal derivative for a single logarithm -/

theorem Moments.existsUnique_velocity {f : Field} (h : Moments f) (hf : Integrable f) :
    ∃! u, Velocity single f u :=
  h.existsUnique_velocity_of_bound SymbolBound.single_bound hf

theorem Velocity.smooth_single {f : Field} {u : Point → Point} (hv : Velocity single f u)
    (h : Moments f) : ContDiff ℝ ∞ u := hv.smooth_of_bound SymbolBound.single_bound h

theorem Velocity.divergence_single {f : Field} {u : Point → Point}
    (hv : Velocity single f u) (h : Moments f) (x : Point) :
    (fderiv ℝ u x (1, 0)).1 + (fderiv ℝ u x (0, 1)).2 = 0 :=
  hv.divergence_of_bound SymbolBound.single_bound h x

theorem Moments.integrable_mixedFreq {f : Field} (h : Moments f) (hf : Integrable f) :
    Integrable (fun k : Point => mixedFreq k * (transform f k).1) := by
  have hi := h.integrable_fderiv_entry SymbolBound.single_bound hf 0 (1, 0)
    (ContinuousLinearMap.fst ℝ ℝ ℝ)
  apply hi.neg.congr
  refine Eventually.of_forall fun k => ?_
  simp [dot, drift, mixedFreq, sq]
  ring

/-- The horizontal derivative of the horizontal velocity at the origin. -/
theorem Velocity.fderiv_horizontal {f : Field} {u : Point → Point}
    (hv : Velocity single f u) (h : Moments f) :
    (fderiv ℝ u 0 (1, 0)).1 = -compression f := by
  change ContinuousLinearMap.fst ℝ ℝ ℝ (fderiv ℝ u 0 (1, 0)) = _
  rw [hv.fderiv_entry_of_bound SymbolBound.single_bound h, compression, ← mul_neg, ← integral_neg]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun k => ?_
  simp [dot, drift, mixedFreq, sq]
  ring

theorem Velocity.hasDerivAt_horizontal {f : Field} {u : Point → Point}
    (hv : Velocity single f u) (h : Moments f) :
    HasDerivAt (fun s : ℝ => (u (s, 0)).1) (-compression f) 0 := by
  have hs := (hv.smooth_single h).differentiable (by simp)
  have hline : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) (1, 0) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (0 : ℝ))
  rw [← hv.fderiv_horizontal h]
  have hd := (hs 0).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) 0 hline
  exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt
    (f := u ∘ fun s : ℝ => (s, (0 : ℝ))) 0 hd

end LogEuler.Plane

