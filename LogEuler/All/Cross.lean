/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Core
public import LogEuler.Higher.Frequency
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Fourier inversion of the mixed derivative for every polynomial heat order. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace LogEuler.Plane.Higher

/-- Absolute convergence with both coordinate factors, before inversion. -/
theorem cross_freq_integrable (n : ℕ) {h : ℝ} (hh : 0 < h) (z : Point) :
    Integrable (fun k : Point => -(k.1*k.2) * symbol n h k * cos (dot k z)) := by
  refine ((heat_freq_cos_integrable (half_pos hh) z).norm.const_mul
    ((2 : ℝ)^n * n.factorial)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold symbol heatMultiplier sq dot
    fun_prop
  · filter_upwards with k
    have hx := sq_nn k
    have hs : 0 ≤ symbol n h k := by unfold symbol heatMultiplier; positivity
    have he : 0 ≤ heatMultiplier (h/2) k := (exp_pos _).le
    simp only [norm_mul, Real.norm_of_nonneg hs, Real.norm_of_nonneg he]
    calc
      _ ≤ ‖-(k.1*k.2)‖ * ((2:ℝ)^n * n.factorial * heatMultiplier (h/2) k) *
          ‖cos (dot k z)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (symbol_le_half n hh k)
          (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring

/-- Strip the time power first. The derivative then inserts exactly one
additional squared frequency without differentiating a polynomial. -/
private def raw (n : ℕ) (z : Point) (h : ℝ) (k : Point) : ℝ :=
  (-(k.1*k.2) * cos (dot k z) * (sq k)^n) * heatMultiplier h k

private theorem extract_power (n : ℕ) (z : Point) (h : ℝ) (k : Point) :
    -(k.1*k.2) * symbol n h k * cos (dot k z) = h^n * raw n z h k := by
  unfold symbol raw
  rw [mul_pow]
  ring

private theorem raw_integrable (n : ℕ) {h : ℝ} (hh : 0 < h) (z : Point) :
    Integrable (raw n z h) := by
  refine ((cross_freq_integrable n hh z).const_mul (h^n)⁻¹).congr ?_
  filter_upwards with k
  rw [extract_power, inv_mul_cancel_left₀ (pow_pos hh n).ne']

private theorem raw_deriv (n : ℕ) (z k : Point) (h : ℝ) :
    HasDerivAt (fun r => raw n z r k) (-raw (n+1) z h k) h := by
  have he : -raw (n+1) z h k =
      (-(k.1*k.2) * cos (dot k z) * (sq k)^n) * (exp (-h * sq k) * (-1 * sq k)) := by
    rw [raw, heatMultiplier, pow_succ]
    ring
  rw [he]
  exact ((hasDerivAt_id' h).neg.mul_const (sq k)).exp.const_mul
    (-(k.1*k.2) * cos (dot k z) * (sq k)^n)

private theorem raw_mono (n : ℕ) (z k : Point) {s r : ℝ} (hs : s ≤ r) :
    ‖raw n z r k‖ ≤ ‖raw n z s k‖ := by
  unfold raw heatMultiplier
  rw [norm_mul _ (exp _), norm_mul _ (exp _), Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hs) (sq_nn k))) (norm_nonneg _)

private def inverseRaw (n : ℕ) (z : Point) (h : ℝ) : ℝ :=
  ((2*π)^2)⁻¹ * ∫ k, raw n z h k

/-- On `r > h/2`, the absolute derivative is dominated by the integrable
order-`n+1` raw multiplier at time `h/2`. -/
private theorem inverseRaw_deriv (n : ℕ) {h : ℝ} (hh : 0 < h) (z : Point) :
    HasDerivAt (inverseRaw n z) (-inverseRaw (n+1) z h) h := by
  have hmeas (s : ℝ) : AEStronglyMeasurable (raw n z s) volume := by
    apply Continuous.aestronglyMeasurable
    unfold raw heatMultiplier dot sq
    fun_prop
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := raw n z) (F' := fun s k => -raw (n+1) z s k) (x₀ := h)
    (s := Ioi (h/2)) (bound := fun k => ‖raw (n+1) z (h/2) k‖)
    (Ioi_mem_nhds (half_lt_self hh)) (Eventually.of_forall hmeas)
    (raw_integrable n hh z) (raw_integrable (n+1) hh z).neg.aestronglyMeasurable
    (ae_of_all _ fun k r hr => by
      rw [norm_neg]
      exact raw_mono _ _ _ (mem_Ioi.mp hr).le)
    (raw_integrable (n+1) (half_pos hh) z).norm
    (ae_of_all _ fun k r _ => raw_deriv n z k r)
  have hp := hd.2.const_mul ((2*π)^2)⁻¹
  rw [integral_neg, mul_neg] at hp
  exact hp

private theorem cross_zero {h : ℝ} (hh : 0 < h) (z : Point) :
    crossHeat 0 h z = mixedHeat h z := by
  by_cases hs : sq z = 0
  · have hx : z.1 = 0 := by unfold sq at hs; nlinarith [sq_nonneg z.2]
    simp [crossHeat, mixedHeat, hx]
  have he : -(1 / (h * (4 / sq z))) = -sq z / (4 * h) := by field_simp
  rw [crossHeat, radial, scale, he, mixedHeat]
  field_simp

/-- Recover the radial derivative from a genuine heat-time derivative by
an invertible change of variables. On either axis the entire function is zero,
so the value of the radial derivative at zero never enters the argument. -/
private theorem cross_step (n : ℕ) (z : Point) {h D : ℝ}
    (hd : HasDerivAt (fun r => crossHeat n r z) D h) :
    crossHeat (n+1) h z = (n : ℝ) * crossHeat n h z - h * D := by
  let c := z.1 * z.2 * scale z ^ 3 / (16 * π)
  change c * radial (n+1) (h * scale z) = (n : ℝ) * (c * radial n (h * scale z)) - h * D
  by_cases hc : c = 0
  · have hD : D = 0 := hd.unique (by
      change HasDerivAt (fun r => c * radial n (r * scale z)) 0 h
      simp only [hc, zero_mul]
      exact hasDerivAt_const h 0)
    simp [hc, hD]
  have hs : scale z ≠ 0 := fun h0 => hc (by simp [c, h0])
  have hd' : HasDerivAt (fun r => crossHeat n (r / scale z) z / c)
      (D * (1 / scale z) / c) (h * scale z) :=
    (hd.comp_of_eq (h * scale z) ((hasDerivAt_id' (h * scale z)).div_const (scale z))
      (mul_div_cancel_right₀ h hs).symm).div_const c
  have hf : (fun r => crossHeat n (r / scale z) z / c) = radial n := by
    funext r
    change c * radial n (r / scale z * scale z) / c = _
    rw [div_mul_cancel₀ _ hs, mul_div_cancel_left₀ _ hc]
  rw [hf] at hd'
  rw [radial, hd'.deriv]
  field_simp

private theorem cross_identity (n : ℕ) (z : Point) :
    ∀ h : ℝ, 0 < h → h^n * inverseRaw n z h = crossHeat n h z := by
  induction n with
  | zero =>
    intro h hh
    have he := heat_fourier_mixed hh z
    rw [pow_zero, one_mul, inverseRaw, cross_zero hh, ← he]
    congr 1
    apply integral_congr_ae
    filter_upwards with k
    rw [raw, pow_zero]
    ring
  | succ n ih =>
    intro h hh
    have hloc : (fun r => crossHeat n r z) =ᶠ[𝓝 h] (fun r => r^n * inverseRaw n z r) := by
      filter_upwards [Ioi_mem_nhds hh] with r hr
      exact (ih r hr).symm
    have hd := ((hasDerivAt_pow n h).fun_mul (inverseRaw_deriv n hh z)).congr_of_eventuallyEq hloc
    rw [cross_step n z hd, ← ih h hh]
    cases n with
    | zero => simp
    | succ j => rw [Nat.succ_sub_one, pow_succ h j]; ring

/-- Exact mixed derivative multiplier in angular frequency normalization,
valid at every spatial point including the origin. -/
theorem cross_fourier (n : ℕ) {h : ℝ} (hh : 0 < h) (z : Point) :
    Integrable (fun k : Point => -(k.1*k.2) * symbol n h k * cos (dot k z)) ∧
      ((2*π)^2)⁻¹ * (∫ k : Point, -(k.1*k.2) * symbol n h k * cos (dot k z)) =
        crossHeat n h z := by
  refine ⟨cross_freq_integrable n hh z, ?_⟩
  simp_rw [extract_power]
  rw [integral_const_mul, mul_left_comm]
  exact cross_identity n z h hh

end LogEuler.Plane.Higher
