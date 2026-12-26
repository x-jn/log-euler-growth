/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Precision.Commutator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Small residuals in the Lipschitz norm

A slow cutoff makes both its gradient and the Lipschitz constant of its
gradient small. In the transport error only the derivative of the cutoff
sees the full velocity. The other derivative acts on a commutator.
-/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Precision
open Steady

variable {M H a r : ℝ} {g χ : Field}

private theorem derivative_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point → E} (hd : Differentiable ℝ F) (hb : ∀ z, ‖fderiv ℝ F z‖ ≤ M)
    (x y : Point) : ‖F x - F y‖ ≤ M * ‖x-y‖ :=
  (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z _ => hb z) (mem_univ y) (mem_univ x)

/-- One dilation parameter makes both bounds small, with the central square
unchanged. The gradient Lipschitz bound acquires two factors of the scale. -/
theorem small_cut_jet (ha : 0 < a) :
    ∃ t ∈ Ioc (0:ℝ) 1, (∀ x, ‖fderiv ℝ (cut t) x‖ ≤ a) ∧
      ∀ x y, ‖fderiv ℝ (cut t) x - fderiv ℝ (cut t) y‖ ≤ a * ‖x-y‖ := by
  have hb := rapid_of_smooth_compact base_smooth base_compact
  obtain ⟨B, hB⟩ := hb.2 0 2
  let C := max 1 (max B (slope base))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have h₁ (z : Point) : ‖fderiv ℝ base z‖ ≤ C :=
    (hb.le_slope z).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ (z : Point) : ‖fderiv ℝ (fderiv ℝ base) z‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    refine le_trans ?_ ((le_max_left B (slope base)).trans (le_max_right _ _))
    simpa only [pow_zero, one_mul] using hB z
  let t := min 1 (a/C)
  have ht : 0 < t := lt_min zero_lt_one (div_pos ha hC)
  have ht' : t ≤ 1 := min_le_left _ _
  have hc : C*t ≤ a := by rw [mul_comm]; exact (le_div_iff₀ hC).mp (min_le_right _ _)
  let S := t • (1 : Point →L[ℝ] Point)
  have hS : ‖S‖ ≤ t := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm ht.le ?_
    intro d hd
    change ‖t • d‖ ≤ t
    rw [norm_smul, Real.norm_of_nonneg ht.le, hd, mul_one]
  have he (x : Point) : fderiv ℝ (cut t) x = (fderiv ℝ base (S x)).comp S :=
    ((base_smooth.differentiable (by simp) (S x)).hasFDerivAt.comp x S.hasFDerivAt).fderiv
  refine ⟨t, ⟨ht, ht'⟩, ?_, ?_⟩
  · intro x
    rw [he]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (h₁ _) hS (norm_nonneg _) hC.le)).trans hc
  intro x y
  have hd := (base_smooth.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hxy := derivative_lip hd h₂ (S x) (S y)
  have hs : ‖S x - S y‖ ≤ ‖x-y‖ := by
    rw [← map_sub]
    exact (S.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hS.trans ht'))
  rw [he, he, ← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc
    _ ≤ C * ‖x-y‖ * t := mul_le_mul
      (hxy.trans (mul_le_mul_of_nonneg_left hs hC.le)) hS (norm_nonneg _) (by positivity)
    _ ≤ _ := by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

private theorem velocity_lip (hm : 0 ≤ M) (hg : Bdd g) (hd : ContDiff ℝ ∞ g)
    (hb : ∀ z, ‖fderiv ℝ g z‖ ≤ M) (x y : Point) :
    ‖vel g x - vel g y‖ ≤ M*(4*√π) * ‖x-y‖ := by
  rw [vel, vel, ← integral_sub (vel_integrable hg x) (vel_integrable hg y)]
  calc
    _ ≤ ∫ z, (M * ‖x-y‖) * ‖singleKernel z‖ := by
      refine norm_integral_le_of_norm_le (singleKernel_integrable.norm.const_mul _) ?_
      filter_upwards with z
      rw [← sub_smul, norm_smul]
      have h := derivative_lip (hd.differentiable (by simp)) hb (x-z) (y-z)
      rw [sub_sub_sub_cancel_right] at h
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul, mul_right_comm M (4*√π)]
      exact mul_le_mul_of_nonneg_left singleKernel_l1 (by positivity)

private def coeff (g χ : Field) (x : Point) : Point →L[ℝ] ℝ := g x • fderiv ℝ χ x

private theorem coeff_bounds {B : ℝ} (hg : Bdd g) (hd : ContDiff ℝ ∞ g)
    (hb : ∀ z, ‖fderiv ℝ g z‖ ≤ M) (hc : ∀ z, ‖fderiv ℝ χ z‖ ≤ B)
    (hJ : ∀ x y, ‖fderiv ℝ χ x - fderiv ℝ χ y‖ ≤ H * ‖x-y‖) :
    (∀ z, ‖coeff g χ z‖ ≤ B) ∧
    ∀ x y, ‖coeff g χ x - coeff g χ y‖ ≤ (H+M*B) * ‖x-y‖ := by
  constructor
  · intro z
    rw [coeff, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg.2 z)).trans (hc z)
  intro x y
  have he : coeff g χ x - coeff g χ y =
      g x • (fderiv ℝ χ x - fderiv ℝ χ y) + (g x - g y) • fderiv ℝ χ y := by
    apply ContinuousLinearMap.ext
    intro z
    change g x * fderiv ℝ χ x z - g y * fderiv ℝ χ y z =
      g x * (fderiv ℝ χ x z - fderiv ℝ χ y z) + (g x - g y) * fderiv ℝ χ y z
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs (g x), add_mul, mul_right_comm M B]
  exact add_le_add
    ((mul_le_of_le_one_left (norm_nonneg _) (hg.2 x)).trans (hJ x y))
    (mul_le_mul (derivative_lip (hd.differentiable (by simp)) hb x y) (hc y)
      (norm_nonneg _) ((norm_nonneg _).trans (derivative_lip (hd.differentiable (by simp)) hb x y)))

private theorem apply_lip {P Q : Point →L[ℝ] ℝ} {v w : Point} {A B C D : ℝ}
    (hP : ‖P‖ ≤ A) (hQ : ‖P-Q‖ ≤ B) (hw : ‖w‖ ≤ C) (hv : ‖v-w‖ ≤ D) :
    |P v - Q w| ≤ A*D + B*C := by
  have he : P v - Q w = P (v-w) + (P-Q) w := by
    rw [map_sub]
    change P v - Q w = P v - P w + (P w - Q w)
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact add_le_add
    ((P.le_opNorm _).trans (mul_le_mul hP hv (norm_nonneg _) ((norm_nonneg _).trans hP)))
    (((P-Q).le_opNorm _).trans (mul_le_mul hQ hw (norm_nonneg _) ((norm_nonneg _).trans hQ)))


private theorem product_estimates (hm : 1 ≤ M) (hg : Bdd g) (hd : ContDiff ℝ ∞ g)
    (hb : ∀ x, ‖fderiv ℝ g x‖ ≤ M) (ha : ∀ x, fderiv ℝ g x (vel g x) = 0)
    (hJ : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ H * ‖x-y‖)
    (ha' : a ∈ Ioc (0:ℝ) 1) (hχ : ContDiff ℝ ∞ χ) (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hdχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ a)
    (hJχ : ∀ x y, ‖fderiv ℝ χ x - fderiv ℝ χ y‖ ≤ a * ‖x-y‖) :
    (∀ x y, ‖fderiv ℝ (g*χ) x - fderiv ℝ (g*χ) y‖ ≤ (1+M+(H+M)) * ‖x-y‖) ∧
    ∀ x y, |Residual (g*χ) x - Residual (g*χ) y| ≤
      ((4*M+2)*(a*(4*√π)) + (H+M+M^2)*(∫ z, errorTerm a z)) * ‖x-y‖ := by
  have hc' : Bdd χ :=
    ⟨hχ.continuous.measurable, fun z => (abs_of_nonneg (hc z).1).trans_le (hc z).2⟩
  obtain ⟨hP, hp⟩ := coeff_bounds hg hd hb hdχ hJχ
  obtain ⟨hQ, hq⟩ := coeff_bounds hc' hχ (fun z => (hdχ z).trans ha'.2) hb hJ
  simp only [one_mul] at hq
  have he (x : Point) : fderiv ℝ (g*χ) x = coeff g χ x + coeff χ g x :=
    fderiv_mul (hd.differentiable (by simp) x) (hχ.differentiable (by simp) x)
  have hv := bounded_mul hg hχ hc
  have hu : ∀ z, ‖fderiv ℝ (g*χ) z‖ ≤ M+1 := by
    intro z
    rw [he, add_comm M]
    exact (norm_add_le _ _).trans (add_le_add ((hP z).trans ha'.2) (hQ z))
  constructor
  · intro x y
    rw [he, he, add_sub_add_comm, add_mul (1+M)]
    have he' : a + M*a ≤ 1+M :=
      add_le_add ha'.2 (mul_le_of_le_one_right (zero_le_one.trans hm) ha'.2)
    exact (norm_add_le _ _).trans (add_le_add
      ((hp x y).trans (mul_le_mul_of_nonneg_right he' (norm_nonneg _))) (hq x y))
  let W := fun z => vel (g*χ) z - χ z • vel g z
  have hre (z : Point) : Residual (g*χ) z =
      coeff g χ z (vel (g*χ) z) + coeff χ g z (W z) := by
    have hw : coeff χ g z (W z) = coeff χ g z (vel (g*χ) z) := by
      change χ z • fderiv ℝ g z (vel (g*χ) z - χ z • vel g z) =
        χ z • fderiv ℝ g z (vel (g*χ) z)
      rw [map_sub, map_smul, ha z, smul_zero, sub_zero]
    rw [Residual, he, hw]
    rfl
  intro x y
  have hid := velocity_lip (by linarith : 0 ≤ M+1) hv (hd.mul hχ) hu x y
  have h1 := apply_lip (hP x) (hp x y) (vel_bound hv y) hid
  have h2 := apply_lip (hQ x) (hq x y) (commutator hg hχ hc hdχ y)
    (commutator_lip hm hg hd hb ha'.1 hc hχ hdχ x y)
  rw [hre, hre, add_sub_add_comm]
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private theorem select_cut_precision (hm : 1 ≤ M) (hH : 1 ≤ H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a ∈ Ioc (0:ℝ) 1, a * (4*√π) + M * (∫ z, errorTerm a z) ≤ δ ∧
      (4*M+2)*(a*(4*√π)) + (H+M+M^2)*(∫ z, errorTerm a z) ≤ δ := by
  have hk : 1 ≤ 4*M+2 := by linarith
  have hc : M ≤ H+M+M^2 := by nlinarith
  have h0 := zero_lt_one.trans_le hk
  obtain ⟨a, ha, he⟩ := choose_precision (H+M+M^2) (div_pos hδ h0)
  have hi : 0 ≤ ∫ z, errorTerm a z :=
    integral_nonneg fun z => by unfold errorTerm; positivity
  have hb : 0 ≤ (H+M+M^2)*(∫ z, errorTerm a z) :=
    mul_nonneg ((zero_le_one.trans hm).trans hc) hi
  refine ⟨a, ha, ?_, ?_⟩
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hi)).trans
      (he.trans (div_le_self hδ.le hk))
  rw [le_div_iff₀ h0, mul_comm, mul_add] at he
  exact (add_le_add le_rfl (le_mul_of_one_le_left hb hk)).trans he

/-- The Lipschitz constant of the gradient is fixed before the tolerance.
Both the residual and its Lipschitz constant can then be made arbitrarily
small without changing the central plateau. -/
theorem truncate_jet (hm : 1 ≤ M) (hr : 0 < r) (hr' : r ≤ 1)
    (hg : Profile g) (hd : ContDiff ℝ ∞ g) (hb : ∀ x, ‖fderiv ℝ g x‖ ≤ M)
    (ha : ∀ x, fderiv ℝ g x (vel g x) = 0) (hp : ∀ z : Point, r ≤ z.1 → r ≤ z.2 → g z = 1)
    (hH : 1 ≤ H) (hJ : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ H * ‖x-y‖) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ δ : ℝ, 0 < δ → ∃ A : Field, Control A (M+1) D δ ∧
      ∀ z : Point, r ≤ z.1 → z.1 ≤ 1 → r ≤ z.2 → z.2 ≤ 1 → A z = 1 := by
  refine ⟨1+M+(H+M), by linarith, ?_⟩
  intro δ hδ
  obtain ⟨a, ha', he, he'⟩ := select_cut_precision hm hH hδ
  obtain ⟨t, ht, ht', ht''⟩ := small_cut_jet ha'.1
  obtain ⟨hA, hR⟩ := product_estimates hm hg.1 hd hb ha hJ ha'
    (cut_smooth t) (cut_range t) ht' ht''
  have hc : HasCompactSupport (g * cut t) :=
    (base_compact.comp_smul ht.1.ne').mul_left (f := g)
  have h1 (z : Point) (hx : r ≤ z.1) (hx' : z.1 ≤ 1) (hy : r ≤ z.2) (hy' : z.2 ≤ 1) :
      (g * cut t) z = 1 := by
    have hz : ‖z‖ ≤ 1 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hr.trans_le hx),
        abs_of_pos (hr.trans_le hy)]
      exact max_le hx' hy'
    rw [Pi.mul_apply, hp z hx hy, cut_one ht hz, mul_one]
  refine ⟨g * cut t, ⟨⟨?_, product_slope hg.1 hd hb (cut_smooth t) (cut_range t) ht' ha'.2,
    fun x => (product_advection hm hg.1 hd hb ha (cut_smooth t) (cut_range t) ht' x).trans he⟩,
    hA, fun x y => (hR x y).trans (mul_le_mul_of_nonneg_right he' (norm_nonneg _))⟩, h1⟩
  refine ⟨rapid_of_smooth_compact (hd.mul (cut_smooth t)) hc, hc, ?_, ?_,
    (bounded_mul hg.1 (cut_smooth t) (cut_range t)).2, h1 (1,1) hr' le_rfl hr' le_rfl⟩
  · intro x y
    obtain ⟨hx,hy⟩ := hg.2.1 x y
    simp [hx, hy, cut, base, sq]
  · intro z
    rw [Pi.mul_apply, ← mul_assoc]
    exact mul_nonneg (profile_sign hg z) (cut_range t z).1

end LogEuler.Plane.Precision
