/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Steady.Core
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Uniform comparison with an approximately steady field. The velocity
difference is estimated on the entire plane, independently of support size. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped ContDiff Topology
namespace LogEuler.Plane.Steady

variable {A f : Field} {θ : History} {u : ℝ → Point → Point} {T t K b : ℝ}

/-- At a maximum at positive time we can test the derivative toward the past.
This includes the right endpoint of the time interval. -/
private theorem left_test {w : ℝ → ℝ} {d : ℝ} (ht : t ∈ Icc 0 T) (hp : 0 < t)
    (hm : IsMaxOn w (Icc 0 T) t) (hd : HasDerivWithinAt w d (Icc 0 T) t) : 0 ≤ d := by
  have hc := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc (𝕜 := ℝ) 0 T).segment_subset ht (show (0 : ℝ) ∈ Icc 0 T from
      ⟨le_rfl, ht.1.trans ht.2⟩))
  have hn : (0 - t) * d ≤ 0 :=
    hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt hc
  exact (mul_nonpos_iff.mp hn).resolve_left (fun h => (sub_neg.mpr hp).not_ge h.1) |>.2

/-- The rapid decay bounds can depend on the full solution. They serve
only to locate a maximum and disappear from the comparison constant. -/
private theorem attained (h : Closed single f T θ u) (hA : Rapid A)
    (hk : 0 ≤ K) (hb : 0 ≤ b) (ht : t ∈ Icc 0 T) {x : Point}
    (hp : 0 < exp (-K*t) * |θ t x - A x| - b*t) :
    ∃ s ∈ Icc 0 T, ∃ y : Point, ∀ r ∈ Icc 0 T, ∀ z : Point,
      exp (-K*r) * |θ r z - A z| - b*r ≤ exp (-K*s) * |θ s y - A y| - b*s := by
  let w : ℝ × Point → ℝ := fun p =>
    exp (-K * p.1) * |θ p.1 p.2 - A p.2| - b * p.1
  have hw : ContinuousOn w (Icc 0 T ×ˢ (univ : Set Point)) :=
    ((continuousOn_const.mul continuous_fst.continuousOn).rexp.mul
      (h.2.2.1.continuousOn.sub (hA.1.continuous.comp continuous_snd).continuousOn).abs).sub
      (continuousOn_const.mul continuous_fst.continuousOn)
  obtain ⟨C, hc⟩ := h.2.2.2.2.1 1 0
  obtain ⟨D, hd⟩ := hA.2 1 0
  have htail (r : ℝ) (hr : r ∈ Icc 0 T) (z : Point) :
      ‖z‖ * w (r, z) ≤ C + D := by
    have he : exp (-K * r) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hr.1)
    have hs : exp (-K*r) * |θ r z - A z| ≤ |θ r z| + |A z| :=
      (mul_le_of_le_one_left (abs_nonneg _) he).trans (abs_sub _ _)
    have hj := add_le_add (hc r hr z) (hd z)
    rw [pow_one, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, ← mul_add] at hj
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hb hr.1))
      (norm_nonneg z)).trans ?_
    exact (mul_le_mul (le_add_of_nonneg_left zero_le_one) hs
      (mul_nonneg (exp_pos _).le (abs_nonneg _)) (by positivity)).trans hj
  let R := max ‖x‖ ((C + D) / w (t, x))
  have hx : (t, x) ∈ Icc 0 T ×ˢ Metric.closedBall (0 : Point) R :=
    ⟨ht, mem_closedBall_zero_iff.mpr (le_max_left _ _)⟩
  obtain ⟨⟨s, y⟩, hsy, hmax⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_isMaxOn ⟨_, hx⟩
      (hw.mono (prod_mono (fun _ h => h) (subset_univ _)))
  refine ⟨s, hsy.1, y, fun r hr z => ?_⟩
  change w (r, z) ≤ w (s, y)
  rcases le_or_gt ‖z‖ R with hz | hz
  · exact hmax (a := (r, z)) ⟨hr, mem_closedBall_zero_iff.mpr hz⟩
  · have hz' : 0 < ‖z‖ := lt_of_le_of_lt ((norm_nonneg x).trans (le_max_left _ _)) hz
    have hbig := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hz)
    apply le_trans _ (hmax hx)
    apply le_of_mul_le_mul_left _ hz'
    exact (htail r hr z).trans hbig.le

/-- At a positive-time maximum, the spatial gradients agree. We use a
signed linear test for the absolute value, including at a possible zero. -/
private theorem max_test (h : Closed single f T θ u) (hA : Rapid A)
    (ht : t ∈ Icc 0 T) (hp : 0 < t) {x : Point}
    (hmax : ∀ r ∈ Icc 0 T, ∀ z : Point,
      exp (-K*r) * |θ r z - A z| - b*r ≤ exp (-K*t) * |θ t x - A x| - b*t) :
    b ≤ exp (-K*t) * (|fderiv ℝ A x (u t x)| - K * |θ t x - A x|) := by
  obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * (θ t x - A x) = |θ t x - A x| := by
    rcases le_total 0 (θ t x - A x) with ha | ha
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg ha]⟩
    · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_nonpos ha]⟩
  have hs (a : ℝ) : σ * a ≤ |a| := by
    apply (le_abs_self _).trans
    rw [abs_mul, hσ, one_mul]
  have hx : IsMaxOn (fun z => σ * (θ t z - A z)) univ x := by
    intro z _
    change σ * (θ t z - A z) ≤ σ * (θ t x - A x)
    rw [hσx]
    exact (hs _).trans (le_of_mul_le_mul_left ((sub_le_sub_iff_right _).mp (hmax t ht z))
      (exp_pos _))
  obtain ⟨hc, _, hdt⟩ := h.2.2.2.2.2 t ht
  have he := (hx.isLocalMax univ_mem).hasFDerivAt_eq_zero
    ((((hc.differentiable (by simp)) x).hasFDerivAt.fun_sub
      ((hA.1.differentiable (by simp)) x).hasFDerivAt).const_mul σ)
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hg : fderiv ℝ (θ t) x = fderiv ℝ A x :=
    sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hσ0)
  have htmp : IsMaxOn (fun r => exp (-K*r) * (σ * (θ r x - A x)) - b*r) (Icc 0 T) t := by
    intro r hr
    change exp (-K*r) * (σ * (θ r x - A x)) - b*r ≤ exp (-K*t) * (σ * (θ t x - A x)) - b*t
    rw [hσx]
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (hs _) (exp_pos _).le) _).trans
      (hmax r hr x)
  have hD : HasDerivWithinAt (fun r => θ r x - A x)
      (-(fderiv ℝ A x (u t x))) (Icc 0 T) t := by
    simpa only [hg, sub_zero] using (hdt x).fun_sub (hasDerivWithinAt_const t (Icc 0 T) (A x))
  have hw : HasDerivWithinAt (fun r => exp (-K * r))
      (exp (-K * t) * -K) (Icc 0 T) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-K)).exp.hasDerivWithinAt
  have hh : HasDerivWithinAt (fun r => b*r) b (Icc 0 T) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul b).hasDerivWithinAt
  have hnonneg := left_test ht hp htmp ((hw.fun_mul (hD.const_mul σ)).fun_sub hh)
  rw [hσx, mul_assoc, ← mul_add] at hnonneg
  refine (sub_nonneg.mp hnonneg).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  have hh' := hs (-(fderiv ℝ A x (u t x)))
  rw [abs_neg] at hh'
  linarith
/-- A support-independent comparison. Only the stationary profile's gradient
enters the exponential. Neither the evolved nor the initial gradient is required. -/
theorem comparison_estimate {a : ℝ} (hk : 0 < K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : Rapid A) (hslope : slope A ≤ K)
    (hres : ∀ x, |fderiv ℝ A x (vel A x)| ≤ b)
    (h0 : ∀ x, |f x - A x| ≤ a) (h : Closed single f T θ u)
    (ht : t ∈ Icc 0 T) (x : Point) :
    |θ t x - A x| ≤ exp (K * (4 * √π) * t) * (a + b*t) := by
  let D := K * (4 * √π)
  have hD : 0 < D := by unfold D; positivity
  have htend : Tendsto (fun r : ℝ => exp (D*t) * (a + r*t)) (𝓝[>] b)
      (𝓝 (exp (D*t) * (a + b*t))) :=
    (show Continuous (fun r : ℝ => exp (D*t) * (a + r*t)) by fun_prop).continuousWithinAt
  apply ge_of_tendsto htend
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc' : b < c := hc
  have hres : ∀ x, |fderiv ℝ A x (vel A x)| ≤ c := fun z => (hres z).trans hc'.le
  have hb : 0 < c := hb.trans_lt hc'
  clear hc hc'
  by_contra! hlt
  have hbad : a < exp (-D*t) * |θ t x - A x| - c*t := by
    rw [lt_sub_iff_add_lt, neg_mul, exp_neg, lt_inv_mul_iff₀ (exp_pos _)]
    exact hlt
  obtain ⟨s, hs, y, hmax⟩ := attained h hA hD.le hb.le ht (x := x) (ha.trans_lt hbad)
  have hy := hbad.trans_le (hmax t ht x)
  have hs0 : 0 < s := by
    refine hs.1.lt_of_ne ?_
    intro he
    rw [← he, mul_zero, mul_zero, exp_zero, one_mul, sub_zero, h.2.1] at hy
    exact hy.not_ge (h0 y)
  have herr (z : Point) : |θ s z - A z| ≤ |θ s y - A y| :=
    le_of_mul_le_mul_left ((sub_le_sub_iff_right _).mp (hmax s hs z)) (exp_pos _)
  have hvA : Velocity single A (vel A) := by
    obtain ⟨v, hv, _⟩ := hA.moments.existsUnique_velocity hA.integrable
    rw [show vel A = v from funext fun z => (hv.single_kernel hA z).symm]
    exact hv
  have hd := (h.2.2.2.2.2 s hs).2.1.single_difference hvA (h.rapid_at hs) hA
    (abs_nonneg _) herr y
  let l := fderiv ℝ A y
  have hgrad : ‖l‖ ≤ K := (hA.le_slope y).trans hslope
  have hbound : |l (u s y)| ≤ D * |θ s y - A y| + c := by
    calc
      _ = |l (u s y - vel A y) + l (vel A y)| := by rw [map_sub, sub_add_cancel]
      _ ≤ |l (u s y - vel A y)| + |l (vel A y)| := abs_add_le _ _
      _ ≤ D * |θ s y - A y| + c := by
        apply add_le_add _ (hres y)
        rw [← Real.norm_eq_abs]
        exact (l.le_opNorm _).trans
          ((mul_le_mul hgrad hd (norm_nonneg _) hk.le).trans_eq (mul_assoc _ _ _).symm)
  have htest := max_test h hA hs hs0 (x := y) hmax
  have hbr : |fderiv ℝ A y (u s y)| - D * |θ s y - A y| ≤ c :=
    sub_le_iff_le_add'.mpr hbound
  have hlt' : exp (-D*s) < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hD) hs0)
  exact (mul_lt_of_lt_one_left hb hlt').not_ge
    (htest.trans (mul_le_mul_of_nonneg_left hbr (exp_pos _).le))

/-- One tolerance suffices uniformly for all compact profiles with the given
gradient bound, for all allowed perturbations and all lifespans up to `S`. -/
theorem comparison (S K ε : ℝ) (hs : 0 < S) (hk : 1 ≤ K) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A f : Field} {θ : History} {u : ℝ → Point → Point} {T : ℝ},
       Flat A K δ → Datum f → (∀ x, |f x - A x| ≤ δ) → Closed single f T θ u →
       T ≤ S → ∀ t ∈ Icc 0 T, ∀ x, |θ t x - A x| ≤ ε := by
  let D := K * (4 * √π)
  have hk' := zero_lt_one.trans_le hk
  have hD : 0 < D := by unfold D; positivity
  let δ := ε / (exp (D*S) * (1+S))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hδ, ?_⟩
  intro A f θ u T hA _ h0 h hT t ht x
  have hts := ht.2.trans hT
  refine (comparison_estimate hk' hδ.le hδ.le hA.1.1 hA.2.1 hA.2.2 h0 h ht x).trans ?_
  calc
    _ ≤ exp (D*S) * (δ + δ*S) :=
      mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hts hD.le))
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hts hδ.le))
        (add_nonneg hδ.le (mul_nonneg hδ.le ht.1)) (exp_pos _).le
    _ = ε := by
      rw [show δ + δ*S = (1+S)*δ by ring, ← mul_assoc]
      exact mul_div_cancel₀ ε (by positivity : exp (D*S)*(1+S) ≠ 0)


end LogEuler.Plane.Steady
