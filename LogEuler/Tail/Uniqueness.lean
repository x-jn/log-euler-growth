/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Tail.Core
public import LogEuler.Gradient
public import LogEuler.Local.Kernel
public import LogEuler.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Picard.Tail

variable {m : ℝ → ℝ} {K : Kernel} {M A B T t : ℝ} {f g : Field}
  {θ η : History} {u v : ℝ → Point → Point}

/-! ### Velocity control with a decaying scalar -/

private def W (x : Point) : ℝ := (1 + ‖x‖) ^ 4

private theorem W_pos (x : Point) : 0 < W x := by unfold W; positivity

private theorem W_cont : Continuous W := by unfold W; fun_prop

private theorem kernel_integral (hk : KernelBound K M)
    (hc : Continuous f) (ha : 0 ≤ A) (hb : ∀ y, W y * |f y| ≤ A) (x : Point) :
    Integrable (fun z => f (x - z) • K z) ∧
      ‖∫ z, f (x - z) • K z‖ ≤ M * A := by
  have hm : AEStronglyMeasurable (fun z => f (x - z) • K z) volume :=
    (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hk.1
  have hi := (hk.centered x).1.const_mul A
  have he : ∀ᵐ z ∂volume, ‖f (x - z) • K z‖ ≤ A * (weight (x - z) * ‖K z‖) := by
    filter_upwards with z
    rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [weight_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hb _
  refine ⟨Integrable.mono' hi hm he, (norm_integral_le_of_norm_le hi he).trans ?_⟩
  rw [integral_const_mul, mul_comm A]
  exact mul_le_mul_of_nonneg_right (hk.centered x).2 ha

private theorem rapid_integrable (hk : KernelBound K M) (hf : Rapid f) (x : Point) :
    Integrable (fun z => f (x - z) • K z) := by
  obtain ⟨C, hc⟩ := hf.2 4 0
  refine (kernel_integral hk hf.1.continuous (le_max_left (0 : ℝ) C) ?_ x).1
  intro y
  apply le_trans _ (le_max_right _ _)
  simpa only [W, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hc y

private theorem velocity_difference (hk : KernelBound K M) (hr : Represents K m)
    {a b : Point → Point} (hf : Rapid f) (hg : Rapid g)
    (hf' : Velocity m f a) (hg' : Velocity m g b)
    (ha : 0 ≤ A) (hb : ∀ y, W y * |f y - g y| ≤ A) (x : Point) :
    ‖a x - b x‖ ≤ M * A := by
  rw [hf'.by_kernel hf hr, hg'.by_kernel hg hr,
    ← integral_sub (rapid_integrable hk hf x) (rapid_integrable hk hg x)]
  simp_rw [← sub_smul]
  exact (kernel_integral hk (hf.1.continuous.sub hg.1.continuous) ha hb x).2

/-! ### One-sided tests for an attained weighted maximum -/

/-- The time test uses only the left-hand variation, also at the final time. -/
private theorem past_max {w : ℝ → ℝ} {d : ℝ} (ht : t ∈ Icc 0 T) (hp : 0 < t)
    (hm : IsMaxOn w (Icc 0 T) t) (hd : HasDerivWithinAt w d (Icc 0 T) t) : 0 ≤ d := by
  have hc := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc (𝕜 := ℝ) 0 T).segment_subset ht (show (0 : ℝ) ∈ Icc 0 T from
      ⟨le_rfl, ht.1.trans ht.2⟩))
  have hn : (0 - t) * d ≤ 0 :=
    hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt hc
  exact (mul_nonpos_iff.mp hn).resolve_left (fun h => (sub_neg.mpr hp).not_ge h.1) |>.2

private theorem right_max {w : ℝ → ℝ} {d : ℝ}
    (hm : IsMaxOn w (Ici 0) 0) (hd : HasDerivAt w d 0) : d ≤ 0 := by
  have hc := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Ici (𝕜 := ℝ) 0).segment_subset (show (0 : ℝ) ∈ Ici 0 from le_rfl)
      (show (1 : ℝ) ∈ Ici 0 from zero_le_one))
  have hn : (1 - 0) * d ≤ 0 :=
    hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasDerivWithinAt.hasFDerivWithinAt hc
  simpa using hn

/-- Submultiplicativity controls a displacement without differentiating
the maximum norm at a corner. -/
private theorem shift_bound {x : Point} (h : ∀ y, W y * |f y| ≤ W x * |f x|) (y : Point) :
    |f y| ≤ (1 + ‖x - y‖) ^ 4 * |f x| := by
  have hp : 1 + ‖x‖ ≤ (1 + ‖y‖) * (1 + ‖x - y‖) := by
    linarith [norm_le_norm_sub_add x y, mul_nonneg (norm_nonneg y) (norm_nonneg (x - y))]
  apply le_of_mul_le_mul_left _ (W_pos y)
  apply (h y).trans
  unfold W
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp _) (abs_nonneg _)

/-- At the extremizer a linear displacement can be tested against a scalar
polynomial barrier. Neither the weight nor the absolute value is differentiated. -/
private theorem space_test {x b : Point} {D : Point →L[ℝ] ℝ} {σ : ℝ}
    (hσ : ∀ a : ℝ, σ * a ≤ |a|) (he : σ * f x = |f x|)
    (hd : HasFDerivAt f D x) (hm : ∀ y, W y * |f y| ≤ W x * |f x|) :
    σ * D b ≤ 4 * ‖b‖ * |f x| := by
  let γ := fun r : ℝ => x + r • b
  have h0 : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ b 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add x
  have hφ : HasDerivAt (fun r : ℝ => (1 + r * ‖b‖) ^ 4) (4 * ‖b‖) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const ‖b‖).const_add 1).fun_pow 4
  have hfg : HasDerivAt (fun r => f (γ r)) (D b) 0 :=
    (show HasFDerivAt f D (γ 0) by rwa [h0]).comp_hasDerivAt 0 hγ
  apply sub_nonpos.mp
  refine right_max ?_ ((hfg.const_mul σ).fun_sub (hφ.mul_const |f x|))
  intro r hr
  change σ * f (γ r) - (1 + r * ‖b‖) ^ 4 * |f x| ≤
    σ * f (γ 0) - (1 + 0 * ‖b‖) ^ 4 * |f x|
  rw [h0, he, zero_mul, add_zero, one_pow, one_mul, sub_self, sub_nonpos]
  have hshift : ‖x - γ r‖ = r * ‖b‖ := by
    simp [γ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ r from hr)]
  exact (hσ _).trans ((shift_bound hm (γ r)).trans_eq (by rw [hshift]))

private theorem weighted_max (hθ : Closed m f T θ u) (hη : Closed m g T η v)
    {k : ℝ} (hk : 0 ≤ k) (ht : t ∈ Icc 0 T) {x : Point}
    (hp : 0 < Real.exp (-k * t) * (W x * |θ t x - η t x|)) :
    ∃ s ∈ Icc 0 T, ∃ y : Point, ∀ r ∈ Icc 0 T, ∀ z : Point,
      Real.exp (-k * r) * (W z * |θ r z - η r z|) ≤
        Real.exp (-k * s) * (W y * |θ s y - η s y|) := by
  let w : Space → ℝ := fun p =>
    Real.exp (-k * p.1) * (W p.2 * |θ p.1 p.2 - η p.1 p.2|)
  have hw : ContinuousOn w (Icc 0 T ×ˢ (univ : Set Point)) :=
    (continuousOn_const.mul continuous_fst.continuousOn).rexp.mul
      ((W_cont.comp continuous_snd).continuousOn.mul
        (hθ.2.2.1.continuousOn.sub hη.2.2.1.continuousOn).abs)
  obtain ⟨C, hc⟩ := hθ.2.2.2.2.1 5 0
  obtain ⟨D, hd⟩ := hη.2.2.2.2.1 5 0
  have hb (r : ℝ) (hr : r ∈ Icc 0 T) (z : Point) :
      ‖z‖ * w (r, z) ≤ C + D := by
    have he : Real.exp (-k * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hr.1)
    have hp' := mul_nonneg (W_pos z).le (abs_nonneg (θ r z - η r z))
    have hs : w (r, z) ≤ W z * (|θ r z| + |η r z|) :=
      (mul_le_of_le_one_left hp' he).trans
        (mul_le_mul_of_nonneg_left (abs_sub _ _) (W_pos z).le)
    have hj := add_le_add (hc r hr z) (hd r hr z)
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, ← mul_add, pow_succ, mul_comm _ (1 + ‖z‖), mul_assoc] at hj
    exact (mul_le_mul (le_add_of_nonneg_left zero_le_one) hs
      (mul_nonneg (Real.exp_pos _).le hp') (by positivity)).trans hj
  let R := max ‖x‖ ((C + D) / w (t, x))
  have hx : (t, x) ∈ Icc 0 T ×ˢ Metric.closedBall (0 : Point) R :=
    ⟨ht, mem_closedBall_zero_iff.mpr (le_max_left _ _)⟩
  obtain ⟨⟨s, y⟩, hsy, hmax⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_isMaxOn ⟨_, hx⟩
      (hw.mono (prod_mono (fun _ h => h) (subset_univ _)))
  refine ⟨s, hsy.1, y, fun r hr z => ?_⟩
  change w (r, z) ≤ w (s, y)
  by_cases hz : ‖z‖ ≤ R
  · exact hmax (a := (r, z)) ⟨hr, mem_closedBall_zero_iff.mpr hz⟩
  · have hgt : R < ‖z‖ := lt_of_not_ge hz
    have hz' : 0 < ‖z‖ := lt_of_le_of_lt ((norm_nonneg x).trans (le_max_left _ _)) hgt
    have hbig := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hgt)
    apply le_trans _ (hmax hx)
    apply le_of_mul_le_mul_left _ hz'
    exact (hb r hr z).trans hbig.le

private theorem weighted_slope (hθ : Closed m f T θ u) (hη : Closed m g T η v)
    (ht : t ∈ Icc 0 T) (hp : 0 < t) {x : Point} {k : ℝ}
    (hmax : ∀ r ∈ Icc 0 T, ∀ z : Point, Real.exp (-k * r) * (W z * |θ r z - η r z|) ≤
      Real.exp (-k * t) * (W x * |θ t x - η t x|)) :
    k * |θ t x - η t x| ≤ ‖fderiv ℝ (θ t) x‖ * ‖u t x - v t x‖ +
      4 * ‖v t x‖ * |θ t x - η t x| := by
  obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * (θ t x - η t x) = |θ t x - η t x| := by
    rcases le_total 0 (θ t x - η t x) with ha | ha
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg ha]⟩
    · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_nonpos ha]⟩
  have hs (a : ℝ) : σ * a ≤ |a| := by
    apply (le_abs_self _).trans
    rw [abs_mul, hσ, one_mul]
  obtain ⟨hc, _, hdt⟩ := hθ.2.2.2.2.2 t ht
  obtain ⟨hd, _, hds⟩ := hη.2.2.2.2.2 t ht
  have hx := space_test (b := -v t x) hs hσx
    (((hc.differentiable (by simp)) x).hasFDerivAt.fun_sub
      ((hd.differentiable (by simp)) x).hasFDerivAt)
    (fun z => le_of_mul_le_mul_left (hmax t ht z) (Real.exp_pos _))
  change σ * (fderiv ℝ (θ t) x (-v t x) - fderiv ℝ (η t) x (-v t x)) ≤ _ at hx
  rw [norm_neg, map_neg, map_neg] at hx
  have htmp : IsMaxOn (fun r => Real.exp (-k * r) * (σ * (θ r x - η r x))) (Icc 0 T) t := by
    intro r hr
    change Real.exp (-k * r) * (σ * (θ r x - η r x)) ≤
      Real.exp (-k * t) * (σ * (θ t x - η t x))
    rw [hσx]
    apply (mul_le_mul_of_nonneg_left (hs _) (Real.exp_pos _).le).trans
    apply le_of_mul_le_mul_left _ (W_pos x)
    rw [mul_left_comm (W x), mul_left_comm (W x)]
    exact hmax r hr x
  have hw : HasDerivWithinAt (fun r => Real.exp (-k * r))
      (Real.exp (-k * t) * -k) (Icc 0 T) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-k)).exp.hasDerivWithinAt
  have hnonneg := past_max ht hp htmp
    (hw.fun_mul (((hdt x).fun_sub (hds x)).const_mul σ))
  rw [hσx, mul_assoc, ← mul_add] at hnonneg
  have htime := nonneg_of_mul_nonneg_right hnonneg (Real.exp_pos _)
  have hu : σ * fderiv ℝ (θ t) x (v t x - u t x) ≤
      ‖fderiv ℝ (θ t) x‖ * ‖u t x - v t x‖ := by
    apply (hs _).trans
    rw [norm_sub_rev, ← Real.norm_eq_abs]
    exact ContinuousLinearMap.le_opNorm _ _
  rw [map_sub] at hu
  linarith

private theorem contact_rate (hk : KernelBound K M) (hM : 1 ≤ M) (hr : Represents K m)
    (hθ : Closed m f T θ u) (hη : Closed m g T η v)
    (ha : 0 ≤ A) (hA : ∀ r ∈ Icc 0 T, ∀ y, W y * |η r y| ≤ A)
    (hB : ∀ r ∈ Icc 0 T, ∀ y, W y * ‖fderiv ℝ (θ r) y‖ ≤ B)
    (ht : t ∈ Icc 0 T) (hp : 0 < t) {x : Point} {k : ℝ}
    (hpos : 0 < |θ t x - η t x|)
    (hmax : ∀ r ∈ Icc 0 T, ∀ z : Point, Real.exp (-k * r) * (W z * |θ r z - η r z|) ≤
      Real.exp (-k * t) * (W x * |θ t x - η t x|)) :
    k ≤ M * (B + 4 * A) := by
  have hm := zero_lt_one.trans_le hM
  have hδ := velocity_difference hk hr (hθ.rapid_at ht) (hη.rapid_at ht)
    (hθ.2.2.2.2.2 t ht).2.1 (hη.2.2.2.2.2 t ht).2.1
    (mul_nonneg (W_pos x).le hpos.le)
    (fun z => le_of_mul_le_mul_left (hmax t ht z) (Real.exp_pos _)) x
  have hv : ‖v t x‖ ≤ M * A := by
    rw [((hη.2.2.2.2.2 t ht).2.1).by_kernel (hη.rapid_at ht) hr]
    exact (kernel_integral hk (hη.rapid_at ht).1.continuous ha (hA t ht) x).2
  have hd : ‖fderiv ℝ (θ t) x‖ * ‖u t x - v t x‖ ≤ B * (M * |θ t x - η t x|) := by
    apply (mul_le_mul_of_nonneg_left hδ (norm_nonneg _)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (hB t ht x) (mul_nonneg hm.le hpos.le))
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_right _ hpos
  apply (weighted_slope hθ hη ht hp hmax).trans
  apply (add_le_add hd (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 4)) hpos.le)).trans
  exact le_of_eq (by ring)

/-- A weighted estimate for two solutions on a common closed time interval.
The exponent depends on a weighted scalar norm for the second solution and
a weighted gradient norm for the first. The kernel enters only through the
bound at radius one. -/
theorem stability_of_kernel (hk : KernelBound K M) (hM : 1 ≤ M) (hr : Represents K m)
    (hθ : Closed m f T θ u) (hη : Closed m g T η v)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hA : ∀ r ∈ Icc 0 T, ∀ y, (1 + ‖y‖) ^ 4 * |η r y| ≤ A)
    (hB : ∀ r ∈ Icc 0 T, ∀ y, (1 + ‖y‖) ^ 4 * ‖fderiv ℝ (θ r) y‖ ≤ B)
    {C : ℝ} (hc : 0 ≤ C) (hC : ∀ y, (1 + ‖y‖) ^ 4 * |f y - g y| ≤ C)
    (ht : t ∈ Icc 0 T) (x : Point) :
    (1 + ‖x‖) ^ 4 * |θ t x - η t x| ≤ Real.exp (M * (B + 4 * A) * t) * C := by
  suffices h : ∀ k : ℝ, M * (B + 4 * A) < k →
      W x * |θ t x - η t x| ≤ Real.exp (k * t) * C by
    have hcont : Continuous (fun k : ℝ => Real.exp (k * t) * C) :=
      (continuous_id.mul continuous_const).rexp.mul continuous_const
    have htend := (hcont.continuousAt (x := M * (B + 4 * A))).continuousWithinAt
      (s := Ioi (M * (B + 4 * A)))
    exact ge_of_tendsto htend.tendsto
      ((show ∀ᶠ k in 𝓝[>] (M * (B + 4 * A)), M * (B + 4 * A) < k from self_mem_nhdsWithin).mono h)
  intro k hK
  by_contra! hlt
  have hm := zero_lt_one.trans_le hM
  have hpos : 0 ≤ k := (show 0 ≤ M * (B + 4 * A) by positivity).trans hK.le
  have hbad : C < Real.exp (-k * t) * (W x * |θ t x - η t x|) := by
    rw [neg_mul, Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _)]
    exact hlt
  obtain ⟨s, hs, y, hmax⟩ := weighted_max hθ hη hpos ht (hc.trans_lt hbad)
  have he := hbad.trans_le (hmax t ht x)
  have hs0 : 0 < s := by
    refine hs.1.lt_of_ne ?_
    intro he'
    rw [← he', mul_zero, Real.exp_zero, one_mul, hθ.2.1, hη.2.1] at he
    exact he.not_ge (hC y)
  have hp := pos_of_mul_pos_right (pos_of_mul_pos_right (hc.trans_lt he) (Real.exp_pos _).le)
    (W_pos y).le
  exact hK.not_ge (contact_rate hk hM hr hθ hη ha hA hB hs hs0 hp hmax)

/-- Uniqueness for the original Fourier problem with a kernel whose
convolution against the fixed fourth-order decay weight is uniformly bounded. -/
theorem unique_of_kernel {m : ℝ → ℝ} {K : Kernel} {M : ℝ}
    (hk : KernelBound K M) (hM : 1 ≤ M) (hr : Represents K m) : Unique m := by
  intro f T θ u η v hθ hη t ht
  obtain ⟨A, hA⟩ := hη.2.2.2.2.1 4 0
  obtain ⟨B, hB⟩ := hθ.2.2.2.2.1 4 1
  have hA' : ∀ r ∈ Icc 0 T, ∀ y, (1 + ‖y‖) ^ 4 * |η r y| ≤ max 0 A := by
    intro r h y
    apply le_trans _ (le_max_right _ _)
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hA r h y
  have hB' : ∀ r ∈ Icc 0 T, ∀ y, (1 + ‖y‖) ^ 4 * ‖fderiv ℝ (θ r) y‖ ≤ max 0 B := by
    intro r h y
    apply le_trans _ (le_max_right _ _)
    simpa only [norm_iteratedFDeriv_one] using hB r h y
  have hfield : θ t = η t := by
    funext x
    have he := stability_of_kernel hk hM hr hθ hη (le_max_left _ A) (le_max_left _ B)
      hA' hB' (C := 0) le_rfl (by simp) ht x
    rw [mul_zero] at he
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right he (W_pos x)))
  refine ⟨hfield, ?_⟩
  funext x
  rw [((hθ.2.2.2.2.2 t ht).2.1.2.2 x).2, ((hη.2.2.2.2.2 t ht).2.1.2.2 x).2, hfield]

end LogEuler.Plane.Picard.Tail
