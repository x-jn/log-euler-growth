/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transport
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace LogEuler.Plane

/-- A uniform difference estimate for the exact Fourier velocity on rapidly
decreasing data. This is a property of the multiplier and has no time variable. -/
def VelocityBound (m : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {f g : Field} {u v : Point → Point},
    Rapid f → Rapid g → Velocity m f u → Velocity m g v →
    ∀ A : ℝ, 0 ≤ A → (∀ x, |f x - g x| ≤ A) → ∀ x, ‖u x - v x‖ ≤ C * A

variable {m : ℝ → ℝ} {f g : Field} {T t : ℝ} {θ η : History}
  {u v : ℝ → Point → Point}

theorem Closed.rapid_at (h : Closed m f T θ u) (ht : t ∈ Icc 0 T) : Rapid (θ t) := by
  refine ⟨(h.2.2.2.2.2 t ht).1, fun a b => ?_⟩
  obtain ⟨C, hC⟩ := h.2.2.2.2.1 a b
  exact ⟨C, hC t ht⟩

/-- A maximum at a positive time, including the final endpoint, has
a nonnegative left derivative. -/
private theorem past_max {w : ℝ → ℝ} {d : ℝ} (ht : t ∈ Icc 0 T) (hp : 0 < t)
    (hm : IsMaxOn w (Icc 0 T) t) (hd : HasDerivWithinAt w d (Icc 0 T) t) : 0 ≤ d := by
  have hc := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc (𝕜 := ℝ) 0 T).segment_subset ht (show (0 : ℝ) ∈ Icc 0 T from
      ⟨le_rfl, ht.1.trans ht.2⟩))
  have hn : (0 - t) * d ≤ 0 :=
    hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt hc
  exact (mul_nonpos_iff.mp hn).resolve_left (fun h => (sub_neg.mpr hp).not_ge h.1) |>.2

/-- A positive value of the weighted scalar difference is dominated by an
attained maximum. Uniform decay on the whole slab is used here. -/
private theorem weighted_max (hθ : Closed m f T θ u) (hη : Closed m g T η v)
    {K : ℝ} (hK : 0 ≤ K) (ht : t ∈ Icc 0 T) {x : Point}
    (hp : 0 < Real.exp (-K * t) * |θ t x - η t x|) :
    ∃ s ∈ Icc 0 T, ∃ y : Point, ∀ r ∈ Icc 0 T, ∀ z : Point,
      Real.exp (-K * r) * |θ r z - η r z| ≤ Real.exp (-K * s) * |θ s y - η s y| := by
  let w : ℝ × Point → ℝ := fun p =>
    Real.exp (-K * p.1) * |θ p.1 p.2 - η p.1 p.2|
  have hw : ContinuousOn w (Icc 0 T ×ˢ (univ : Set Point)) :=
    (continuousOn_const.mul continuous_fst.continuousOn).rexp.mul
      (hθ.2.2.1.continuousOn.sub hη.2.2.1.continuousOn).abs
  obtain ⟨C, hc⟩ := hθ.2.2.2.2.1 1 0
  obtain ⟨D, hd⟩ := hη.2.2.2.2.1 1 0
  have hb (r : ℝ) (hr : r ∈ Icc 0 T) (z : Point) :
      ‖z‖ * w (r, z) ≤ C + D := by
    have he : Real.exp (-K * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) hr.1)
    have hs : w (r, z) ≤ |θ r z| + |η r z| :=
      (mul_le_of_le_one_left (abs_nonneg _) he).trans (abs_sub _ _)
    have hj := add_le_add (hc r hr z) (hd r hr z)
    rw [pow_one, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, ← mul_add] at hj
    exact (mul_le_mul (le_add_of_nonneg_left zero_le_one) hs
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (by positivity)).trans hj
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

/-- Spatial and temporal first-order conditions at a maximum of the
exponentially weighted absolute difference. A single choice of sign works
for both tests, without differentiating the absolute value. -/
private theorem max_slope (hθ : Closed m f T θ u) (hη : Closed m g T η v)
    (ht : t ∈ Icc 0 T) (hp : 0 < t) {x : Point} {K : ℝ}
    (hmax : ∀ r ∈ Icc 0 T, ∀ z : Point,
      Real.exp (-K * r) * |θ r z - η r z| ≤ Real.exp (-K * t) * |θ t x - η t x|) :
    K * |θ t x - η t x| ≤ ‖fderiv ℝ (θ t) x‖ * ‖u t x - v t x‖ := by
  obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * (θ t x - η t x) = |θ t x - η t x| := by
    rcases le_total 0 (θ t x - η t x) with ha | ha
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg ha]⟩
    · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_nonpos ha]⟩
  have hs (a : ℝ) : σ * a ≤ |a| := by
    apply (le_abs_self _).trans
    rw [abs_mul, hσ, one_mul]
  have hx : IsMaxOn (fun z => σ * (θ t z - η t z)) univ x := by
    intro z _
    change σ * (θ t z - η t z) ≤ σ * (θ t x - η t x)
    rw [hσx]
    exact (hs _).trans (le_of_mul_le_mul_left (hmax t ht z) (Real.exp_pos _))
  obtain ⟨hc, _, hdt⟩ := hθ.2.2.2.2.2 t ht
  obtain ⟨hd, _, hds⟩ := hη.2.2.2.2.2 t ht
  have he := (hx.isLocalMax univ_mem).hasFDerivAt_eq_zero
    ((((hc.differentiable (by simp)) x).hasFDerivAt.fun_sub
      ((hd.differentiable (by simp)) x).hasFDerivAt).const_mul σ)
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hg : fderiv ℝ (θ t) x = fderiv ℝ (η t) x :=
    sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hσ0)
  have htmp : IsMaxOn (fun r => Real.exp (-K * r) * (σ * (θ r x - η r x))) (Icc 0 T) t := by
    intro r hr
    change Real.exp (-K * r) * (σ * (θ r x - η r x)) ≤
      Real.exp (-K * t) * (σ * (θ t x - η t x))
    rw [hσx]
    exact (mul_le_mul_of_nonneg_left (hs _) (Real.exp_pos _).le).trans (hmax r hr x)
  let d := fderiv ℝ (θ t) x (v t x - u t x)
  have hD : HasDerivWithinAt (fun r => θ r x - η r x) d (Icc 0 T) t := by
    have h := (hdt x).fun_sub (hds x)
    rw [← hg, neg_sub_neg] at h
    simpa only [d, map_sub] using h
  have hw : HasDerivWithinAt (fun r => Real.exp (-K * r))
      (Real.exp (-K * t) * -K) (Icc 0 T) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-K)).exp.hasDerivWithinAt
  have hnonneg := past_max ht hp htmp (hw.fun_mul (hD.const_mul σ))
  rw [hσx, mul_assoc, ← mul_add] at hnonneg
  have hk : K * |θ t x - η t x| ≤ σ * d := by
    have hq := nonneg_of_mul_nonneg_right hnonneg (Real.exp_pos _)
    rw [neg_mul, add_comm, ← sub_eq_add_neg] at hq
    exact sub_nonneg.mp hq
  apply hk.trans
  apply (hs d).trans
  rw [norm_sub_rev, ← Real.norm_eq_abs]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Supremum-norm stability on a common slab, with the gradient of only the
first scalar in the exponent. The same constant works for every slab. -/
theorem stability_of_velocityBound (hm : VelocityBound m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g : Field} {T : ℝ} {θ η : History} {u v : ℝ → Point → Point},
      Closed m f T θ u → Closed m g T η v →
      ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → (∀ x, |f x - g x| ≤ A) →
      (∀ r ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (θ r) y‖ ≤ B) →
      ∀ t ∈ Icc 0 T, ∀ x, |θ t x - η t x| ≤ Real.exp (C * B * t) * A := by
  obtain ⟨C, hC, hv⟩ := hm
  refine ⟨C, hC, ?_⟩
  intro f g T θ η u v hθ hη A B ha hb hA hB t ht x
  suffices h : ∀ K : ℝ, C * B < K → |θ t x - η t x| ≤ Real.exp (K * t) * A by
    have hc : Continuous (fun K : ℝ => Real.exp (K * t) * A) :=
      (continuous_id.mul continuous_const).rexp.mul continuous_const
    have htend := (hc.continuousAt (x := C * B)).continuousWithinAt (s := Ioi (C * B))
    exact ge_of_tendsto htend.tendsto
      ((show ∀ᶠ K in 𝓝[>] (C * B), C * B < K from self_mem_nhdsWithin).mono h)
  intro K hK
  by_contra! hlt
  have hpos : 0 ≤ K := (mul_nonneg hC.le hb).trans hK.le
  have hbad : A < Real.exp (-K * t) * |θ t x - η t x| := by
    rw [neg_mul, Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _)]
    exact hlt
  obtain ⟨s, hs, y, hmax⟩ := weighted_max hθ hη hpos ht (ha.trans_lt hbad)
  have hk := hbad.trans_le (hmax t ht x)
  have hs0 : 0 < s := by
    refine hs.1.lt_of_ne ?_
    intro he
    rw [← he, mul_zero, Real.exp_zero, one_mul, hθ.2.1, hη.2.1] at hk
    exact hk.not_ge (hA y)
  have hg : 0 < |θ s y - η s y| :=
    pos_of_mul_pos_right (ha.trans_lt hk) (Real.exp_pos _).le
  have hu := hv (hθ.rapid_at hs) (hη.rapid_at hs)
    (hθ.2.2.2.2.2 s hs).2.1 (hη.2.2.2.2.2 s hs).2.1
    |θ s y - η s y| hg.le
    (fun z => le_of_mul_le_mul_left (hmax s hs z) (Real.exp_pos _)) y
  have he := (max_slope hθ hη hs hs0 hmax).trans
    (mul_le_mul (hB s hs y) hu (norm_nonneg _) hb)
  rw [← mul_assoc, mul_comm B C] at he
  exact hK.not_ge (le_of_mul_le_mul_right he hg)

/-- A bounded Fourier velocity operator gives uniqueness for the stated
plane problem, for all positive times on which two closed solutions exist. -/
theorem unique_of_velocityBound {m : ℝ → ℝ} (hm : VelocityBound m) : Unique m := by
  intro f T θ u η v hθ hη t ht
  obtain ⟨B, hb, hB⟩ := hθ.gradient_bound
  obtain ⟨_, _, hc⟩ := stability_of_velocityBound hm
  have hfield : θ t = η t := by
    funext x
    have hs := hc hθ hη 0 B le_rfl hb.le (by simp) hB t ht x
    rw [mul_zero, abs_nonpos_iff] at hs
    exact sub_eq_zero.mp hs
  refine ⟨hfield, ?_⟩
  funext x
  rw [((hθ.2.2.2.2.2 t ht).2.1.2.2 x).2, ((hη.2.2.2.2.2 t ht).2.1.2.2 x).2, hfield]

/-- Smooth scalar and velocity histories agree up to the shorter endpoint. -/
theorem Closed.agree_on_overlap {S : ℝ} (hθ : Closed m f T θ u)
    (hη : Closed m f S η v) (hm : VelocityBound m) :
    ∀ r ∈ Icc 0 (min T S), θ r = η r ∧ u r = v r := by
  have hp := lt_min hθ.1 hη.1
  exact unique_of_velocityBound hm f (min T S) θ u η v
    (hθ.restrict hp (min_le_left _ _)) (hη.restrict hp (min_le_right _ _))

end LogEuler.Plane
