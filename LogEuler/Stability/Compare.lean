/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Stability.Core
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Supremum stability with a single reference gradient. A fixed support
radius suffices for the velocity estimate, even if the kernel is not
integrable at infinity. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace LogEuler.Plane

variable {m : ℝ → ℝ} {f g : Field} {T t R : ℝ} {θ η : History}
  {u v : ℝ → Point → Point}

/-- Finite travel of a nonzero level follows from a speed bound. This only
uses trajectories through nonzero values and interior derivatives. -/
theorem Closed.vanish_of_speed (h : Closed m f T θ u) {U : ℝ}
    (h₀ : ∀ x, R < ‖x‖ → f x = 0)
    (hu : ∀ s ∈ Icc 0 T, ∀ x, ‖u s x‖ ≤ U)
    (ht : t ∈ Icc 0 T) (x : Point) (hx : R + U * t < ‖x‖) : θ t x = 0 := by
  by_contra hn
  obtain ⟨X, hX, rfl⟩ := h.characteristic_nonzero ht hn
  have hstart : ‖X 0‖ ≤ R := by
    by_contra! hb
    exact hn ((h.conserved hX ht).trans (h₀ _ hb))
  have hd : ‖X t - X 0‖ ≤ U * t := by
    rcases ht.1.eq_or_lt with he | hp
    · rw [← he, sub_self, norm_zero, mul_zero]
    obtain ⟨l, hl, he⟩ := exists_dual_vector'' ℝ (X t - X 0)
    have he' : l (X t - X 0) = ‖X t - X 0‖ := by simpa using he
    have hc : ContinuousOn (fun r => l (X r)) (Icc 0 t) :=
      l.continuous.comp_continuousOn (hX.1.mono (Icc_subset_Icc_right ht.2))
    have hder (s : ℝ) (hs : s ∈ Ioo 0 t) :
        HasDerivAt (fun r => l (X r)) (l (u s (X s))) s :=
      l.hasFDerivAt.comp_hasDerivAt (l := l) (l' := l) s
        (hX.2 s ⟨hs.1, hs.2.trans_le ht.2⟩)
    obtain ⟨s, hs, heq⟩ := exists_hasDerivAt_eq_slope (fun r => l (X r))
      (fun r => l (u r (X r))) hp hc hder
    have hb : l (u s (X s)) ≤ U :=
      (Real.le_norm_self _).trans ((l.le_of_opNorm_le hl _).trans
        (by simpa using hu s ⟨hs.1.le, hs.2.le.trans ht.2⟩ (X s)))
    have hdiff := (eq_div_iff (sub_ne_zero.mpr hp.ne')).mp heq
    rw [sub_zero] at hdiff
    rw [← he', map_sub, ← hdiff]
    exact mul_le_mul_of_nonneg_right hb ht.1
  exact hx.not_ge (by linarith [norm_sub_norm_le (X t) (X 0)])

namespace SupportComparison

private theorem unit_mass (hf : UnitDatum f) : (∫ z, |f z|) ≤ 16 := by
  let D := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hz (z : Point) (hz : z ∉ D) : |f z| = 0 := by
    apply abs_eq_zero.mpr
    by_contra hn
    exact hz (hf.2.2.1 hn)
  have hi : IntegrableOn (fun z => |f z|) D := hf.1.integrable.abs.integrableOn
  have hc : IntegrableOn (fun _ : Point => (1 : ℝ)) D := integrableOn_const hD.measure_ne_top
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (setIntegral_mono_on hi hc hD.measurableSet (fun z _ => hf.2.2.2.2.2.1 z)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - -2)]
  norm_num

private theorem unit_support (hm : SymbolBound m) {U : ℝ}
    (hu : ∀ {f : Field} {u : Point → Point}, Velocity m f u → Rapid f →
      (∀ z, |f z| ≤ 1) → (∫ z, |f z|) ≤ 16 → ∀ x, ‖u x‖ ≤ U)
    (hf : UnitDatum f) (h : Closed m f T θ u) (ht : t ∈ Icc 0 T)
    (x : Point) (hx : 2 + U * t < ‖x‖) : θ t x = 0 := by
  refine h.vanish_of_speed ?_ ?_ ht x hx
  · intro z hz
    by_contra hn
    obtain ⟨hz₁, hz₂⟩ := hf.2.2.1 hn
    apply hz.not_ge
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_le.mpr hz₁) (abs_le.mpr hz₂)
  · intro s hs
    exact hu (h.2.2.2.2.2 s hs).2.1 (h.rapid_at hs)
      ((h.bound_iff hs zero_le_one).mpr hf.2.2.2.2.2.1)
      ((h.mass_of_symbol hm hs).trans_le (unit_mass hf))

/-- A maximum on the compact cylinder is a global maximum, since the
difference vanishes outside the ball. -/
private theorem on_cylinder (hθ : Closed m f T θ u) (hη : Closed m g T η v)
    (hR : 0 < R) (hz : ∀ s ∈ Icc 0 T, ∀ y, R < ‖y‖ → θ s y = η s y) (K : ℝ) :
    ∃ s ∈ Icc 0 T, ∃ y : Point, ∀ r ∈ Icc 0 T, ∀ z : Point,
      Real.exp (-K * r) * |θ r z - η r z| ≤ Real.exp (-K * s) * |θ s y - η s y| := by
  let w : ℝ × Point → ℝ := fun p => Real.exp (-K * p.1) * |θ p.1 p.2 - η p.1 p.2|
  have hw : ContinuousOn w (Icc 0 T ×ˢ (univ : Set Point)) :=
    (continuousOn_const.mul continuous_fst.continuousOn).rexp.mul
      (hθ.2.2.1.continuousOn.sub hη.2.2.1.continuousOn).abs
  have hp : ((0 : ℝ), (0 : Point)) ∈ Icc 0 T ×ˢ Metric.closedBall (0 : Point) R :=
    ⟨⟨le_rfl, hθ.1.le⟩, mem_closedBall_zero_iff.mpr (by simpa only [norm_zero] using hR.le)⟩
  obtain ⟨⟨s, y⟩, hsy, hmax⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_isMaxOn ⟨_, hp⟩
      (hw.mono (prod_mono (fun _ h => h) (subset_univ _)))
  refine ⟨s, hsy.1, y, fun r hr z => ?_⟩
  rcases le_or_gt ‖z‖ R with h | h
  · exact hmax (a := (r, z)) ⟨hr, mem_closedBall_zero_iff.mpr h⟩
  · rw [hz r hr z h, sub_self, abs_zero, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)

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

end SupportComparison

/-- Exact exponential estimate for any two solutions that agree outside a
fixed ball. Only the derivative of the first scalar enters the exponent. -/
theorem CompactSpeed.compare (hs : CompactSpeed m) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g : Field} {T : ℝ} {θ η : History} {u v : ℝ → Point → Point},
      Closed m f T θ u → Closed m g T η v →
      (∀ s ∈ Icc 0 T, ∀ y, R < ‖y‖ → θ s y = η s y) →
      ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → (∀ x, |f x - g x| ≤ A) →
      (∀ r ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (θ r) y‖ ≤ B) →
      ∀ t ∈ Icc 0 T, ∀ x, |θ t x - η t x| ≤ Real.exp (C * B * t) * A := by
  obtain ⟨C, hC, hv⟩ := hs R hR
  refine ⟨C, hC, ?_⟩
  intro f g T θ η u v hθ hη hz A B ha hb hA hB t ht x
  suffices h : ∀ K : ℝ, C * B < K → |θ t x - η t x| ≤ Real.exp (K * t) * A by
    have hc : Continuous (fun K : ℝ => Real.exp (K * t) * A) :=
      (continuous_id.mul continuous_const).rexp.mul continuous_const
    have htend := (hc.continuousAt (x := C * B)).continuousWithinAt (s := Ioi (C * B))
    exact ge_of_tendsto htend.tendsto
      ((show ∀ᶠ K in 𝓝[>] (C * B), C * B < K from self_mem_nhdsWithin).mono h)
  intro K hK
  by_contra! hlt
  have hbad : A < Real.exp (-K * t) * |θ t x - η t x| := by
    rw [neg_mul, Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _)]
    exact hlt
  obtain ⟨s, hs, y, hmax⟩ := SupportComparison.on_cylinder hθ hη hR hz K
  have hk := hbad.trans_le (hmax t ht x)
  have hs0 : 0 < s := by
    refine hs.1.lt_of_ne ?_
    intro he
    rw [← he, mul_zero, Real.exp_zero, one_mul, hθ.2.1, hη.2.1] at hk
    exact hk.not_ge (hA y)
  have hg : 0 < |θ s y - η s y| :=
    pos_of_mul_pos_right (ha.trans_lt hk) (Real.exp_pos _).le
  have hd := ((hθ.2.2.2.2.2 s hs).2.1).sub (hη.2.2.2.2.2 s hs).2.1
  have hu : ‖u s y - v s y‖ ≤ C * |θ s y - η s y| :=
    hv hd ((hθ.rapid_at hs).sub (hη.rapid_at hs))
      (fun z h => sub_eq_zero.mpr (hz s hs z h)) _ hg
      (fun z => le_of_mul_le_mul_left (hmax s hs z) (Real.exp_pos _)) y
  have he := (SupportComparison.max_slope hθ hη hs hs0 hmax).trans
    (mul_le_mul (hB s hs y) hu (norm_nonneg _) hb)
  rw [← mul_assoc, mul_comm B C] at he
  exact hK.not_ge (le_of_mul_le_mul_right he hg)

/-- The radius for the compact velocity estimate and the reference
gradient bound are fixed before the second datum and its lifespan. -/
theorem uniformComparison_of_speed {m : ℝ → ℝ} (hm : SymbolBound m)
    (hs : CompactSpeed m)
    (hv : ∃ U : ℝ, 0 < U ∧ ∀ {f : Field} {u : Point → Point},
      Velocity m f u → Rapid f → (∀ z, |f z| ≤ 1) → (∫ z, |f z|) ≤ 16 →
      ∀ x, ‖u x‖ ≤ U) : UniformComparison m := by
  intro f T θ u hf hθ
  obtain ⟨U, hU, hu⟩ := hv
  obtain ⟨B, hB, hb⟩ := hθ.gradient_bound
  have hT := hθ.1
  obtain ⟨C, hC, hc⟩ := hs.compare (show 0 < 2 + U * T by positivity)
  refine ⟨Real.exp (C * B * T), Real.exp_pos _, ?_⟩
  intro g S η v hg hη hST a ha hdiff t ht x
  have hsub : Icc (0 : ℝ) S ⊆ Icc 0 T := Icc_subset_Icc_right hST
  have hz (s : ℝ) (hs : s ∈ Icc 0 S) (y : Point) (hy : 2 + U * T < ‖y‖) :
      θ s y = η s y := by
    have hsy : 2 + U * s < ‖y‖ :=
      lt_of_le_of_lt (by linarith [mul_le_mul_of_nonneg_left (hsub hs).2 hU.le]) hy
    rw [SupportComparison.unit_support hm hu hf hθ (hsub hs) y hsy,
        SupportComparison.unit_support hm hu hg hη hs y hsy]
  rw [abs_sub_comm]
  refine (hc (hθ.restrict hη.1 hST) hη hz a B ha.le hB.le
    (fun z => by rw [abs_sub_comm]; exact hdiff z) (fun r hr => hb r (hsub hr)) t ht x).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hsub ht).2 (mul_pos hC hB).le)) ha.le

end LogEuler.Plane
