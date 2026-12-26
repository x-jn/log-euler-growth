/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Precision.Core
public import LogEuler.Zoom.DilationCalculus
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Prescribing the exact slope by inserting a smooth marker near the origin.
The excised reference and the marker have disjoint supports separated by a gap. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace LogEuler.Plane.Precision

open Steady

variable {M r δ ρ : ℝ} {A w : Field}

/-- The quadrant symmetry kills the linear part at the origin. -/
private theorem small_origin (hA : Datum A) {ε : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ s > (0:ℝ), ∀ z : Point, ‖z‖ < s → |A z| ≤ ε * ‖z‖ ∧ |A z| ≤ δ := by
  have ho := hA.2.2.1
  have hd := hA.1.1.differentiable (by simp)
  have he : (fun z : Point => A (-z)) = A := by
    funext z
    change A (-z.1,-z.2) = A z
    rw [(ho z.1 (-z.2)).1, (ho z.1 z.2).2, neg_neg]
  have hz : fderiv ℝ A 0 = 0 := by
    have h := Zoom.deriv_rescale 1 (-1) hd 0
    simp only [one_smul, neg_one_smul, one_mul, neg_zero, he] at h
    apply ContinuousLinearMap.ext
    intro z
    have hh := congrArg (fun T : Point →L[ℝ] ℝ => T z) h
    change fderiv ℝ A 0 z = (-1 : ℝ) * fderiv ℝ A 0 z at hh
    change fderiv ℝ A 0 z = 0
    linarith
  have h0 : A 0 = 0 := ho.vanish (by simp)
  have h := (hd 0).hasFDerivAt
  rw [hz, hasFDerivAt_iff_isLittleO] at h
  have ht : ∀ᶠ z in 𝓝 (0 : Point), |A z| ≤ ε * ‖z‖ := by
    simpa [h0, Real.norm_eq_abs] using h.bound hε
  have hu := hA.1.1.continuous.abs.continuousAt.eventually_lt continuousAt_const
    (show |A 0| < δ by simpa [h0] using hδ)
  obtain ⟨s,hs,hh⟩ := Metric.eventually_nhds_iff.mp (ht.and hu)
  exact ⟨s,hs,fun z hz => ⟨(hh (by rwa [dist_zero_right])).1,
    (hh (by rwa [dist_zero_right])).2.le⟩⟩

private theorem cut_zero (hρ : 0 < ρ) {z : Point} (hz : 2 * ρ < ‖z‖) :
    cut ρ⁻¹ z = 0 := by
  have h : 2 < ‖ρ⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hρ).le, inv_mul_eq_div,
      lt_div_iff₀ hρ]
    exact hz
  generalize hw : ρ⁻¹ • z = w at h
  rw [cut, hw]
  apply Real.smoothTransition.zero_of_nonpos
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at h
  unfold sq
  rcases h with h | h <;> rcases lt_abs.mp h with h | h <;> nlinarith [sq_nonneg w.1, sq_nonneg w.2]

private theorem cut_deriv (hρ : 0 < ρ) (z : Point) :
    ‖fderiv ℝ (fun x => 1 - cut ρ⁻¹ x) z‖ ≤ ρ⁻¹ * slope base := by
  have hd := (((cut_smooth ρ⁻¹).differentiable (by simp) z).hasFDerivAt.const_sub 1).fderiv
  have hs : fderiv ℝ (cut ρ⁻¹) z = ρ⁻¹ • fderiv ℝ base (ρ⁻¹ • z) := by
    change fderiv ℝ (fun x => base (ρ⁻¹ • x)) z = _
    simpa only [one_smul, one_mul] using
      Zoom.deriv_rescale 1 ρ⁻¹ (base_smooth.differentiable (by simp)) z
  rw [hd, norm_neg, hs, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hρ).le]
  exact mul_le_mul_of_nonneg_left
    ((rapid_of_smooth_compact base_smooth base_compact).le_slope _) (inv_pos.mpr hρ).le

/-- Excising a short open neighborhood of the origin costs at most the
unused half of the gradient budget. The shape of the cutoff is fixed. -/
private theorem slit (hA : Datum A) (hM : 0 < M) (hgrad : slope A ≤ M/2)
    (hδ : 0 < δ) (hr : 0 < r) :
    ∃ (ρ : ℝ) (g : Field), 0 < ρ ∧ ρ < min r 1 ∧ Datum g ∧ slope g ≤ M ∧
      (∀ z, |g z - A z| ≤ δ) ∧ (∀ z, r ≤ ‖z‖ → g z = A z) ∧
      ∀ z, ‖z‖ ≤ ρ → g z = 0 := by
  let C := 1 + slope base
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (rapid_of_smooth_compact base_smooth base_compact).slope_nonneg
  let ε := M / (4 * C)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨s,hs,hsmall⟩ := small_origin hA hε hδ
  obtain ⟨ρ,hρ,hρ'⟩ := exists_pos_mul_lt (lt_min hs (lt_min hr zero_lt_one)) 2
  rw [lt_min_iff] at hρ'
  have hρr := lt_min_iff.mp hρ'.2
  let χ : Field := fun z => 1 - cut ρ⁻¹ z
  have hd : ContDiff ℝ ∞ χ := contDiff_const.sub (cut_smooth _)
  have hb (z : Point) : χ z ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (cut_range _ _).2, sub_le_self _ (cut_range _ _).1⟩
  have hk : HasCompactSupport (A * χ) := hA.2.1.mul_right
  have he (z : Point) (hz : 2 * ρ < ‖z‖) : (A * χ) z = A z := by
    simp only [Pi.mul_apply, χ, cut_zero hρ hz, sub_zero, mul_one]
  refine ⟨ρ, A * χ, hρ, lt_trans (by linarith) hρ'.2, ?_, ?_, ?_,
    fun z hz => he z (hρr.1.trans_le hz), ?_⟩
  · refine ⟨rapid_of_smooth_compact (hA.1.1.mul hd) hk, hk, ?_, ?_,
      (bounded_mul ⟨hA.1.1.continuous.measurable,hA.2.2.2.2.1⟩ hd hb).2, ?_⟩
    · intro x y
      obtain ⟨hx,hy⟩ := hA.2.2.1 x y
      simp [hx, hy, χ, cut, base, sq]
    · intro z
      rw [Pi.mul_apply, ← mul_assoc]
      exact mul_nonneg (hA.2.2.2.1 z) (hb z).1
    · rw [he (1,1) (by simpa [Prod.norm_def] using hρr.2), hA.2.2.2.2.2]
  · apply slope_le
    intro z
    have hzA := (hA.1.le_slope z).trans hgrad
    by_cases hz : 2 * ρ < ‖z‖
    · have he' : A * χ =ᶠ[𝓝 z] A :=
        (continuousAt_const.eventually_lt continuous_norm.continuousAt hz).mono he
      rw [he'.fderiv_eq]
      exact hzA.trans (half_le_self hM.le)
    have hz' := le_of_not_gt hz
    have hfirst : |A z| * ‖fderiv ℝ χ z‖ ≤ M/2 := by
      refine (mul_le_mul ((hsmall z (hz'.trans_lt hρ'.1)).1.trans
        (mul_le_mul_of_nonneg_left hz' hε.le)) ((cut_deriv hρ z).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (inv_pos.mpr hρ).le))
        (norm_nonneg _) (by positivity)).trans_eq ?_
      unfold ε
      field_simp
      ring
    rw [fderiv_mul (hA.1.1.differentiable (by simp) z) (hd.differentiable (by simp) z)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hb z).1]
    exact (add_le_add hfirst ((mul_le_of_le_one_left (norm_nonneg _) (hb z).2).trans
      hzA)).trans_eq (add_halves M)
  · intro z
    by_cases hz : 2 * ρ < ‖z‖
    · rw [he z hz, sub_self, abs_zero]
      exact hδ.le
    have h : |A z| ≤ δ := (hsmall z ((not_lt.mp hz).trans_lt hρ'.1)).2
    change |A z * (1 - cut ρ⁻¹ z) - A z| ≤ δ
    rw [mul_sub, mul_one, sub_right_comm, sub_self, zero_sub, abs_neg,
      abs_mul, abs_of_nonneg (cut_range _ _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cut_range _ _).2).trans h
  · intro z hz
    have hx : ‖ρ⁻¹ • z‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hρ).le, inv_mul_eq_div,
        div_le_iff₀ hρ, one_mul]
      exact hz
    have hc : cut ρ⁻¹ z = 1 := by
      simpa only [cut, one_smul] using cut_one (t := 1) ⟨zero_lt_one,le_rfl⟩ hx
    simp [χ,hc]

/-- Spatial compression and amplitude rescaling preserve the prescribed
derivative, while the whole support fits strictly inside the slit. -/
private theorem squeeze (hw : Marker w) (hM : 0 < M) (hr : 0 < r) :
    ∃ p : Field, Rapid p ∧ HasCompactSupport p ∧ OddOdd p ∧ agrees p ∧ slope p ≤ M ∧
      (∀ z, r ≤ ‖z‖ → p z = 0) ∧ ∃ b ∈ Ioo (0:ℝ) r, fderiv ℝ p (0,b) (1,0) = M := by
  obtain ⟨hw,hc,ho,ha,hs,b,hb,hjet⟩ := hw
  obtain ⟨K,hK⟩ := hc.isBounded.subset_closedBall (0 : Point)
  obtain ⟨η,hη,hη'⟩ := exists_pos_mul_lt hr (max b K)
  let p : Field := fun z => (M * η) • w (η⁻¹ • z)
  have hp : HasCompactSupport p :=
    (hc.comp_smul (inv_ne_zero hη.ne')).mul_left (f := fun _ => M * η)
  have hd (z : Point) : fderiv ℝ p z = M • fderiv ℝ w (η⁻¹ • z) := by
    unfold p
    rw [Zoom.deriv_rescale _ _ (hw.1.differentiable (by simp)), mul_inv_cancel_right₀ hη.ne']
  refine ⟨p, rapid_of_smooth_compact (Zoom.smooth_rescale _ _ hw.1) hp, hp, ?_, ?_, ?_, ?_,
    η * b, ⟨mul_pos hη hb, ?_⟩, ?_⟩
  · intro x y
    obtain ⟨hx,hy⟩ := ho (η⁻¹ • x) (η⁻¹ • y)
    simp only [p, Prod.smul_mk, smul_neg, hx, hy, and_self]
  · intro z
    have h : 0 ≤ z.1 * z.2 * w (η⁻¹ • z) := by
      apply nonneg_of_mul_nonneg_right _ (show 0 < η⁻¹ * η⁻¹ by positivity)
      rw [← mul_assoc, mul_mul_mul_comm]
      exact ha (η⁻¹ • z)
    change 0 ≤ z.1 * z.2 * (M * η * w (η⁻¹ • z))
    rw [mul_left_comm]
    exact mul_nonneg (by positivity) h
  · refine slope_le fun z => ?_
    rw [hd, norm_smul, Real.norm_of_nonneg hM.le]
    exact mul_le_of_le_one_right hM.le ((hw.le_slope _).trans hs)
  · intro z hz
    have he : w (η⁻¹ • z) = 0 := by
      by_contra h
      have hz' := mem_closedBall_zero_iff.mp (hK (subset_tsupport w h))
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hη).le, inv_mul_eq_div,
        div_le_iff₀ hη] at hz'
      exact hη'.not_ge (hz.trans (hz'.trans
        (mul_le_mul_of_nonneg_right (le_max_right b K) hη.le)))
    simp [p, he]
  · rw [mul_comm η b]
    exact (mul_le_mul_of_nonneg_right (le_max_left b K) hη.le).trans_lt hη'
  · rw [hd]
    change M * fderiv ℝ w (η⁻¹ • ((0,η*b) : Point)) (1,0) = M
    rw [show η⁻¹ • ((0,η*b) : Point) = (0,b) by
      simp [Prod.smul_mk, inv_mul_cancel_left₀ hη.ne'], hjet, mul_one]

/-- Implant a marker at any given slope above twice that of the reference.
The modified field agrees with the reference outside the prescribed ball. -/
theorem implant_of_pin (hw : ∃ w : Field, Marker w) : Implant := by
  obtain ⟨w,hw⟩ := hw
  intro A M δ r hA hM hgrad hδ hr
  obtain ⟨ρ,g,hρ,hρ',hg,hgM,hclose,hout,hzero⟩ :=
    slit hA hM hgrad (half_pos hδ) hr
  let R := min (ρ/2) (min 1 (δ/2) / M)
  have hR : 0 < R := by unfold R; positivity
  have hRρ : R < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hRr := hRρ.trans (lt_min_iff.mp hρ').1
  have hR1 := hRρ.trans (lt_min_iff.mp hρ').2
  have hsize : M * R ≤ min 1 (δ/2) := by
    rw [mul_comm, ← le_div_iff₀ hM]
    exact min_le_right _ _
  obtain ⟨p,hp,hk,ho,ha,hs,hz,b,hb,hjet⟩ := squeeze hw hM hR
  have hbound (z : Point) : |p z| ≤ min 1 (δ/2) := by
    rcases le_or_gt R ‖z‖ with hz' | hz'
    · rw [hz z hz', abs_zero]
      positivity
    have hx : |z.1| ≤ R := (norm_fst_le z).trans hz'.le
    exact (ho.marker_slope hp z).trans
      ((mul_le_mul hs hx (abs_nonneg _) hM.le).trans hsize)
  have hinside (z : Point) (hz' : ‖z‖ < ρ) : g + p =ᶠ[𝓝 z] p := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hz']
      with y hy
    rw [Pi.add_apply, hzero y hy.le, zero_add]
  have houtside (z : Point) (hz' : ρ ≤ ‖z‖) : g + p =ᶠ[𝓝 z] g := by
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt
      (hRρ.trans_le hz')] with y hy
    rw [Pi.add_apply, hz y hy.le, add_zero]
  have hj : fderiv ℝ (g + p) (0,b) (1,0) = M := by
    have hn : ‖((0,b) : Point)‖ < ρ := by
      simpa [Prod.norm_def, abs_of_pos hb.1, max_eq_right hb.1.le] using hb.2.trans hRρ
    rw [(hinside _ hn).fderiv_eq, hjet]
  have hc : HasCompactSupport (g + p) := hg.2.1.add hk
  have hf : Rapid (g + p) := rapid_of_smooth_compact (hg.1.1.add hp.1) hc
  refine ⟨g + p, ⟨hf, hc, ?_, ?_, ?_, ?_⟩, le_antisymm ?_ ?_, ?_, ?_,
    b, ⟨hb.1,hb.2.trans hRr⟩, hj⟩
  · intro x y
    obtain ⟨hx,hy⟩ := hg.2.2.1 x y
    obtain ⟨hx',hy'⟩ := ho x y
    simp only [Pi.add_apply, hx,hy,hx',hy',neg_add, and_self]
  · intro z
    rw [Pi.add_apply, mul_add]
    exact add_nonneg (hg.2.2.2.1 z) (ha z)
  · intro z
    rcases lt_or_ge ‖z‖ ρ with hu | hu
    · rw [(hinside z hu).eq_of_nhds]
      exact (hbound z).trans (min_le_left _ _)
    · rw [(houtside z hu).eq_of_nhds]
      exact hg.2.2.2.2.1 z
  · rw [Pi.add_apply, hg.2.2.2.2.2, hz (1,1) (by simpa [Prod.norm_def] using hR1.le), add_zero]
  · apply slope_le
    intro z
    rcases lt_or_ge ‖z‖ ρ with hu | hu
    · rw [(hinside z hu).fderiv_eq]
      exact (hp.le_slope _).trans hs
    · rw [(houtside z hu).fderiv_eq]
      exact (hg.1.le_slope _).trans hgM
  · have h := (fderiv ℝ (g + p) (0,b)).le_opNorm ((1,0) : Point)
    rw [hj, Real.norm_of_nonneg hM.le, show ‖((1,0) : Point)‖ = 1 by simp [Prod.norm_def],
      mul_one] at h
    exact h.trans (hf.le_slope _)
  · intro z
    rw [Pi.add_apply, add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add (hclose z)
      ((hbound z).trans (min_le_right _ _))).trans_eq (add_halves δ))
  · intro z hz'
    rw [Pi.add_apply, hout z hz', hz z (hRr.le.trans hz'), add_zero]

end LogEuler.Plane.Precision
