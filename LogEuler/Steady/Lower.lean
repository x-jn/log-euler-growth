/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Steady.Heat
public import LogEuler.Steady.Reflection

/-! A uniform stream lower bound for odd profiles equal to one beyond
both unit coordinate thresholds. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Steady

private theorem rectangle_lower {f : Field} {S : Set Point} (hm : MeasurableSet S)
    (hi : IntegrableOn f S) (hn : ∀ y ∈ S, 0 ≤ f y)
    {a b c d A : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hs : Icc a b ×ˢ Icc c d ⊆ S) (h : ∀ y ∈ Icc a b ×ˢ Icc c d, A ≤ f y) :
    (b-a)*(d-c)*A ≤ ∫ y in S, f y := by
  let D := Icc a b ×ˢ Icc c d
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hc : IntegrableOn (fun _ : Point => A) D := integrableOn_const hD.measure_ne_top
  have hp : 0 ≤ᵐ[volume.restrict S] f := by
    filter_upwards [ae_restrict_mem hm] with y hy
    exact hn y hy
  calc
    _ = ∫ _y in D, A := by
      unfold D
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Measure.volume_eq_prod ℝ ℝ,
        Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]
    _ ≤ ∫ y in D, f y := setIntegral_mono_on hc (hi.mono_set hs) hD.measurableSet h
    _ ≤ _ := setIntegral_mono_set hi hp (ae_of_all _ hs)

private theorem gap_nonneg {x y h : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 < h) :
    0 ≤ 1 - exp (-(x*y)/h) := by
  rw [sub_nonneg, exp_le_one_iff, neg_div]
  exact neg_nonpos.mpr (by positivity)

private theorem gap_lower {x y h r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1)
    (hx : r ≤ x) (hy : 1 ≤ y) (hh : 0 < h) (hu : h ≤ 2) :
    r/3 ≤ 1 - exp (-(x*y)/h) := by
  obtain ⟨hr,hr'⟩ := hr
  have hl : r/2 ≤ x*y/h := by
    rw [le_div_iff₀ hh]
    exact (show r/2*h ≤ r by nlinarith).trans
      (hx.trans (le_mul_of_one_le_right (hr.le.trans hx) hy))
  rw [neg_div, le_sub_comm]
  refine (exp_le_exp.mpr (neg_le_neg hl)).trans ?_
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  exact (show 1 ≤ (1-r/3)*(r/2+1) by nlinarith).trans
    (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))

private theorem green_near {x y : Point} {h : ℝ}
    (hy : y ∈ Icc (x.1+1) (x.1+2) ×ˢ Icc (x.2+1) (x.2+2))
    (hh : 1/2 ≤ h) (hu : h ≤ 2) :
    exp (-4) / (8 * π) ≤ green h (x - y) := by
  have hh' : 0 < h := by linarith
  have hs {u v : ℝ} (hv : v ∈ Icc (u+1) (u+2)) : (u-v)^2 ≤ 4 := by
    obtain ⟨hl,hr⟩ := hv
    nlinarith [mul_nonneg (show 0 ≤ v-u by linarith) (show 0 ≤ u+2-v by linarith)]
  have hq : sq (x-y) ≤ 8 := by
    change (x.1-y.1)^2 + (x.2-y.2)^2 ≤ 8
    linarith [hs hy.1, hs hy.2]
  have he : -4 ≤ -sq (x-y) / (4*h) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact div_le_div₀ (exp_pos _).le (exp_le_exp.mpr he) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hu pi_pos.le])

private theorem folded_nonneg {g : Field} (hg : Profile g) {x : Point}
    (hx : 0 < x.1) (hx' : 0 < x.2) {h : ℝ} (hh : 0 < h) (y : Point) (hy : y ∈ quadrant) :
    0 ≤ g y * green h (x-y) * (1 - exp (-(x.1*y.1)/h)) * (1 - exp (-(x.2*y.2)/h)) :=
  mul_nonneg (mul_nonneg (mul_nonneg (hg.2.2.1 y hy) (by unfold green; positivity))
    (gap_nonneg hx hy.1 hh)) (gap_nonneg hx' hy.2 hh)

private theorem folded_lower {g : Field} (hg : Profile g) {x : Point} {r : ℝ}
    (hr : r ∈ Ioc (0:ℝ) 1) (hx : r ≤ x.1) (hx' : r ≤ x.2)
    {h : ℝ} (hh : 1/2 ≤ h) (hu : h ≤ 2) (y : Point)
    (hy : y ∈ Icc (x.1+1) (x.1+2) ×ˢ Icc (x.2+1) (x.2+2)) :
    exp (-4) / (8 * π) * (r/3) * (r/3) ≤
      g y * green h (x-y) * (1 - exp (-(x.1*y.1)/h)) * (1 - exp (-(x.2*y.2)/h)) := by
  have hr' := hr.1
  have hy₁ : 1 ≤ y.1 := by linarith [hy.1.1]
  have hy₂ : 1 ≤ y.2 := by linarith [hy.2.1]
  have hh' : 0 < h := by linarith
  have hG := green_near hy hh hu
  have hl₁ := gap_lower hr hx hy₁ hh' hu
  have hl₂ := gap_lower hr hx' hy₂ hh' hu
  rw [hg.2.2.2 y hy₁ hy₂, one_mul]
  have hG' := (show 0 ≤ exp (-4) / (8*π) by positivity).trans hG
  exact mul_le_mul (mul_le_mul hG hl₁ (by positivity) hG') hl₂ (by positivity)
    (mul_nonneg hG' ((show 0 ≤ r/3 by positivity).trans hl₁))

private theorem warm_nonnegative {g : Field} (hg : Profile g) {x : Point}
    (hx : 0 < x.1) (hx' : 0 < x.2) {h : ℝ} (hh : 0 < h) :
    0 ≤ warm h g x := by
  rw [(warm_fold hg.1 hg.2.1 hh x).2]
  exact setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Ioi)
    (folded_nonneg hg hx hx' hh)

/-- Integrate over a unit square on the far side of the observation point.
The two reflected differences each contribute at least a third of r. -/
private theorem warm_lower {g : Field} (hg : Profile g) {x : Point} {r : ℝ}
    (hr : r ∈ Ioc (0:ℝ) 1) (hx : r ≤ x.1) (hx' : r ≤ x.2)
    {h : ℝ} (hh : 1/2 ≤ h) (hu : h ≤ 2) :
    exp (-4) / (8 * π) * (r/3) * (r/3) ≤ warm h g x := by
  have hh' : 0 < h := by linarith
  obtain ⟨hi,he⟩ := warm_fold hg.1 hg.2.1 hh' x
  rw [he]
  have h₁ := hr.1.trans_le hx
  have h₂ := hr.1.trans_le hx'
  have hs : Icc (x.1+1) (x.1+2) ×ˢ Icc (x.2+1) (x.2+2) ⊆ quadrant := by
    intro y hy
    exact ⟨lt_of_lt_of_le (by positivity) hy.1.1, lt_of_lt_of_le (by positivity) hy.2.1⟩
  refine le_trans (le_of_eq ?_) (rectangle_lower (measurableSet_Ioi.prod measurableSet_Ioi)
    hi (folded_nonneg hg h₁ h₂ hh') (by linarith) (by linarith) hs
    (folded_lower hg hr hx hx' hh hu))
  ring

/-- On the parameter rectangle [1/2,3/4] × [1,2], the diffusion time lies
in [1/2,2]. Both integrations discard only nonnegative terms. -/
theorem green_lower : GreenLower := by
  refine ⟨exp (-6) / (288 * π), by positivity, ?_⟩
  intro g hg r hr x hx hx'
  have hs : Icc (1/2:ℝ) (3/4) ×ˢ Icc (1:ℝ) 2 ⊆ mixDomain := by
    intro p hp
    exact ⟨⟨lt_of_lt_of_le (by norm_num) hp.1.1, lt_of_le_of_lt hp.1.2 (by norm_num)⟩,
      lt_of_lt_of_le zero_lt_one hp.2.1⟩
  have hn (p : Point) (hp : p ∈ mixDomain) :
      0 ≤ exp (-p.2) * warm (p.1*p.2) g x :=
    mul_nonneg (exp_pos _).le (warm_nonnegative hg (hr.1.trans_le hx) (hr.1.trans_le hx')
      (mul_pos hp.1.1 hp.2))
  have hl (p : Point) (hp : p ∈ Icc (1/2:ℝ) (3/4) ×ˢ Icc (1:ℝ) 2) :
      exp (-2) * (exp (-4) / (8 * π) * (r/3) * (r/3)) ≤ exp (-p.2) * warm (p.1*p.2) g x := by
    have hh : 1/2 ≤ p.1*p.2 :=
      hp.1.1.trans (le_mul_of_one_le_right (le_trans (by norm_num) hp.1.1) hp.2.1)
    have hu : p.1*p.2 ≤ 2 :=
      (mul_le_of_le_one_left (zero_le_one.trans hp.2.1) (hs hp).1.2.le).trans hp.2.2
    have hr' := hr.1
    exact mul_le_mul (exp_le_exp.mpr (neg_le_neg hp.2.2)) (warm_lower hg hr hx hx' hh hu)
      (by positivity) (exp_pos _).le
  refine le_trans (le_of_eq ?_) (rectangle_lower measurableSet_mixDomain
    (stream_integrable hg.1 x) hn (by norm_num) (by norm_num) hs hl)
  rw [show (-6:ℝ) = -2 + -4 by norm_num, Real.exp_add]
  ring

end LogEuler.Plane.Steady
