/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Coeff
public import LogEuler.Feed.Cut
public import LogEuler.Feed.Depletion
public import LogEuler.All.Window

/-! Regaining one power of the logarithmic slope from relative increments. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

variable {A B D L w G b : ℝ} {f g : Field} {u : Point → Point}

private theorem lip (hu : Velocity single f u) (hf : Rapid f)
    (hD : 0 ≤ D) (hl : 0 ≤ L)
    (hf0 : ∀ z, |f z| ≤ D) (hf1 : ∀ z, ‖fderiv ℝ f z‖ ≤ D * exp L)
    (x y : Point) :
    ‖u x - u y‖ ≤ logConst * D * (1+L)^2 * ‖x-y‖ := by
  simpa only [log_exp] using hu.single_lipschitz hf hD (one_le_exp_iff.mpr hl) hf0 hf1 x y

private theorem residual (hf : Rapid f) (hg : Rapid g) (hf1 : ∀ z, ‖fderiv ℝ f z‖ ≤ exp L)
    {C : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A) (hD : 1 + C*A ≤ D)
    (hL : 1 ≤ L) (hG : 1 ≤ G) (hw : 0 < w)
    (hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ C * A * exp G * exp (w*√L))
    (z : Point) :
    ‖fderiv ℝ (f-g) z‖ ≤ D * exp (-√L) * exp (√L+(L+(G+w*√L))) := by
  have hCa := zero_lt_one.trans_le hC
  have hAa := zero_lt_one.trans_le hA
  have hLa := zero_lt_one.trans_le hL
  have hGa := zero_lt_one.trans_le hG
  have h01 := exp_le_exp.mpr (show L ≤ L+(G+w*√L) by
    linarith [show 0 ≤ w*√L by positivity])
  have h02 := exp_le_exp.mpr (show G+w*√L ≤ L+(G+w*√L) by linarith)
  rw [fderiv_sub (hf.1.differentiable (by simp) z)
    (hg.1.differentiable (by simp) z)]
  refine ((norm_sub_le _ _).trans (add_le_add (hf1 z) (hg1 z))).trans ?_
  rw [mul_assoc (C*A),← exp_add,_root_.mul_assoc D,← exp_add, neg_add_cancel_left]
  refine (add_le_add h01 (mul_le_mul_of_nonneg_left h02 (by positivity : 0 ≤ C*A))).trans ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right hD (exp_pos _).le

theorem threshold {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∃ H : ℝ, 0 < H ∧ ∀ {f : Field} {u : Point → Point} {G L b : ℝ},
      Velocity single f u → Rapid f → OddOdd f → 0 < b → b ≤ 1 → b⁻¹^4 ≤ L → Depleted f B b →
      1 ≤ G → Relative f (exp G) → 1 ≤ L →
      (∀ z, |f z| ≤ A) → (∀ z, ‖fderiv ℝ f z‖ ≤ exp L) →
      ∀ x y, ‖u x - u y‖ ≤ H * G * L * ‖x-y‖ := by
  obtain ⟨C,hC,hcut⟩ := relative_cut
  let D := 1+C*A+A+B
  let w : ℝ := 1
  have ha := zero_lt_one.trans_le hA
  have hc := zero_lt_one.trans_le hC
  have hw : 1 ≤ w := le_rfl
  have hw' := zero_lt_one.trans_le hw
  have hh : 1+C*A ≤ D := by unfold D; linarith
  have hD : 1 ≤ D := by linarith [mul_pos hc ha]
  have hD' := zero_lt_one.trans_le hD
  have hA' : A ≤ D := by unfold D; linarith [mul_pos hc ha]
  have hB' : B ≤ D := by unfold D; linarith [mul_pos hc ha]
  have hk := logConst_pos
  refine ⟨logConst * D * (32*(4+w)^2),by positivity,?_⟩
  intro f u G L b hu hf ho hb hb' hL' hd hG hrel hL h₀ h₁ x y
  have hp := zero_lt_one.trans_le hL
  have hq := zero_lt_one.trans_le hG
  have h0 (z : Point) := (h₀ z).trans hA'
  rcases le_total L G with he|he
  · refine (lip hu hf hD'.le hp.le h0 (fun z =>
        (h₁ z).trans (le_mul_of_one_le_left (exp_pos _).le hD)) x y).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [mul_assoc (logConst * D), mul_assoc (logConst * D)]
    exact mul_le_mul_of_nonneg_left (coarse hL he hw) (by positivity)
  · obtain ⟨g,hg,hg0,hg1,hg2,hg3⟩ := hcut hf hA
      (one_le_exp_iff.mpr hq.le) (one_le_exp_iff.mpr (by positivity : 0 ≤ w*√L)) h₀ hrel
    obtain ⟨v,hv,_⟩ := hg.moments.existsUnique_velocity hg.integrable
    have hx (z : Point) : |(f-g) z| ≤ D * exp (-(b*√L)) := by
      rw [Pi.sub_apply]
      by_cases h : (exp (w*√L))⁻¹ ≤ |z.1| ∧ (exp (w*√L))⁻¹ ≤ |z.2|
      · rw [hg3 z h.1 h.2, sub_self, abs_zero]
        positivity
      have hz : |z.1| ≤ exp (-(w*√L)) ∨ |z.2| ≤ exp (-(w*√L)) := by
        rw [exp_neg]
        exact (not_and_or.mp h).imp le_of_not_ge le_of_not_ge
      have hl : -b * (w*√L) ≤ -(b*√L) := by simp [w]
      exact ((hg2 z).trans (near ho hB hb hd (by positivity : 0 ≤ w*√L) hz)).trans
        (mul_le_mul hB' (exp_le_exp.mpr hl) (exp_pos _).le hD'.le)
    have hy (z : Point) : ‖fderiv ℝ g z‖ ≤ D * exp (G+w*√L) := by
      rw [exp_add, ← mul_assoc]
      exact (hg1 z).trans (by gcongr; linarith)
    have ht := lip hv hg hD'.le (by positivity) (fun z => (hg0 z).trans hA') hy x y
    have hs := lip (hu.sub hv) (hf.sub hg) (by positivity) (by positivity) hx
      (L := √L+(L+(G+w*√L))) (fun z => (residual hf hg h₁ hC hA hh hL hG hw' hg1 z).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (neg_le_neg (mul_le_of_le_one_left (sqrt_nonneg _) hb'))) hD'.le) (exp_pos _).le)) x y
    have hid : u x - u y = (v x - v y) + ((u-v) x - (u-v) y) := by
      simp only [Pi.sub_apply]
      abel
    rw [hid]
    refine ((norm_add_le _ _).trans (add_le_add ht hs)).trans ?_
    have hco := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fine (exp_pos _).le (tail_gain hb hL hL') hG he hw') (by positivity : 0 ≤ logConst * D))
      (norm_nonneg (x-y))
    linarith only [hco]

end LogEuler.Plane.Feed

