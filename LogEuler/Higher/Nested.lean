/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Higher.Core

/-!
# Integrating translated kernels with a common heat scale

The product estimates establish absolute integrability before subtracting
integrals. In the translated difference the same shift acts on both centers.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter
namespace LogEuler.Plane.Higher

variable {h C : ℝ} {F : Point → Point}

private theorem reflect_mass (hi : Integrable F) (x : Point) :
    Integrable (fun z => F (x-z)) ∧ (∫ z, ‖F (x-z)‖) = ∫ z, ‖F z‖ := by
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  exact ⟨hi.comp_sub_left x, integral_sub_left_eq_self (fun z => ‖F z‖) _ x⟩

private theorem translate_mass (hi : Integrable F) (v : Point) :
    Integrable (fun z => F (z-v)) ∧ (∫ z, ‖F (z-v)‖) = ∫ z, ‖F z‖ := by
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  exact ⟨hi.comp_sub_right v, integral_sub_right_eq_self (fun z => ‖F z‖) v⟩

/-- A translation of a heat profile preserves both bounds. -/
theorem Size.translate (hf : Size F h C) (v : Point) : Size (fun z => F (z-v)) h C := by
  obtain ⟨hi, he⟩ := translate_mass hf.1 v
  refine ⟨hi, he.trans_le hf.2.1, fun x y => ?_⟩
  have hxy := hf.2.2 (x-v) (y-v)
  rw [sub_sub_sub_cancel_right] at hxy
  simpa only [sub_right_comm x v, sub_right_comm y v] using hxy

/-- Scaling a kernel by a signed constant costs at most its absolute value. -/
theorem Size.smul_le (hf : Size F h C) {c A : ℝ} (hc : |c| ≤ A) :
    Size (fun z => c • F z) h (A * C) := by
  refine ⟨hf.1.smul c, ?_, fun x y => ?_⟩
  · simp only [norm_smul, Real.norm_eq_abs, integral_const_mul, mul_div_assoc]
    exact mul_le_mul hc hf.2.1 (integral_nonneg fun _ => norm_nonneg _)
      ((abs_nonneg _).trans hc)
  · simp only [← smul_sub, norm_smul, Real.norm_eq_abs, integral_const_mul, mul_div_assoc,
      mul_assoc]
    exact mul_le_mul hc (hf.2.2 x y) (integral_nonneg fun _ => norm_nonneg _)
      ((abs_nonneg _).trans hc)

private theorem mass_fubini {G : Point → Point → Point} {w : Point → ℝ}
    (hm : Measurable (Function.uncurry G)) (hw : Integrable w)
    (hg : ∀ a, Integrable (G a)) (hb : ∀ a, (∫ z, ‖G a z‖) ≤ w a) :
    Integrable (Function.uncurry G) (volume.prod volume) ∧
      (∫ z, ‖∫ a, G a z‖) ≤ ∫ a, w a := by
  have hp : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hg, hw.mono' hm.aestronglyMeasurable.norm.integral_prod_right' ?_⟩
    refine Eventually.of_forall fun a => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hb a
  have hn : Integrable (Function.uncurry fun a z => ‖G a z‖) (volume.prod volume) := hp.norm
  refine ⟨hp, ?_⟩
  calc
    _ ≤ ∫ z, ∫ a, ‖G a z‖ :=
      integral_mono hp.integral_prod_right.norm hp.integral_norm_prod_right
        (fun z => norm_integral_le_integral_norm (fun a => G a z))
    _ = ∫ a, ∫ z, ‖G a z‖ := (integral_integral_swap hn).symm
    _ ≤ ∫ a, w a := integral_mono hp.integral_norm_prod_left hw hb

/-- Parameter integration preserves the common heat scale. The weight is
integrable over the parameter, including at the level of zeroth derivatives. -/
theorem Size.integral {G : Point → Point → Point} {w : Point → ℝ}
    (hm : Measurable (Function.uncurry G)) (hw : Integrable w)
    (hg : ∀ a, Size (G a) h (w a)) :
    Size (fun z => ∫ a, G a z) h (∫ a, w a) := by
  obtain ⟨hi, hb⟩ := mass_fubini hm (hw.div_const (√h))
    (fun a => (hg a).1) (fun a => (hg a).2.1)
  rw [integral_div] at hb
  refine ⟨hi.integral_prod_right, hb, fun x y => ?_⟩
  have hm' (t : Point) :
      Measurable (Function.uncurry fun a z => G a (t-z)) :=
    hm.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
  have ht (t : Point) : ∀ᵐ z, Integrable (fun a => G a (t-z)) := by
    have hi' := mass_fubini (hm' t) (hw.div_const (√h))
      (fun a => (reflect_mass (hg a).1 t).1)
      (fun a => (reflect_mass (hg a).1 t).2.trans_le (hg a).2.1)
    exact hi'.1.prod_left_ae
  let D := fun (a z : Point) => G a (x-z) - G a (y-z)
  have hd : Measurable (Function.uncurry D) := (hm' x).sub (hm' y)
  have hmass := (mass_fubini hd ((hw.div_const h).mul_const ‖x-y‖)
    (fun a => (reflect_mass (hg a).1 x).1.sub (reflect_mass (hg a).1 y).1)
    (fun a => (hg a).2.2 x y)).2
  rw [integral_mul_const, integral_div] at hmass
  refine Eq.trans_le (integral_congr_ae ?_) hmass
  filter_upwards [ht x, ht y] with z hx hy
  exact congrArg norm (integral_sub hx hy).symm

end LogEuler.Plane.Higher
