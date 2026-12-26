/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Laplace.Core
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! From a Laplace law for the derivative to a positive heat mixture for the potential.
The derivative may diverge at the origin, and the original measure need not be finite. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace LogEuler.Plane

variable {μ : Measure ℝ} {F m : ℝ → ℝ}

/-- Average the time scale over the open unit interval, preserving positive times. -/
def primitiveMeasure (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod (volume.restrict (Ioo (0 : ℝ) 1))).map (fun p => p.2 * p.1)

instance primitiveMeasure_sFinite [SFinite μ] : SFinite (primitiveMeasure μ) := by
  unfold primitiveMeasure
  infer_instance

theorem primitiveMeasure_positive (hp : ∀ᵐ b ∂μ, 0 < b) :
    ∀ᵐ b ∂primitiveMeasure μ, 0 < b := by
  have hmul : Measurable (fun p : Point => p.2 * p.1) := measurable_snd.mul measurable_fst
  unfold primitiveMeasure
  rw [ae_map_iff hmul.aemeasurable measurableSet_Ioi]
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : Point => 0 < z.2 * z.1)
    (hmul measurableSet_Ioi)).mpr
  filter_upwards [hp] with b hb
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
  exact mul_pos ha.1 hb

/-- Integrability up to zero follows from positivity of the derivative and
continuity of the primitive. No value of `F 0` enters the conclusion. -/
theorem LaplaceLaw.primitive_average (hf : LaplaceLaw μ F)
    (hm : Continuous (fun q => m (√q))) (h0 : m 0 = 0)
    (hd : ∀ q : ℝ, 0 < q → HasDerivAt (fun r => m (√r)) (F q) q)
    {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun a => F (a * q)) (Ioo (0 : ℝ) 1) ∧
    (∫ a in Ioo (0 : ℝ) 1, F (a * q)) = m (√q) / q := by
  let G (a : ℝ) := m (√(a * q)) / q
  have hc : ContinuousOn G (Icc (0 : ℝ) 1) :=
    ((hm.comp (continuous_id.mul continuous_const)).div_const q).continuousOn
  have hG (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) : HasDerivAt G (F (a * q)) a := by
    have hd' := (hd (a * q) (mul_pos ha.1 hq)).comp a ((hasDerivAt_id' a).mul_const q)
    simpa only [G, Function.comp_def, one_mul, mul_div_cancel_right₀ _ hq.ne'] using
      hd'.div_const q
  have hn (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) : 0 ≤ F (a * q) := by
    rw [← (hf _ (mul_pos ha.1 hq)).2]
    exact integral_nonneg fun _ => (exp_pos _).le
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg (g' := fun a => F (a * q)) hc hG hn
  refine ⟨hi.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hG
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi)]
  simp [G, h0]

variable [SFinite μ]

/-- Evaluate the averaged transform by integrating first against the original
measure. Positivity identifies the inner norm integral as well. -/
theorem LaplaceLaw.primitive_transform (hf : LaplaceLaw μ F) {q : ℝ} (hq : 0 < q)
    (hi : IntegrableOn (fun a => F (a * q)) (Ioo (0 : ℝ) 1)) :
    Integrable (fun h => exp (-(h * q))) (primitiveMeasure μ) ∧
    (∫ h, exp (-(h * q)) ∂primitiveMeasure μ) = ∫ a in Ioo (0 : ℝ) 1, F (a * q) := by
  let U := volume.restrict (Ioo (0 : ℝ) 1)
  let T (p : Point) := p.2 * p.1
  let g (h : ℝ) := exp (-(h * q))
  have hT : Measurable T := measurable_snd.mul measurable_fst
  have hg : Continuous g := by unfold g; fun_prop
  have ha : ∀ᵐ a ∂U, a ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hs (a : ℝ) (ha' : a ∈ Ioo (0 : ℝ) 1) :
      Integrable (fun b => (g ∘ T) (b, a)) μ ∧ (∫ b, (g ∘ T) (b, a) ∂μ) = F (a * q) := by
    have he : (fun b => (g ∘ T) (b, a)) = fun b => exp (-(b * (a * q))) := by
      funext b
      simp only [g, T, Function.comp_apply, mul_comm a b, mul_assoc]
    rw [he]
    exact hf _ (mul_pos ha'.1 hq)
  have hI : Integrable (g ∘ T) (μ.prod U) := by
    apply (integrable_prod_iff' (hg.measurable.comp hT).aestronglyMeasurable).mpr
    refine ⟨ha.mono fun a ha' => (hs a ha').1, hi.integrable.congr ?_⟩
    filter_upwards [ha] with a ha'
    rw [← (hs a ha').2]
    exact integral_congr_ae (ae_of_all _ fun _ => (Real.norm_of_nonneg (exp_pos _).le).symm)
  change Integrable g ((μ.prod U).map T) ∧ (∫ h, g h ∂(μ.prod U).map T) = _
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hT.aemeasurable).mpr hI, ?_⟩
  rw [integral_map hT.aemeasurable hg.aestronglyMeasurable]
  exact (integral_prod_symm _ hI).trans
    (integral_congr_ae (ha.mono fun a ha' => (hs a ha').2))

theorem LaplaceLaw.primitive_explicit (hf : LaplaceLaw μ F) (hp : ∀ᵐ b ∂μ, 0 < b)
    (hm : Continuous (fun q => m (√q))) (h0 : m 0 = 0)
    (hd : ∀ q : ℝ, 0 < q → HasDerivAt (fun r => m (√r)) (F q) q) :
    HeatLaw m (primitiveMeasure μ) := by
  refine ⟨primitiveMeasure_positive hp, fun q hq => ?_⟩
  obtain ⟨hi, he⟩ := hf.primitive_average hm h0 hd hq
  obtain ⟨hj, hj'⟩ := hf.primitive_transform hq hi
  exact ⟨hj, hj'.trans he⟩

theorem LaplaceLaw.primitive (hf : LaplaceLaw μ F) (hp : ∀ᵐ b ∂μ, 0 < b)
    (hm : Continuous (fun q => m (√q))) (h0 : m 0 = 0)
    (hd : ∀ q : ℝ, 0 < q → HasDerivAt (fun r => m (√r)) (F q) q) :
    ∃ ν : Measure ℝ, SFinite ν ∧ HeatLaw m ν :=
  ⟨primitiveMeasure μ, inferInstance, hf.primitive_explicit hp hm h0 hd⟩

end LogEuler.Plane
