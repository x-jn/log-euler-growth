/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Block

/-! Cutting the mixed derivative into two genuine absolutely integrable terms. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

open Feed

theorem split_of_charge {f q : Field} {u : Point → Point} {C : ℝ}
    (hf : Rapid f) (hv : Velocity single f u) (hq : Measurable q)
    (hc : BoundedCharge q C) : Split f q u := by
  let H (p : Point) := exp (-p.2) * (∫ z, |q z| * |mixedHeat (p.1*p.2) z|)
  have hm : Measurable (fun p : ℝ × Point => q p.2 * mixedHeat p.1 p.2) :=
    (hq.comp measurable_snd).mul (by unfold mixedHeat sq; fun_prop)
  have hi (t : ℝ) (ht : 0 < t) : Integrable (fun z => q z * mixedHeat t z) := by
    refine (hc.1 t ht).mono'
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
  have hM : Measurable (mixtureValue q) := by
    have hp : Measurable (fun p : Point => p.1 * p.2) := by fun_prop
    exact (measurable_snd.neg.exp).mul
      ((hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.comp hp)
  have hb : ∀ᵐ p ∂volume.restrict mixDomain, ‖mixtureValue q p‖ ≤ H p := by
    filter_upwards with p
    rw [mixtureValue, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    exact (norm_integral_le_integral_norm _).trans_eq (by simp only [Real.norm_eq_abs, abs_mul])
  have hQ : IntegrableOn (mixtureValue q) mixDomain :=
    hc.2.1.integrable.mono' hM.aestronglyMeasurable hb
  have hsub : (mixtureValue f - mixtureValue q) =ᵐ[volume.restrict mixDomain]
      mixtureValue (f-q) := by
    filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
    have ht := mul_pos hp.1.1 hp.2
    simp only [Pi.sub_apply, mixtureValue, physicalSlice, sub_mul]
    rw [integral_sub (slice_identity hf.integrable ht).1 (hi _ ht), mul_sub]
  obtain ⟨hF, he⟩ := hf.compression_eq
  refine ⟨?_,hQ,(hF.integrable.sub hQ.integrable).congr hsub,?_⟩
  · intro t ht
    refine ⟨hi t ht,?_⟩
    simp only [sub_mul]
    exact (slice_identity hf.integrable ht).1.sub (hi t ht)
  rw [hv.fderiv_horizontal hf.moments,neg_neg,he,← integral_congr_ae hsub]
  simp only [Pi.sub_apply]
  rw [integral_sub hF.integrable hQ.integrable,add_sub_cancel]

end LogEuler.Plane.Transfer
