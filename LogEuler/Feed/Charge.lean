/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Signal

/-! The absolute mixed heat integral of one logarithmic layer. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Feed

/-- Use the first moment of the absolute kernel near the short-time endpoint
and the unweighted mass elsewhere, before integrating the heat mixture. -/
theorem ramp_charge {L : ℝ} (hl : 0 ≤ L) :
    BoundedCharge (ramp L) (4 * logConst * (1+L)^2) := by
  let G (h : ℝ) (z : Point) := |ramp L z| * |mixedHeat h z|
  have hG (h : ℝ) (z : Point) : 0 ≤ G h z := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hr (z : Point) : |ramp L z| = min 1 (exp L * ‖z‖) := by
    unfold ramp
    exact abs_of_nonneg (by positivity)
  have hmass (h : ℝ) (z : Point) : G h z ≤ |mixedHeat h z| := by
    unfold G
    rw [hr]
    exact mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)
  have hGi (h : ℝ) (hh : 0 < h) : Integrable (G h) := by
    refine (mixedHeat_integrable hh).abs.mono' (by unfold G ramp mixedHeat sq; fun_prop) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (hG h z)]
    exact hmass h z
  have hslice (h : ℝ) (hh : 0 < h) :
      (∫ z, G h z) ≤ 4 * min (2 * exp L / √h) (100 / h) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
    refine le_min ?_ ?_
    · obtain ⟨hi,hb⟩ := mixedHeat_weighted_l1 hh
      refine (integral_mono (hGi h hh) (hi.const_mul (exp L)) (fun z => ?_)).trans ?_
      · unfold G
        rw [hr, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hb (exp_pos L).le).trans_eq (by ring)
    · exact ((integral_mono (hGi h hh) (mixedHeat_integrable hh).abs (hmass h)).trans
        (mixedHeat_bounds hh).2.1).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  let F (p : Point) := exp (-p.2) * (∫ z, G (p.1*p.2) z)
  let W (p : Point) := exp (-p.2) * min (2 * exp L / √(p.1*p.2)) (100 / (p.1*p.2))
  have hm : Measurable F := by
    have hg : Measurable (fun q : Point × Point => G (q.1.1*q.1.2) q.2) := by
      unfold G ramp mixedHeat sq
      fun_prop
    exact (show Measurable (fun p : Point => exp (-p.2)) from by fun_prop).mul
      (hg.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  obtain ⟨hi,hb⟩ := heat_min_mixture (one_le_exp hl)
  have hw : IntegrableOn (fun p => 4 * W p) mixDomain := hi.integrable.const_mul 4
  have hle (p : Point) (hp : p ∈ mixDomain) : F p ≤ 4 * W p := by
    unfold F W
    rw [mul_left_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hslice _ (mul_pos hp.1.1 hp.2)) (exp_pos _).le
  have hf : IntegrableOn F mixDomain := by
    refine hw.integrable.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
    have hn : 0 ≤ F p := mul_nonneg (exp_pos _).le (integral_nonneg (hG _))
    rw [Real.norm_of_nonneg hn]
    exact hle p hp
  refine ⟨hGi, hf, (setIntegral_mono_on hf hw measurableSet_mixDomain hle).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  rw [log_exp, logConst]
  ring

end LogEuler.Plane.Feed
