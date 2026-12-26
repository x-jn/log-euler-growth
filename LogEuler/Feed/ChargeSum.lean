/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Signal

/-! Finite domination of absolute mixed pressure. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Feed

/-- Domination first in space and then over the two heat parameters.
Measurability of each majorant is needed only in the weighted integrals
specified by its charge. -/
theorem sum_charge {J : ℕ} {b C : ℕ → ℝ} {F : ℕ → Field}
    (hb : ∀ j, 0 ≤ b j) (hf : ∀ j, BoundedCharge (F j) (C j))
    {g : Field} (hg : Measurable g)
    (h : ∀ x, |g x| ≤ ∑ j ∈ Finset.range (J+1), b j * F j x) :
    BoundedCharge g (∑ j ∈ Finset.range (J+1), b j * C j) := by
  let s := Finset.range (J+1)
  have compare {μ : Measure Point} {u : Field} {v : ℕ → Field}
      (hu : AEStronglyMeasurable u μ) (hv : ∀ j, Integrable (v j) μ)
      (hd : ∀ᵐ z ∂μ, ‖u z‖ ≤ ∑ j ∈ s, b j * v j z) :
      Integrable u μ ∧ ‖∫ z, u z ∂μ‖ ≤ ∑ j ∈ s, b j * ∫ z, v j z ∂μ := by
    have hi (j : ℕ) (_ : j ∈ s) := (hv j).const_mul (b j)
    have hs := integrable_finsetSum s hi
    refine ⟨hs.mono' hu hd, (norm_integral_le_of_norm_le hs hd).trans_eq ?_⟩
    rw [integral_finsetSum s hi]
    simp only [integral_const_mul]
  let K (f : Field) (t : ℝ) (z : Point) := |f z| * |mixedHeat t z|
  have hm : Measurable (fun p : ℝ × Point => K g p.1 p.2) := by
    simp only [K, ← Real.norm_eq_abs, mixedHeat, sq]
    exact (hg.comp measurable_snd).norm.mul (by fun_prop)
  have inner (t : ℝ) (ht : 0 < t) :
      Integrable (K g t) ∧ ‖∫ z, K g t z‖ ≤ ∑ j ∈ s, b j * ∫ z, K (F j) t z := by
    refine compare (v := fun j => K (F j) t)
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (fun j => (hf j).1 t ht) ?_
    filter_upwards with z
    unfold K
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_right (h z) (abs_nonneg _)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_abs_self _) (abs_nonneg _)) (hb j)
  let Q (f : Field) (p : Point) := exp (-p.2) * ∫ z, K f (p.1*p.2) z
  have hQ : Measurable (Q g) := by
    have hd : Measurable (fun p : Point => p.1 * p.2) := by fun_prop
    exact (measurable_snd.neg.exp).mul
      ((hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.comp hd)
  have hD : ∀ᵐ p ∂volume.restrict mixDomain, ‖Q g p‖ ≤ ∑ j ∈ s, b j * Q (F j) p := by
    filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
    unfold Q
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (inner _ (mul_pos hp.1.1 hp.2)).2 (exp_pos _).le).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  obtain ⟨hi, hu⟩ := compare (v := fun j => Q (F j)) hQ.aestronglyMeasurable
    (fun j => (hf j).2.1.integrable) hD
  refine ⟨fun t ht => (inner t ht).1, hi, ?_⟩
  rw [Real.norm_eq_abs] at hu
  exact ((le_abs_self _).trans hu).trans (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hf j).2.2 (hb j))

end LogEuler.Plane.Feed
