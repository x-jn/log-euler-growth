/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Pulse

/-! A signed heat-integral bound for the depth derivative. The heat
contributions are summed with their signs before the speed correction. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Feed

private theorem signed_ratio {x : Point} {f : Field} {v : Point → Point}
    (hv : Velocity single f v) (hf : Rapid f) {F : Point → ℝ}
    (hi : IntegrableOn F mixDomain)
    (hb : ∀ p ∈ mixDomain, -(exp (-p.2) * ratio x (sliceV f (p.1*p.2) x)) ≤ F p) :
    -ratio x (v x) ≤ ∫ p in mixDomain, F p := by
  let L : Point →L[ℝ] ℝ :=
    x.1⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ + x.2⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL (w : Point) : L w = ratio x w := by
    change x.1⁻¹ * w.1 + x.2⁻¹ * w.2 = _
    unfold ratio
    ring
  obtain ⟨hI,he⟩ := hv.single_heat hf x
  rw [← hL, he, ← L.integral_comp_comm hI.integrable, ← integral_neg]
  refine integral_mono_ae (L.integrable_comp hI.integrable).neg hi.integrable ?_
  filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
  change -(L (exp (-p.2) • sliceV f (p.1*p.2) x)) ≤ F p
  rw [map_smul, hL, smul_eq_mul]
  exact hb p hp

/-- A one-sided ceiling on the signed heat integral bounds the material
depth rate. Neither parity nor a sign assumption on the ceiling is needed. -/
theorem from_ceiling {A G C : ℝ} {x : Point} {f : Field} {v : Point → Point}
    (hv : Velocity single f v) (hf : Rapid f) (hA : 1 ≤ A) (h₀ : ∀ z, |f z| ≤ A)
    (hx : 0 < x.1) (hy : 0 < x.2) (hg : 1 ≤ G) {F : Point → ℝ}
    (hi : IntegrableOn F mixDomain) (hc : (∫ p in mixDomain, F p) ≤ C)
    (hb : ∀ p ∈ mixDomain, -(exp (-p.2) * ratio x (sliceV f (p.1*p.2) x)) ≤ F p) :
    coordRate x (v x) ≤ 16 * √π * A * G * depth x + C := by
  have hs := (signed_ratio hv hf hi hb).trans hc
  have hu := speed hv hf hA h₀ x
  have hA' := zero_lt_one.trans_le hA
  have hcoord {b y : ℝ} (hb : ‖b‖ ≤ ‖v x‖) (hy : 0 < y) :
      b / (1+y) ≤ 4 * √π * A := by
    rw [div_le_iff₀ (by positivity : 0 < 1+y)]
    exact ((le_abs_self b).trans (hb.trans hu)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  have hcost := le_mul_of_one_le_right (by positivity : 0 ≤ 16 * √π * A)
    (one_le_mul_of_one_le_of_one_le hg (depth_bounds hx hy).1)
  unfold coordRate
  linarith only [hs, hcoord (norm_fst_le _) hx, hcoord (norm_snd_le _) hy, hcost]

end LogEuler.Plane.Feed
