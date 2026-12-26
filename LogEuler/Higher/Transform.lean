/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Higher.Core

/-! Fourier transform of the heat velocity and the two successive translation integrals. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter
namespace LogEuler.Plane.Higher

/-- The physical heat velocity has positive sine transform for the
rotation `(k₂, -k₁)` and the convention `exp(-i k⋅z)`. -/
theorem velocity_sin {h : ℝ} (hh : 0 < h) (k : Point) :
    (∫ z : Point, sin (dot k z) • velocityHeat h z) = heatMultiplier h k • (k.2, -k.1) := by
  let q := 1 / (4 * h)
  have hq : 0 < q := by unfold q; positivity
  have hs (z : Point) : sin (dot k z) • velocityHeat h z =
      (8 * π * h^2)⁻¹ • ((heatMultiplier q z * sin (dot z k)) • (z.2, -z.1)) := by
    have hd : dot k z = dot z k := by unfold dot; ring
    simp only [velocityHeat, Nat.cast_ofNat]
    rw [hd, heatMultiplier, smul_smul, smul_smul,
      show -q * sq z = -sq z / (4 * h) by unfold q; ring]
    congr 1
    ring
  simp_rw [hs]
  rw [integral_smul, show (8 * π * h^2)⁻¹ = (π / (2 * h^2)) * ((2 * π)^2)⁻¹ by
    field_simp; ring, ← smul_smul]
  change (π / (2 * h^2)) • heatVector q k = _
  simp only [heatVector_eq_velocityHeat hq, velocityHeat, Nat.cast_ofNat]
  rw [smul_smul, heatMultiplier,
    show -sq k / (4 * q) = -h * sq k by unfold q; field_simp]
  congr 1
  unfold q
  field_simp
  ring

private theorem cosine_data {h : ℝ} (hh : 0 < h) (k : Point) :
    Integrable (fun z : Point => cos (dot k z) • velocityHeat h z) ∧
      (∫ z : Point, cos (dot k z) • velocityHeat h z) = (0 : Point) := by
  refine ⟨(velocityHeat_l1 hh).1.bdd_smul (φ := fun a => cos (dot k a)) 1
    (by unfold dot; fun_prop) (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs]; exact abs_cos_le_one _), ?_⟩
  let F := fun z : Point => cos (dot k z) • velocityHeat h z
  have ho (z : Point) : F (-z) = -F z := by
    have hd : dot k (-z) = -dot k z := by simp [dot]; ring
    unfold F
    rw [hd, cos_neg]
    ext <;> simp [velocityHeat, sq]
  have he : (∫ z, F (-z)) = ∫ z, F z := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact integral_neg_eq_self F _
  simp only [ho, integral_neg] at he
  change (∫ z, F z) = 0
  apply Prod.ext
  · have h := congrArg Prod.fst he
    simp only [Prod.fst_neg] at h
    rw [Prod.fst_zero]
    linarith
  · have h := congrArg Prod.snd he
    simp only [Prod.snd_neg] at h
    rw [Prod.snd_zero]
    linarith

/-- The cosine transform vanishes by odd symmetry on the full plane. -/
theorem velocity_cos {h : ℝ} (hh : 0 < h) (k : Point) :
    (∫ z : Point, cos (dot k z) • velocityHeat h z) = (0 : Point) :=
  (cosine_data hh k).2

private theorem projection {F : Point → Point} (hi : Integrable F) (v : Point) :
    (∫ z, dot v (F z)) = dot v (∫ z, F z) := by
  let L := v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  exact L.integral_comp_comm hi

private def response (h : ℝ) (k : Point) : Point := heatMultiplier h k • (k.2, -k.1)

private theorem shifted {h : ℝ} (hh : 0 < h) (k z v : Point) :
    (∫ a, dot v (velocityHeat h a) * sin (dot k (z - a))) =
      -cos (dot k z) * dot v (response h k) ∧
    (∫ a, dot v (velocityHeat h a) * cos (dot k (z - a))) =
      sin (dot k z) * dot v (response h k) := by
  let S := fun a => sin (dot k a) • velocityHeat h a
  let C := fun a => cos (dot k a) • velocityHeat h a
  have hi := (velocityHeat_l1 hh).1
  have hS : Integrable S :=
    hi.bdd_smul (φ := fun a => sin (dot k a)) 1 (by unfold dot; fun_prop) (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs]; exact abs_sin_le_one _)
  have hC : Integrable C := (cosine_data hh k).1
  have hS' : (∫ a, S a) = response h k := velocity_sin hh k
  have hC' : (∫ a, C a) = 0 := velocity_cos hh k
  have hd (a : Point) : dot k (z - a) = dot k z - dot k a := by
    simp [dot]
    ring
  constructor
  · let F := fun a => sin (dot k z) • C a - cos (dot k z) • S a
    have hF : Integrable F := (hC.smul (sin (dot k z))).sub (hS.smul (cos (dot k z)))
    have he (a : Point) : dot v (velocityHeat h a) * sin (dot k (z - a)) = dot v (F a) := by
      rw [hd, sin_sub]
      simp only [F, S, C, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    simp_rw [he]
    rw [projection hF]
    unfold F
    have hsplit := integral_sub (hC.smul (sin (dot k z))) (hS.smul (cos (dot k z)))
    simp only [Pi.smul_apply, integral_smul, hC', hS'] at hsplit
    rw [hsplit]
    simp [dot]
    ring
  · let F := fun a => cos (dot k z) • C a + sin (dot k z) • S a
    have hF : Integrable F := (hC.smul (cos (dot k z))).add (hS.smul (sin (dot k z)))
    have he (a : Point) : dot v (velocityHeat h a) * cos (dot k (z - a)) = dot v (F a) := by
      rw [hd, cos_sub]
      simp only [F, S, C, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    simp_rw [he]
    rw [projection hF]
    unfold F
    have hsplit := integral_add (hC.smul (cos (dot k z))) (hS.smul (sin (dot k z)))
    simp only [Pi.smul_apply, integral_smul, hC', hS'] at hsplit
    rw [hsplit]
    simp [dot]
    ring

private theorem response_sq (h : ℝ) (k : Point) :
    dot (response (h/4) k) (response (h/4) k) = sq k * heatMultiplier (h/2) k := by
  have he : heatMultiplier (h/2) k = heatMultiplier (h/4) k ^ 2 := by
    rw [pow_two, heatMultiplier, heatMultiplier, ← exp_add]
    congr 1
    ring
  rw [he]
  simp only [response, dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sq]
  ring

/-- Two integrations against the negative scalar product of the two heat
velocities produce the multiplier `|k|² exp(-h |k|² / 2)`. -/
theorem nested_sin {h : ℝ} (hh : 0 < h) (k z : Point) :
    (∫ a, ∫ b, (-dot (velocityHeat (h/4) a) (velocityHeat (h/4) b)) *
      sin (dot k (z-a-b))) = sq k * heatMultiplier (h/2) k * sin (dot k z) := by
  have hq : 0 < h/4 := by positivity
  have he (a : Point) :
      (∫ b, (-dot (velocityHeat (h/4) a) (velocityHeat (h/4) b)) * sin (dot k (z-a-b))) =
        dot (response (h/4) k) (velocityHeat (h/4) a) * cos (dot k (z-a)) := by
    simp_rw [neg_mul, integral_neg]
    rw [(shifted hq k (z-a) (velocityHeat (h/4) a)).1]
    unfold dot
    ring
  simp_rw [he]
  rw [(shifted hq k z (response (h/4) k)).2, response_sq, mul_comm]

end LogEuler.Plane.Higher
