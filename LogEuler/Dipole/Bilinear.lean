/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Dipole.Stream

/-! Symmetry, bilinearity, and order estimates for the real-space energy
of a vortex and its reflected partner. The heat-time integral and the
fixed-time spatial pairing are interchanged separately. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Dipole

open Steady

variable {A B h : ℝ} {f g k : Field}

private theorem green_even (h : ℝ) (x y : Point) : green h (x-y) = green h (y-x) := by
  have he : sq (x-y) = sq (y-x) := by
    simp only [sq, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [green, green, he]

/-- At fixed positive heat time the pairing is symmetric. -/
theorem warm_pair_comm (hf : Test f) (hg : Test g) (hh : 0 < h) :
    (∫ x, f x * warm h g x) = ∫ y, g y * warm h f y := by
  let H := fun x y : Point => f x * (g y * green h (x-y))
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    refine ((hf.integrable.norm.mul_prod hg.integrable.norm).mul_const (1/(4*π*h))).mono' ?_ ?_
    · have hc : Measurable (fun p : Point × Point => green h (p.1 - p.2)) := by
        unfold green sq
        fun_prop
      exact ((hf.continuous.measurable.comp measurable_fst).mul
        ((hg.continuous.measurable.comp measurable_snd).mul hc)).aestronglyMeasurable
    filter_upwards with p
    obtain ⟨x,y⟩ := p
    have hb : ‖green h (x-y)‖ ≤ 1 / (4*π*h) := by
      unfold green
      rw [Real.norm_of_nonneg (by positivity)]
      refine div_le_div_of_nonneg_right (exp_le_one_iff.mpr ?_) (by positivity)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nn _)) (by positivity)
    change ‖f x * (g y * green h (x-y))‖ ≤ ‖f x‖ * ‖g y‖ * (1/(4*π*h))
    rw [norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  calc
    _ = ∫ x, ∫ y, H x y := by simp_rw [H, integral_const_mul]; rfl
    _ = ∫ y, ∫ x, H x y := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [warm, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      unfold H
      rw [green_even h x y, mul_left_comm]

private theorem warm_param (hg : Test g) :
    Measurable (fun q : Point × Point => warm (q.2.1*q.2.2) g q.1) := by
  have hm : Measurable (fun q : (Point × Point) × Point =>
      g q.2 * green (q.1.2.1*q.1.2.2) (q.1.1-q.2)) :=
    (hg.continuous.measurable.comp measurable_snd).mul (by unfold green sq; fun_prop)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private theorem mixture_integrable (hf : Test f) (hg : Test g)
    (hb : ∀ t : ℝ, 0 < t → ∀ z, |warm t g z| ≤ B) :
    Integrable (Function.uncurry (fun x p : Point =>
      f x * (exp (-p.2) * warm (p.1*p.2) g x))) (volume.prod (volume.restrict mixDomain)) := by
  refine ((hf.integrable.norm.mul_prod mix_integrable.integrable).mul_const B).mono' ?_ ?_
  · have hm : Measurable (fun q : Point × Point => exp (-q.2.2)) := by fun_prop
    exact ((hf.continuous.measurable.comp measurable_fst).mul
      (hm.mul (warm_param hg))).aestronglyMeasurable
  have ha : ∀ᵐ q : Point × Point ∂(volume.prod (volume.restrict mixDomain)), q.2 ∈ mixDomain :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_mixDomain.preimage measurable_snd)).mpr
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_mixDomain)
  filter_upwards [ha] with q hq
  obtain ⟨x,p⟩ := q
  change ‖f x * (exp (-p.2) * warm (p.1*p.2) g x)‖ ≤ ‖f x‖ * exp (-p.2) * B
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (exp_pos _).le, ← mul_assoc,
    Real.norm_eq_abs (warm _ _ _)]
  exact mul_le_mul_of_nonneg_left (hb _ (mul_pos hq.1.1 hq.2) x) (by positivity)

/-- The bilinear form is the absolutely convergent heat mixture of the
fixed-time pairings. -/
theorem S_mixture (hf : Test f) (hg : Test g) :
    IntegrableOn (fun p : Point => exp (-p.2) * ∫ x, f x * warm (p.1*p.2) g x) mixDomain ∧
    S f g = ∫ p in mixDomain, exp (-p.2) * ∫ x, f x * warm (p.1*p.2) g x := by
  obtain ⟨C,_,hc⟩ := hg.bound
  have hi := mixture_integrable hf hg (B := C) (fun _ ht => hg.warm_abs hc ht)
  have he : (fun p : Point => ∫ x, f x * (exp (-p.2) * warm (p.1*p.2) g x)) =
      fun p => exp (-p.2) * ∫ x, f x * warm (p.1*p.2) g x := by
    funext p
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [mul_left_comm]
  rw [← he]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hi]
  simp_rw [integral_const_mul]
  rfl

theorem Test.S_integrable (hf : Test f) (hg : Test g) : Integrable (fun z => f z * stream g z) :=
  (hf.continuous.mul hg.stream_continuous).integrable_of_hasCompactSupport hf.cpt.mul_right

theorem S_comm (hf : Test f) (hg : Test g) : S f g = S g f := by
  rw [(S_mixture hf hg).2, (S_mixture hg hf).2]
  apply setIntegral_congr_fun measurableSet_mixDomain
  intro p hp
  dsimp only
  rw [warm_pair_comm hf hg (mul_pos hp.1.1 hp.2)]

theorem S_add_left (hf : Test f) (hg : Test g) (hk : Test k) :
    S (f+g) k = S f k + S g k := by
  simp only [S, Pi.add_apply, add_mul, integral_add (hf.S_integrable hk) (hg.S_integrable hk)]

theorem S_add_right (hf : Test f) (hg : Test g) (hk : Test k) :
    S f (g+k) = S f g + S f k := by
  rw [S_comm hf (hg.add hk), S_add_left hg hk hf, S_comm hg hf, S_comm hk hf]

theorem S_sub_left (hf : Test f) (hg : Test g) (hk : Test k) :
    S (f-g) k = S f k - S g k := by
  simp only [S, Pi.sub_apply, sub_mul, integral_sub (hf.S_integrable hk) (hg.S_integrable hk)]

theorem S_sub_right (hf : Test f) (hg : Test g) (hk : Test k) :
    S f (g-k) = S f g - S f k := by
  rw [S_comm hf (hg.sub hk), S_sub_left hg hk hf, S_comm hg hf, S_comm hk hf]

theorem S_smul_left (a : ℝ) (f g : Field) : S (a • f) g = a * S f g := by
  simp only [S, Pi.smul_apply, smul_eq_mul, mul_assoc a, integral_const_mul]

theorem S_smul_right (a : ℝ) (f g : Field) : S f (a • g) = a * S f g := by
  simp only [S, stream_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (f _) a,
    integral_const_mul]

theorem S_shift (a : Point) (f g : Field) : S (shift a f) (shift a g) = S f g := by
  rw [S, stream_shift]
  exact mass_shift a (fun x => f x * stream g x)

theorem S_refl (f g : Field) : S (refl f) (refl g) = S f g := by
  rw [S, stream_refl]
  exact mass_refl (fun x => f x * stream g x)

theorem R_comm (hf : Test f) (hg : Test g) : R f g = R g f := by
  have he : refl (refl g) = g := by funext z; simp [refl, mirror]
  rw [R, S_comm hf hg.refl, ← S_refl (refl g) f, he, R]

theorem R_add_left (hf : Test f) (hg : Test g) (hk : Test k) :
    R (f+g) k = R f k + R g k := S_add_left hf hg hk.refl

theorem R_add_right (hf : Test f) (hg : Test g) (hk : Test k) :
    R f (g+k) = R f g + R f k := S_add_right hf hg.refl hk.refl

theorem R_sub_left (hf : Test f) (hg : Test g) (hk : Test k) :
    R (f-g) k = R f k - R g k := S_sub_left hf hg hk.refl

theorem R_sub_right (hf : Test f) (hg : Test g) (hk : Test k) :
    R f (g-k) = R f g - R f k := S_sub_right hf hg.refl hk.refl

theorem R_smul_left (a : ℝ) (f g : Field) : R (a • f) g = a * R f g :=
  S_smul_left a f (refl g)

theorem R_smul_right (a : ℝ) (f g : Field) : R f (a • g) = a * R f g :=
  S_smul_right a f (refl g)

/-- Energy of the two signed lobes after expanding all four interactions. -/
theorem S_pair (hf : Test f) : S (pair f) (pair f) = 2 * energy f := by
  change S (f - refl f) (f - refl f) = _
  rw [S_sub_left hf hf.refl (hf.sub hf.refl), S_sub_right hf hf hf.refl,
    S_sub_right hf.refl hf hf.refl, S_refl, S_comm hf.refl hf, energy, R]
  ring

theorem S_nonneg (hf : Cap A f) (hg : Cap B g) : 0 ≤ S f g :=
  integral_nonneg fun z => mul_nonneg (hf.nn z) (hg.stream_nonneg z)

theorem R_nonneg (hf : Cap A f) (hg : Cap B g) : 0 ≤ R f g := S_nonneg hf hg.refl

theorem S_le (hf : Cap A f) (hg : Test g) (hb : ∀ z, f z ≠ 0 → stream g z ≤ B) :
    S f g ≤ mass f * B := by
  rw [S, mass, ← integral_mul_const]
  apply integral_mono (hf.toTest.S_integrable hg) (hf.toTest.integrable.mul_const _)
  intro z
  by_cases hz : f z = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (hb z hz) (hf.nn z)

theorem S_ge (hf : Cap A f) (hg : Test g) (hb : ∀ z, f z ≠ 0 → B ≤ stream g z) :
    mass f * B ≤ S f g := by
  rw [S, mass, ← integral_mul_const]
  apply integral_mono (hf.toTest.integrable.mul_const _) (hf.toTest.S_integrable hg)
  intro z
  by_cases hz : f z = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (hb z hz) (hf.nn z)

end LogEuler.Plane.Dipole
