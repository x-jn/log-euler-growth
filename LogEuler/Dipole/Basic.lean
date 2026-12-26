/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Dipole.Core

/-! Test functions, translation and reflection of the mass and vertical impulse. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace LogEuler.Plane.Dipole

variable {f g : Field} {A r : ℝ} {z : Point}

theorem Test.rapid (hf : Test f) : Rapid f :=
  rapid_of_smooth_compact hf.smooth hf.cpt

theorem Test.continuous (hf : Test f) : Continuous f := hf.smooth.continuous

theorem Test.integrable (hf : Test f) : Integrable f := hf.rapid.integrable

theorem Test.add (hf : Test f) (hg : Test g) : Test (f + g) :=
  ⟨hf.smooth.add hg.smooth, hf.cpt.add hg.cpt⟩

theorem Test.sub (hf : Test f) (hg : Test g) : Test (f - g) :=
  ⟨hf.smooth.sub hg.smooth, hf.cpt.sub hg.cpt⟩

theorem Test.mul (hf : Test f) (hg : Test g) : Test (f * g) :=
  ⟨hf.smooth.mul hg.smooth, hf.cpt.mul_right⟩

theorem Test.smul (hf : Test f) (a : ℝ) : Test (a • f) :=
  ⟨hf.smooth.const_smul a, hf.cpt.smul_left (f := fun _ => a)⟩

theorem Test.shift (hf : Test f) (a : Point) : Test (shift a f) :=
  ⟨hf.smooth.comp (contDiff_id.sub (contDiff_const (c := a))),
    hf.cpt.comp_homeomorph (Homeomorph.subRight a)⟩

theorem Test.refl (hf : Test f) : Test (refl f) :=
  ⟨hf.smooth.comp (axisFlip false).contDiff,
    hf.cpt.comp_homeomorph (axisFlip false).toHomeomorph⟩

theorem Test.pair (hf : Test f) : Test (pair f) := hf.sub hf.refl

theorem Test.integrable_impulse (hf : Test f) : Integrable (fun z : Point => z.2 * f z) :=
  (continuous_snd.mul hf.continuous).integrable_of_hasCompactSupport
    (hf.cpt.mul_left (f := Prod.snd))

theorem integral_mirror {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Point → E) :
    (∫ z, g (mirror z)) = ∫ z, g z :=
  (axisFlip_volume false).integral_comp (axisFlip false).toHomeomorph.measurableEmbedding g

theorem mass_add (hf : Test f) (hg : Test g) : mass (f + g) = mass f + mass g :=
  integral_add hf.integrable hg.integrable

theorem mass_smul (a : ℝ) (f : Field) : mass (a • f) = a * mass f :=
  integral_smul a f

theorem mass_shift (a : Point) (f : Field) : mass (shift a f) = mass f := by
  unfold mass shift
  rw [Measure.volume_eq_prod ℝ ℝ, integral_sub_right_eq_self]

theorem mass_refl (f : Field) : mass (refl f) = mass f := integral_mirror f

theorem impulse_add (hf : Test f) (hg : Test g) :
    impulse (f + g) = impulse f + impulse g := by
  simp only [impulse, Pi.add_apply, mul_add]
  exact integral_add hf.integrable_impulse hg.integrable_impulse

theorem impulse_smul (a : ℝ) (f : Field) : impulse (a • f) = a * impulse f := by
  simp only [impulse, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, integral_const_mul]

theorem impulse_shift (hf : Test f) (a : Point) :
    impulse (shift a f) = impulse f + a.2 * mass f := by
  have he : (fun z : Point => z.2 * shift a f z) =
      shift a (fun z => z.2 * f z + a.2 * f z) := by
    funext z
    simp only [shift, Prod.snd_sub]
    ring
  change mass (fun z : Point => z.2 * shift a f z) = _
  rw [he, mass_shift]
  unfold mass impulse
  rw [integral_add hf.integrable_impulse (hf.integrable.const_mul a.2), integral_const_mul]

theorem impulse_refl (f : Field) : impulse (refl f) = -impulse f := by
  calc
    _ = ∫ z : Point, -((mirror z).2 * f (mirror z)) := by simp [impulse, refl, mirror]
    _ = ∫ z : Point, -(z.2 * f z) := integral_mirror (fun z => -(z.2 * f z))
    _ = _ := integral_neg _

theorem Cap.mass_nonneg (hf : Cap A f) : 0 ≤ mass f := integral_nonneg hf.nn

theorem Cap.refl (hf : Cap A f) : Cap A (refl f) :=
  ⟨hf.toTest.refl, fun z => hf.nn (mirror z), fun z => hf.le (mirror z)⟩

theorem Cap.shift (hf : Cap A f) (a : Point) : Cap A (shift a f) :=
  ⟨hf.toTest.shift a, fun z => hf.nn (z-a), fun z => hf.le (z-a)⟩

theorem Within.shift (hf : Within f z r) (a : Point) : Within (shift a f) (z+a) r := by
  intro x hx
  rw [show x-(z+a) = x-a-z by abel]
  exact hf (x-a) hx

/-- The lobes lie on opposite sides of an open strip about the axis. -/
theorem Pool.pair_upper (hf : Pool A f) : upper (pair f) = f := by
  obtain ⟨r, hr, hz⟩ := hf.above
  funext x
  unfold upper pair refl
  rcases le_total x.2 0 with h | h
  · rw [hz x (h.trans hr.le), zero_sub, max_eq_right (neg_nonpos.mpr (hf.nn _))]
  · have hy : (mirror x).2 ≤ r := (neg_nonpos.mpr h).trans hr.le
    rw [hz _ hy, sub_zero, max_eq_left (hf.nn _)]

end LogEuler.Plane.Dipole
