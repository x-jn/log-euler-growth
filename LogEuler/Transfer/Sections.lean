/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Core
import Mathlib.MeasureTheory.Measure.Prod

/-! Horizontal sections of a thin transition region. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Transfer

/-- A continuous scalar taking the endpoint values zero and one contains
an open transition interval, oriented from zero to one even if the scalar
is not monotone. -/
private theorem crossing {f : ℝ → ℝ} {X : ℝ} (hf : Continuous f) (hx : 0 < X)
    (h0 : f 0 = 0) (h1 : f X = 1) :
    ∃ x z : ℝ, x ∈ Icc 0 X ∧ z ∈ Icc 0 X ∧ x < z ∧ f x = 0 ∧ f z = 1 ∧
      ∀ t ∈ Ioo x z, f t ∈ Ioo 0 1 := by
  have htop : IsCompact (Icc 0 X ∩ {s | f s = 1}) :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨z, ⟨hz, hz1⟩, hfirst⟩ := htop.exists_isLeast ⟨X, ⟨hx.le, le_rfl⟩, h1⟩
  have hbase : IsCompact (Icc 0 z ∩ {s | f s = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨x, ⟨hxc, hx0⟩, hlast⟩ := hbase.exists_isGreatest ⟨0, ⟨le_rfl, hz.1⟩, h0⟩
  change f z = 1 at hz1
  change f x = 0 at hx0
  have hxz : x < z := hxc.2.lt_of_ne fun he =>
    zero_ne_one (hx0.symm.trans ((congrArg f he).trans hz1))
  refine ⟨x, z, ⟨hxc.1, hxc.2.trans hz.2⟩, hz, hxz, hx0, hz1, ?_⟩
  intro t ht
  constructor
  · by_contra! h
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc ht.2.le hf.continuousOn
      (show (0:ℝ) ∈ Icc (f t) (f z) from ⟨h, by rw [hz1]; exact zero_le_one⟩)
    have hu' : u ∈ Icc 0 z := ⟨hxc.1.trans (ht.1.le.trans hu.1), hu.2⟩
    exact (ht.1.trans_le hu.1).not_ge (hlast ⟨hu', hu0⟩)
  · by_contra! h
    obtain ⟨u, hu, hu1⟩ := intermediate_value_Icc ht.1.le hf.continuousOn
      (show (1:ℝ) ∈ Icc (f x) (f t) from ⟨by rw [hx0]; exact zero_le_one, h⟩)
    have hu' : u ∈ Icc 0 X := ⟨hxc.1.trans hu.1, hu.2.trans (ht.2.le.trans hz.2)⟩
    exact (hu.2.trans_lt ht.2).not_ge (hfirst ⟨hu', hu1⟩)

/-- Fubini in horizontal sections. We only ask for one good height and
use a factor of two to avoid any equality case in the averaging argument. -/
private theorem small_section {E : Set Point} {Y d : ℝ} (hE : MeasurableSet E)
    (hy : 0 < Y) (hd : 0 < d) (ha : volume E ≤ ENNReal.ofReal (d * Y)) :
    ∃ y ∈ Ioo Y (2*Y), volume ((fun x : ℝ => (x,y)) ⁻¹' E) ≤ ENNReal.ofReal (2*d) := by
  by_contra! h
  let m (y : ℝ) := volume ((fun x : ℝ => (x,y)) ⁻¹' E)
  have hlo : ENNReal.ofReal (2*d*Y) ≤ volume E := by
    calc
      _ = ∫⁻ _y in Ioo Y (2*Y), ENNReal.ofReal (2*d) := by
        rw [setLIntegral_const, Real.volume_Ioo, show 2*Y - Y = Y by ring,
          ENNReal.ofReal_mul (show 0 ≤ 2*d by positivity)]
      _ ≤ ∫⁻ y in Ioo Y (2*Y), m y :=
        setLIntegral_mono' measurableSet_Ioo (fun y hy' => (h y hy').le)
      _ ≤ ∫⁻ y in (univ : Set ℝ), m y := lintegral_mono_set (subset_univ _)
      _ = volume E := by
        rw [Measure.restrict_univ, Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply_symm hE]
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlo.trans ha)
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at ht
  linarith [mul_pos hd hy]

/-- A planar area deficit gives a directed horizontal transition on an
actual line. No regularity or connectedness of the level sets is assumed. -/
theorem horizontal_pair {g : Field} {X Y d : ℝ} (hg : Continuous g) (hx : 0 < X)
    (hy : 0 < Y) (hd : 0 < d) (h0 : ∀ y ∈ Ioo Y (2*Y), g (0,y) = 0)
    (h1 : ∀ y ∈ Ioo Y (2*Y), g (X,y) = 1)
    (ha : volume ((Ioo (0:ℝ) X ×ˢ Ioo Y (2*Y)) ∩ g ⁻¹' Ioo 0 1) ≤ ENNReal.ofReal (d * Y)) :
    ∃ x z y : ℝ, y ∈ Ioo Y (2*Y) ∧ x ∈ Icc 0 X ∧ z ∈ Icc 0 X ∧ x < z ∧
      z-x ≤ 2*d ∧ g (x,y) = 0 ∧ g (z,y) = 1 := by
  let E := (Ioo (0:ℝ) X ×ˢ Ioo Y (2*Y)) ∩ g ⁻¹' Ioo 0 1
  have hE : MeasurableSet E :=
    (measurableSet_Ioo.prod measurableSet_Ioo).inter (hg.measurable measurableSet_Ioo)
  obtain ⟨y, hy', hm⟩ := small_section hE hy hd ha
  have hf : Continuous (fun x : ℝ => g (x,y)) :=
    hg.comp (continuous_id.prodMk continuous_const)
  obtain ⟨x, z, hx', hz, hxz, he, he', ht⟩ := crossing hf hx (h0 y hy') (h1 y hy')
  refine ⟨x, z, y, hy', hx', hz, hxz, ?_, he, he'⟩
  have hs : Ioo x z ⊆ (fun t : ℝ => (t,y)) ⁻¹' E := by
    intro t h
    exact ⟨⟨⟨hx'.1.trans_lt h.1, h.2.trans_le hz.2⟩, hy'⟩, ht t h⟩
  have hh := (measure_mono hs).trans hm
  rw [Real.volume_Ioo] at hh
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hxz.le), ENNReal.toReal_ofReal (by positivity)] at hle

end LogEuler.Plane.Transfer
