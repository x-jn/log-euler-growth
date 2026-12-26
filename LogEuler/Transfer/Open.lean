/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Trace
public import LogEuler.Transfer.Sections

/-! Area of the transported edge gives a short transition at every active depth. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

open Saddle
variable {T t L D R d a w : ℝ} {u : Wind} {f : Field} {θ : History}

theorem activate {j : ℕ} (h : Closed single f T θ u) (he : Edge f a w) (hw : 0 < w)
    (ht : t ∈ Icc 0 T) (hl : 0 ≤ L) (hs : Separates u T L) (hD : exp (L*T) ≤ D)
    (hR : D * (D * a) ≤ R) (ha : D*a ≤ 1)
    (hc : ∀ s ∈ Icc 0 T, ∀ z : Point, ‖z‖ ≤ R → d ≤ -(fderiv ℝ (u s) z (1,0)).1)
    (hY : D*w ≤ width j) (hY' : 2*width j ≤ a) (hm : a+w ≤ exp (d*t) * width j)
    {q : ℝ} (hq : 4*w ≤ exp (d*t) * q) :
    Active (θ t) j q := by
  let Y := width j
  have hy : 0 < Y := width_pos j
  obtain ⟨_,_,_,Φ,hf,hv⟩ := Dipole.flow_of_single h
  have hback (z : Point) (hx : 0 < z.1) (hx' : z.1 ≤ 2*Y) (hy' : z.2 ∈ Ioo Y (2*Y)) :
      (Y ≤ z.1 → θ t z = 1) ∧
      (θ t z ∈ Ioo (0:ℝ) 1 → Φ t z 0 ∈ Ioo a (a+w) ×ˢ Ioo 0 (exp (-(d*t)) * (2*Y))) := by
    obtain ⟨hp,he'⟩ := hf.1 t ht z
    have ha' := behind h he ht hl hs hD hR ha hc hY hY' hm hp
    rw [he'] at ha'
    exact ha' hx hx' hy'
  have hp : 0 < q := pos_of_mul_pos_right ((by positivity : 0 < 4*w).trans_le hq) (exp_pos _).le
  constructor
  · intro z hz
    have hz' : z ∈ Ioo Y (2*Y) ×ˢ Ioo Y (2*Y) := hz
    exact (hback z (hy.trans hz'.1.1) hz'.1.2.le hz'.2).1 hz'.1.1.le
  · have h0 (y : ℝ) (_ : y ∈ Ioo Y (2*Y)) : θ t (0,y) = 0 :=
      (h.parity unique_single he.2.2.2.1 ht).1.vanish (by simp)
    have h1 (y : ℝ) (hy' : y ∈ Ioo Y (2*Y)) : θ t (Y,y) = 1 :=
      (hback _ hy (by dsimp; linarith) hy').1 le_rfl
    let E := (Ioo (0:ℝ) Y ×ˢ Ioo Y (2*Y)) ∩ θ t ⁻¹' Ioo 0 1
    have hg := (h.rapid_at ht).1.continuous
    have hE : MeasurableSet E :=
      (measurableSet_Ioo.prod measurableSet_Ioo).inter (hg.measurable measurableSet_Ioo)
    have hsub : (fun z => Φ t z 0) '' E ⊆ Ioo a (a+w) ×ˢ Ioo 0 (exp (-(d*t)) * (2*Y)) := by
      rintro _ ⟨z,hz,rfl⟩
      exact (hback _ hz.1.1.1 (hz.1.1.2.trans_le (by linarith)).le hz.1.2).2 hz.2
    have hvol : volume E ≤ ENNReal.ofReal (q/2 * Y) := by
      rw [← hv t ht 0 ⟨le_rfl,h.1.le⟩ E hE]
      refine (measure_mono hsub).trans ?_
      rw [Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo,
        sub_zero,add_sub_cancel_left,← ENNReal.ofReal_mul hw.le]
      apply ENNReal.ofReal_le_ofReal
      rw [exp_neg]
      field_simp
      linarith only [hq]
    have hp' := horizontal_pair hg hy hy (half_pos hp) h0 h1 hvol
    rwa [mul_div_cancel₀ _ two_ne_zero] at hp'

end LogEuler.Plane.Transfer
