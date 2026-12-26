/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Material

/-! Tracking an entire cell and its left transition through one strain observation. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

open Saddle
variable {T t L D R d a w Y : ℝ} {u : Wind} {f : Field} {θ : History}

/-- The coordinate bounds are needed on the whole preimage, including the
zero-valued particles. The loss of two factors of D is harmless. -/
theorem approach (h : Closed single f T θ u) (ho : OddOdd f)
    (ht : t ∈ Icc 0 T) (hl : 0 ≤ L) (hs : Separates u T L) (hD : exp (L*T) ≤ D)
    (hR : D * (D * a) ≤ R)
    (hc : ∀ s ∈ Icc 0 T, ∀ z : Point, ‖z‖ ≤ R → d ≤ -(fderiv ℝ (u s) z (1,0)).1)
    {X : ℝ → Point} (hp : Characteristic u T X)
    (hx : 0 < (X t).1) (hx' : (X t).1 ≤ a)
    (hy : 0 < (X t).2) (hy' : (X t).2 ≤ a) :
    0 < (X 0).1 ∧ (X 0).1 ≤ D*a ∧
    0 < (X 0).2 ∧ (X 0).2 ≤ D*a ∧ (X t).2 ≤ D*(X 0).2 ∧
    exp (d*t) * (X t).1 ≤ (X 0).1 ∧ (X 0).2 ≤ exp (-(d*t)) * (X t).2 := by
  obtain ⟨h1,h2,_,h3,h4,h5⟩ := h.axis_distortion ho hl hs hp ht
  have he (s : ℝ) (hst : s ≤ T) := (exp_monotone (mul_le_mul_of_nonneg_left hst hl)).trans hD
  have hDp := (exp_pos _).le.trans hD
  have hg := h1.mpr hx
  have hj := h2.mpr hy
  rw [abs_of_pos hx,abs_of_pos hg] at h4
  rw [abs_of_pos hy,abs_of_pos hj] at h3 h5
  have hm := h4.trans (mul_le_mul (he t ht.2) hx' hx.le hDp)
  have hn := h5.trans (mul_le_mul (he t ht.2) hy' hy.le hDp)
  refine ⟨hg,hm,hj,hn,h3.trans (mul_le_mul_of_nonneg_right (he t ht.2) hj.le),
    compression h ho ht hp ?_ hc⟩
  intro s hst
  have hr := Icc_subset_Icc_right ht.2 hst
  obtain ⟨hx0,hy0,hx1,hy1,_⟩ := h.axis_distortion ho hl hs hp hr
  refine ⟨?_,hx0.mp hg,hy0.mp hj⟩
  rw [abs_of_pos hg] at hx1
  rw [abs_of_pos hj] at hy1
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (max_le (hx1.trans (mul_le_mul (he s hr.2) hm hg.le hDp))
    (hy1.trans (mul_le_mul (he s hr.2) hn hj.le hDp))).trans hR

/-- Bounds on every label behind the terminal horizontal section. -/
theorem behind (h : Closed single f T θ u) (he : Edge f a w)
    (ht : t ∈ Icc 0 T) (hl : 0 ≤ L) (hs : Separates u T L) (hD : exp (L*T) ≤ D)
    (hR : D * (D * a) ≤ R) (ha : D*a ≤ 1)
    (hc : ∀ s ∈ Icc 0 T, ∀ z : Point, ‖z‖ ≤ R → d ≤ -(fderiv ℝ (u s) z (1,0)).1)
    (hY : D*w ≤ Y) (hY' : 2*Y ≤ a) (hm : a+w ≤ exp (d*t) * Y)
    {X : ℝ → Point} (hp : Characteristic u T X)
    (hx : 0 < (X t).1) (hx' : (X t).1 ≤ 2*Y)
    (hy : (X t).2 ∈ Ioo Y (2*Y)) :
    (Y ≤ (X t).1 → θ t (X t) = 1) ∧
    (θ t (X t) ∈ Ioo (0:ℝ) 1 → X 0 ∈ Ioo a (a+w) ×ˢ Ioo 0 (exp (-(d*t)) * (2*Y))) := by
  obtain ⟨_,_,_,ho,_,_,hz,h1⟩ := he
  have hDp := (exp_pos _).trans_le hD
  obtain ⟨hx0,hx1,hy0,hy1,hq,hx2,hy2⟩ := approach h ho ht hl hs hD hR hc hp hx
    (hx'.trans hY') (by linarith [hy.1,hy.2]) (hy.2.le.trans hY')
  have hb := le_of_mul_le_mul_left (hY.trans (hy.1.le.trans hq)) hDp
  rw [h.conserved hp ht]
  have hm' (hh : a+w ≤ (X 0).1) : f (X 0) = 1 :=
    h1 _ _ hh (hx1.trans ha) hb (hy1.trans ha)
  refine ⟨fun h => hm' (hm.trans ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans hx2)),
    fun h => ⟨⟨?_,lt_of_not_ge fun hh => h.2.ne (hm' hh)⟩,hy0,?_⟩⟩
  · exact lt_of_not_ge fun hv => h.1.ne' (hz _ _ ((abs_of_pos hx0).trans_le hv))
  · exact hy2.trans_lt (mul_lt_mul_of_pos_left hy.2 (exp_pos _))

end LogEuler.Plane.Transfer
