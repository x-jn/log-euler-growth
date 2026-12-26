/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Contents
public import LogEuler.Transfer.Subtract
public import LogEuler.Transfer.AreaForce
public import LogEuler.Transfer.Carry

/-! A signed source in the exact Fourier strain of a single classical solution. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

open Saddle

theorem delivery : Delivery single := by
  intro f θ u T a b v h ho ha hab hb hv n F hF k r _hr hs hd
  have hbt : b ∈ Icc 0 T := ⟨ha.trans hab,hb⟩
  have hr := h.rapid_at hbt
  have hbad := (retention h ho ha hab hb F hF _ measurableSet_Iio).trans hd
  have hcontent := fun j hj => selected_content hr hv (k := k) hj (hs j hj) hbad
  obtain ⟨hi,hm,_,hc⟩ := selection_charge (k := k) (r := r) (v := v) hr
  have hd' := split_of_charge hr (h.2.2.2.2.2 b hbt).2.1 hm hc
  exact ⟨hd',hcontent,force (by positivity) hi hd'.2.1 (selection_sign hv) hcontent⟩

/-- For a signed solution the complement can have either sign. On
quadrant-sign solutions it adds a nonnegative contribution. -/
theorem Split.actual {g : Field} {w : Point → Point} {k r : ℕ} {v : ℝ}
    (hs : agrees g) (hd : Split g (selection g v k r) w) :
    (∫ p in mixDomain, mixtureValue (selection g v k r) p) ≤
       -(fderiv ℝ w 0 (1,0)).1 := by
  have hgood : agrees (g - selection g v k r) := by
    intro z
    rw [Pi.sub_apply]
    by_cases hz : selection g v k r z = 0
    · rw [hz,sub_zero]
      exact hs z
    rw [(selection_mem hz).2.2,sub_self,mul_zero]
  rw [hd.2.2.2]
  apply le_add_of_nonneg_right
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp using hgood.mixture_nonneg hp

end LogEuler.Plane.Transfer
