/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Block
public import LogEuler.Feed.Depletion

/-! Selection on the actual squares, away from the singular kernel. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

open Feed

variable {f : Field} {v : ℝ} {k r : ℕ}

theorem selection_mem {z : Point} (hz : selection f v k r z ≠ 0) :
    (∃ j < r, z ∈ square (k+j)) ∧ v ≤ f z ∧ selection f v k r z = f z := by
  unfold selection at hz ⊢
  have h := Set.mem_of_indicator_ne_zero hz
  refine ⟨?_,h.2,indicator_of_mem h f⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp h.1
  obtain ⟨hj',hx⟩ := mem_iUnion.mp hj
  exact ⟨j,Finset.mem_range.mp hj',hx⟩

theorem selection_sign (hv : 0 < v) : agrees (selection f v k r) := by
  intro z
  by_cases hz : selection f v k r z = 0
  · rw [hz,mul_zero]
  obtain ⟨⟨j,_,hx⟩,hy,he⟩ := selection_mem hz
  have hw := width_pos (k+j)
  rw [he]
  exact (mul_pos (mul_pos (hw.trans hx.1.1) (hw.trans hx.2.1)) (hv.trans_le hy)).le

theorem selection_charge (hf : Rapid f) :
    Integrable (selection f v k r) ∧ Measurable (selection f v k r) ∧
    ∃ C, BoundedCharge (selection f v k r) C := by
  have he : MeasurableSet ((⋃ j ∈ Finset.range r, square (k+j)) ∩ f ⁻¹' Ici v) :=
    (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      box_meas _ _).inter (measurableSet_Ici.preimage hf.1.continuous.measurable)
  have hm : Measurable (selection f v k r) := hf.1.continuous.measurable.indicator he
  refine ⟨hf.integrable.indicator he,hm,?_⟩
  obtain ⟨A,hA,h⟩ := amplitude hf
  let L := -log (width (k+r))
  have hw := width_pos (k+r)
  have hl : 0 ≤ L :=
    neg_nonneg.mpr (log_nonpos hw.le ((width_le_half _).trans (by norm_num)))
  have hb := zero_le_one.trans hA
  refine ⟨_,sum_charge (J := 0) (b := fun _ => A) (F := fun _ => ramp L)
    (C := fun _ => 4 * logConst * (1+L)^2) (fun _ => hb) (fun _ => ramp_charge hl) hm ?_⟩
  intro z
  simp only [Finset.sum_const,Finset.card_range,zero_add,one_smul,ramp]
  by_cases hz : selection f v k r z = 0
  · rw [hz,abs_zero]
    positivity
  obtain ⟨⟨j,hj,hz'⟩,_,he'⟩ := selection_mem hz
  have hw' : width (k+r) ≤ ‖z‖ :=
    (width_anti (Nat.add_le_add_left hj.le k)).trans
      (hz'.1.1.le.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_fst_le z)))
  have hh : 1 ≤ exp L * ‖z‖ := by
    rw [show L = -log (width (k+r)) from rfl,exp_neg,exp_log hw,inv_mul_eq_div,
      one_le_div hw]
    exact hw'
  rw [he',min_eq_left hh,mul_one]
  exact h z

end LogEuler.Plane.Transfer
