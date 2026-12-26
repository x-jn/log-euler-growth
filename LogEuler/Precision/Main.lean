/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Precision.Curve
public import LogEuler.Precision.Pin
public import LogEuler.Precision.Glue
public import LogEuler.Precision.Jet
public import LogEuler.Precision.Localize

/-! Two-sided slope histories at every sufficiently large prescribed slope. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Precision

open Steady

theorem backgrounds : Backgrounds := by
  obtain ⟨C,hC,he⟩ := smooth_equilibria
  refine ⟨C+1,by linarith,fun n => ?_⟩
  have hp : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hp' : 1 ≤ (2:ℝ)^(2*n) := one_le_pow₀ (by norm_num)
  have hr : 1 / (2:ℝ)^n ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,one_div_le_one_div_of_le zero_lt_one hp |>.trans_eq (by norm_num)⟩
  obtain ⟨g,hg,hd,hb,ha,hp'',H,hH,hj⟩ := he _ hr
  have heq : C / (1/(2:ℝ)^n)^2 = C * (2:ℝ)^(2*n) := by
    rw [Nat.mul_comm, pow_mul,div_pow,one_pow,one_div,div_inv_eq_mul]
  obtain ⟨D,hD,h⟩ := truncate_jet (M := C * (2:ℝ)^(2*n))
    (one_le_mul_of_one_le_of_one_le hC hp') hr.1 hr.2 hg hd (fun z => (hb z).trans_eq heq)
    ha hp'' hH hj
  refine ⟨D,hD,fun δ hδ => ?_⟩
  obtain ⟨A,⟨⟨hA,hB,hR⟩,hk⟩,hf⟩ := h δ hδ
  refine ⟨A,⟨⟨hA,hB.trans ?_,hR⟩,hk⟩,hf⟩
  rw [add_mul,one_mul]
  exact add_le_add le_rfl hp'

theorem exact_slabs : ExactSlabs :=
  curve_of_backgrounds backgrounds (implant_of_pin pin)

end LogEuler.Plane.Precision
