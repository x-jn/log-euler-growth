/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Stability.Core

/-! Small amplitudes give uniformly small velocity Lipschitz constants
on sets of data with a common scalar gradient bound. -/
@[expose] public section
noncomputable section
open Real Filter
open scoped Topology
namespace LogEuler.Plane

/-- Polynomial growth of the rate on the logarithmic scale is sufficient.
The scale `M = exp (L-1)` compensates the amplitude `B/M` exactly in the
scalar gradient hypothesis. -/
theorem LipEstimate.lip_small {m P : ℝ → ℝ} (he : LipEstimate m P) {a : ℝ}
    (hP : ∀ L : ℝ, 1 ≤ L → P L ≤ L^a) : LipSmall m := by
  obtain ⟨C,hC,h⟩ := he
  intro B ε hB hε
  have hB' := zero_lt_one.trans_le hB
  have ht : Tendsto (fun L : ℝ => C * B * exp 1 * (L^a * exp (-L))) atTop (𝓝 0) := by
    simpa only [neg_one_mul, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a 1 zero_lt_one).const_mul (C * B * exp 1)
  obtain ⟨L,hL,hl⟩ := ((eventually_ge_atTop (1:ℝ)).and (ht.eventually (gt_mem_nhds hε))).exists
  let M := exp (L-1)
  have hM : 0 < M := exp_pos _
  have hM' : 1 ≤ M := one_le_exp_iff.mpr (sub_nonneg.mpr hL)
  have hA : 0 < B/M := div_pos hB' hM
  have hlog : 1 + log M = L := by unfold M; rw [log_exp]; ring
  have hsmall : C * (B/M) * P (1 + log M) ≤ ε := by
    rw [hlog]
    calc
      _ ≤ C * (B/M) * L^a := mul_le_mul_of_nonneg_left (hP L hL) (mul_pos hC hA).le
      _ = C * B * exp 1 * (L^a * exp (-L)) := by
        unfold M
        rw [exp_sub, exp_neg, div_eq_mul_inv B, inv_div]
        ring
      _ ≤ _ := le_of_lt hl
  refine ⟨B/M,hA,?_⟩
  intro f u hv hf h0 h1 x y
  have hd : ∀ z, ‖fderiv ℝ f z‖ ≤ B/M * M := by
    rw [div_mul_cancel₀ B hM.ne']
    exact hf.slope_le_iff.mp h1
  exact (h hv hf (B/M) M hA hM' h0 hd x y).trans
    (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))

theorem log_lip_small {p : ℝ} (hp : 0 < p) : LipSmall (logPower p) :=
  (logPower_estimate hp).lip_small (a := 1+p) (fun _ _ => le_rfl)

theorem double_lip_small {p : ℝ} (hp : 0 < p) : LipSmall (doublePower p) := by
  apply (doublePower_estimate hp).lip_small (a := 1+p)
  intro L hL
  have hL' := zero_lt_one.trans_le hL
  have hlog := log_nonneg hL
  unfold Higher.doubleLevel
  rw [rpow_add hL', rpow_one]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
    (by linarith [log_le_sub_one_of_pos hL']) hp.le) hL'.le

end LogEuler.Plane
