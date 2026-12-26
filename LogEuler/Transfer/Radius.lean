/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Coarse

/-! Uniform compression on the ball reached by the new material. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

open Saddle
variable {m n k : ℕ} {u : Wind} {f : Field} {θ : History}

theorem radii (hn : 1 ≤ n) (hm : 6*n ≤ m) (hk : k+4*n = 4*m) :
    (1/2:ℝ)^k + (1/2:ℝ)^(4*m) ≤ (1/2:ℝ)^(k-1) ∧
    2^n*(1/2:ℝ)^k ≤ 1 ∧
    2^n*(2^n*(1/2:ℝ)^k) ≤ visibleRadius m (6*n) := by
  have hk' : 1 ≤ k := by omega
  have hsmall : (1/2:ℝ)^(4*m) ≤ (1/2:ℝ)^k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine ⟨?_,?_,?_⟩
  · have h : (1/2:ℝ)^k = (1/2:ℝ)^(k-1)*(1/2) := by
      rw [← pow_succ,Nat.sub_add_cancel hk']
    linarith
  · rw [one_div_pow,mul_one_div,div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [visibleRadius,← mul_assoc,← pow_add,one_div_pow,mul_one_div]
    apply le_of_eq
    rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,← pow_add]
    congr 1
    omega

theorem uniform_rate (hn : 1 ≤ n) (hm : 6*n ≤ m) (hk : k+4*n = 4*m)
    (hgap : 56 * strainConst * (↑(6*n:ℕ):ℝ) ≤ gain * m)
    (he : Edge f ((1/2:ℝ)^k) ((1/2:ℝ)^(4*m)))
    (h : Closed single f (growthTime m n) θ u)
    (hs : ∀ t ∈ Icc 0 (growthTime m n), slope (θ t) ≤ 2^(4*m+2*n))
    (hu : Separates u (growthTime m n) (growthL m))
    (t : ℝ) (ht : t ∈ Icc 0 (growthTime m n)) (x : Point)
    (hx : ‖x‖ ≤ visibleRadius m (6*n)) :
    growthRate m ≤ -(fderiv ℝ (u t) x (1,0)).1 := by
  have hm' : 1 ≤ m := by omega
  have h₀ := middle h he (by positivity) (radii hn hm hk).1 (growthL_pos hm').le
    hu (growth_exp hm' n).le ht (m := m) (by omega) (by omega)
  have hg := h.rapid_at ht
  have hv := (h.2.2.2.2.2 t ht).2.1
  have hM := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 4*m+2*(6*n))
  have hr : 0 < visibleRadius m (6*n) := by unfold visibleRadius; positivity
  have hMR : 1 ≤ (2:ℝ)^(4*m+2*(6*n)) * visibleRadius m (6*n) := by
    rw [visibility_product]
    exact one_le_pow₀ (by norm_num)
  have hA := (h.bound_iff ht zero_le_one).mpr he.2.2.2.2.2.1
  have hh := (hv.strain_window hg hM hr hMR hA (fun z =>
    (hg.le_slope z).trans ((hs t ht).trans
      (pow_le_pow_right₀ (by norm_num) (by omega)))) hx).trans
      (strain_loss m (6*n) (by omega) hm)
  have hB := mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg m)
  unfold growthRate
  linarith only [h₀,hB,(abs_le.mp hh).1]

end LogEuler.Plane.Transfer
