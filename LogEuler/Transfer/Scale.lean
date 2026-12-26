/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Radius

/-! Entry inequalities at every prescribed binary scale in a fixed block. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

variable {m n r j k : ℕ}

theorem reach (hr : 0 < r) (hrn : r ≤ n) (hk : k+4*n = 4*m) (hj : j < r)
    {E : ℝ} (he : (2:ℝ)^(r+2) ≤ E) :
    (2:ℝ)^n * (1/2)^(4*m) ≤ width (k+j) ∧ 2*width (k+j) ≤ (1/2)^k ∧
    (1/2)^k + (1/2)^(4*m) ≤ E * width (k+j) ∧
    4*(1/2:ℝ)^(4*m) ≤ E*(1/2)^(4*m+r) := by
  have htwo (x y : ℕ) (h : x ≤ y) : (2:ℝ)^x ≤ 2^y := pow_le_pow_right₀ (by norm_num) h
  have half (x y : ℕ) (h : x ≤ y) : (1/2:ℝ)^y ≤ (1/2)^x :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have hw : width (k+j) = (1/2:ℝ)^(k+j+1) := rfl
  have hx {p q : ℕ} : (2:ℝ)^p * (1/2)^(q+p) = (1/2)^q := by
    rw [pow_add,mul_left_comm,← mul_pow]
    norm_num
  rw [hw]
  refine ⟨?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (half (k+j+1+n) _ (by omega))
      (by positivity : (0:ℝ) ≤ 2^n)).trans_eq hx
  · rw [pow_succ]
    linarith only [half k (k+j) (by omega)]
  · have h := (htwo (j+1+1) (r+2) (by omega)).trans he
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h
      (by positivity : (0:ℝ) ≤ (1/2)^(k+j+1)))
    rw [pow_succ (2:ℝ),mul_comm ((2:ℝ)^(j+1)),mul_assoc,add_assoc k j 1,hx]
    linarith only [half k (4*m) (by omega)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right he
      (by positivity : (0:ℝ) ≤ (1/2)^(4*m+r)))
    rw [pow_add (2:ℝ) r 2,mul_comm ((2:ℝ)^r),mul_assoc,hx]
    norm_num

end LogEuler.Plane.Transfer
