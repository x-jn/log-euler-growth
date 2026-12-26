/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Compare

/-! Balancing an axis cutoff against the classical logarithmic slope. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

variable {G L w : ℝ}

theorem coarse (h : 1 ≤ L) (hh : L ≤ G) (hw : 1 ≤ w) :
    (1+L)^2 ≤ 32 * (4+w)^2 * G * L := by
  have hu : 4 ≤ 32 * (4+w)^2 := by nlinarith
  have hG : 0 < G := by linarith
  have hL : 0 < L := by linarith
  calc
    _ ≤ (2*L)^2 := by gcongr; linarith
    _ = 4 * L * L := by ring
    _ ≤ _ := by gcongr

theorem tail_gain {b : ℝ} (hp : 0 < b) (hL : 1 ≤ L) (hr : b⁻¹^4 ≤ L) :
    exp (-(b*√L)) * L ≤ 24 := by
  have h := zero_lt_one.trans_le hL
  have he := Real.pow_div_factorial_le_exp (b * √L) (by positivity) 4
  norm_num at he
  rw [mul_pow, show (√L)^4 = L^2 by rw [show (4:ℕ) = 2*2 by norm_num, pow_mul,sq_sqrt h.le]] at he
  rw [inv_pow,inv_le_iff_one_le_mul₀ (by positivity)] at hr
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  linarith only [he, mul_le_mul_of_nonneg_right hr h.le]

theorem fine {τ : ℝ} (ht : 0 ≤ τ) (hk : τ * L ≤ 24) (h : 1 ≤ G) (hh : G ≤ L) (hw : 0 < w) :
    (1+ (G + w*√L))^2 + τ * (1+ (√L + (L + (G + w*√L))))^2 ≤
      32 * (4+w)^2 * G * L := by
  have hG : 0 < G := by linarith
  have hl : 1 ≤ L := h.trans hh
  have hl' := zero_lt_one.trans_le hl
  have hx : 0 < √L := sqrt_pos.mpr hl'
  have hv := sq_sqrt hl'.le
  have hxl : √L ≤ L := by nlinarith
  have h01 : 1 ≤ G*L := one_le_mul_of_one_le_of_one_le h hl
  have h02 : L ≤ G*L := le_mul_of_one_le_left hl'.le h
  have h03 := mul_le_mul_of_nonneg_left hh hG.le
  have hb : (1+(G+w*√L))^2 ≤ 3 * (4+w)^2 * G * L := by
    have hu : (1+(G+w*√L))^2 ≤ 3 * (1 + G*G + w^2*L) := by
      nlinarith only [sq_nonneg (1-G), sq_nonneg (G-w*√L), sq_nonneg (1-w*√L),
        congrArg (fun t => w^2*t) hv]
    have hw' := mul_le_mul_of_nonneg_right
      (show 2+w^2 ≤ (4+w)^2 by nlinarith) (by positivity : 0 ≤ G*L)
    linarith only [hu,h01,h03,hw',mul_le_mul_of_nonneg_left h02 (sq_nonneg w)]
  have hc : τ * (1+(√L + (L + (G+w*√L))))^2 ≤ 24 * (4+w)^2 * G * L := by
    have hsq : 1+(√L + (L + (G+w*√L))) ≤ (4+w)*L := by
      linarith only [hxl,hl,hh,mul_le_mul_of_nonneg_left hxl hw.le]
    calc
      _ ≤ τ * ((4+w)*L)^2 := by gcongr
      _ = (τ * L) * (4+w)^2 * L := by ring
      _ ≤ 24 * (4+w)^2 * L := by gcongr
      _ ≤ 24 * (4+w)^2 * G * L := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h) hl'.le
  linarith only [hb,hc,show 0 ≤ (4+w)^2 * G * L by positivity]

end LogEuler.Plane.Feed

