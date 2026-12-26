/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Axis
public import LogEuler.Gradient
public import LogEuler.Slope
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
open Set
namespace LogEuler.Plane

/-- The inner corner of the plateau, including its boundary, carries
unit scalar value. This covers level zero as well. -/
theorem plateau_marker (N : ℕ) :
    plateauField N (1 / 2 ^ N, 1 / 2 ^ N) = 1 := by
  have hp : 0 < (2 : ℝ) ^ N := by positivity
  have hb : 1 / (2 : ℝ) ^ N ≤ 1 := by
    rw [div_le_iff₀ hp, one_mul]
    exact one_le_pow₀ (by norm_num)
  have ha : (2 : ℝ) ^ N * (1 / 2 ^ N) = 1 := by field_simp
  have hn : (2 : ℝ) ^ N * (-(1 / 2 ^ N)) ≤ 0 := by rw [mul_neg, ha]; norm_num
  have he : oddProfile N (1 / 2 ^ N) = 1 := by
    rw [oddProfile, halfProfile, halfProfile, Nat.cast_ofNat, Real.smoothTransition.one_of_one_le ha.ge,
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 1 / (2 : ℝ) ^ N),
      Real.smoothTransition.zero_of_nonpos hn, zero_mul, sub_zero, mul_one]
  simp only [plateauField, he, mul_one]

/-- The scalar at a marker is controlled by the distance to the vertical
axis and the actual spatial derivative supremum. -/
theorem OddOdd.marker_slope {g : Field} (ho : OddOdd g) (hg : Rapid g) (z : Point) :
    |g z| ≤ slope g * |z.1| := by
  let a : Point := (0, z.2)
  have ha : g a = 0 := ho.vanish (by simp [a])
  have hs := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hg.1.differentiable (by simp) x) (fun x _ => hg.le_slope x)
    (mem_univ a) (mem_univ z)
  rw [ha, sub_zero, Real.norm_eq_abs] at hs
  simpa [Prod.norm_def, a] using hs

/-- A controlled Lipschitz distortion keeps the inner marker inside the
strain region. The horizontal compression lower bound then transfers to
the terminal scalar gradient on the same smooth solution. -/
theorem Closed.marker_growth {N n : ℕ} {T L d : ℝ} {θ : History} {u : ℝ → Point → Point}
    (h : Closed single (plateauField N) T θ u) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x - y‖)
    (he : Real.exp (L * T) ≤ (2 : ℝ) ^ n)
    (hd : ∀ t ∈ Icc 0 T, ∀ x : Point, ‖x‖ ≤ (2 : ℝ) ^ n / 2 ^ N →
      d ≤ -(fderiv ℝ (u t) x (1, 0)).1) :
    (2 : ℝ) ^ N * Real.exp (d * T) ≤ slope (θ T) := by
  let b := 1 / (2 : ℝ) ^ N
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨X, hx, hx0⟩ := h.path hL hu (t := 0) ⟨le_rfl, h.1.le⟩ (b, b)
  have hstay (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖X t‖ ≤ (2 : ℝ) ^ n / 2 ^ N ∧ 0 < (X t).1 := by
    obtain ⟨hf, -, h₁, h₂, -⟩ := h.axis_distortion (plateau_odd N) hL hu hx ht
    simp only [hx0, abs_of_pos hb] at hf h₁ h₂
    have hle : Real.exp (L * t) * b ≤ (2 : ℝ) ^ n / 2 ^ N := by
      have he' := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL)).trans he
      simpa only [b, ← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_right he' hb.le
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨max_le (h₁.trans hle) (h₂.trans hle), hf.mp hb⟩
  have hc := h.axis_compress (plateau_odd N) hx hstay hd
  rw [hx0] at hc
  have ht : T ∈ Icc 0 T := ⟨h.1.le, le_rfl⟩
  have hp := (hstay T ht).2
  have hs := (h.parity unique_single (plateau_odd N) ht).1.marker_slope (h.rapid_at ht) (X T)
  rw [h.conserved hx ht, hx0, plateau_marker N, abs_one, abs_of_pos hp] at hs
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (2 : ℝ) ^ N)).trans
    ((show (2 : ℝ) ^ N * b = 1 by unfold b; field_simp).trans_le hs)

end LogEuler.Plane
