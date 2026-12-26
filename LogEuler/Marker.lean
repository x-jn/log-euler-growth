/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.AxisGrowth

/-! A marker amplitude can scale with its starting distance from the axis. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace LogEuler.Plane

variable {f : Field} {T L d R b M : ℝ} {θ : History} {u : ℝ → Point → Point}

/-- The transported value is compared with the vertical axis. Only its absolute
size relative to the initial horizontal distance enters the lower bound. -/
theorem Closed.trace_growth_of_abs (h : Closed single f T θ u) (ho : OddOdd f)
    (hb : 0 < b) (hM : 0 ≤ M) (hi : M * b ≤ |f (b,b)|) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x - y‖)
    (he : Real.exp (L * T) * b ≤ R)
    (hd : ∀ t ∈ Icc 0 T, ∀ x : Point, ‖x‖ ≤ R → d ≤ -(fderiv ℝ (u t) x (1, 0)).1) :
    M * Real.exp (d * T) ≤ slope (θ T) := by
  obtain ⟨X, hx, hx0⟩ := h.path hL hu (t := 0) ⟨le_rfl, h.1.le⟩ (b, b)
  have hstay (t : ℝ) (ht : t ∈ Icc 0 T) : ‖X t‖ ≤ R ∧ 0 < (X t).1 := by
    obtain ⟨hf, -, h₁, h₂, -⟩ := h.axis_distortion ho hL hu hx ht
    simp only [hx0, abs_of_pos hb] at hf h₁ h₂
    have hle : Real.exp (L * t) * b ≤ R :=
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL)) hb.le).trans he
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨max_le (h₁.trans hle) (h₂.trans hle), hf.mp hb⟩
  have hc := h.axis_compress ho hx hstay hd
  rw [hx0] at hc
  have ht : T ∈ Icc 0 T := ⟨h.1.le, le_rfl⟩
  have hp := (hstay T ht).2
  have hs := (h.parity unique_single ho ht).1.marker_slope (h.rapid_at ht) (X T)
  rw [h.conserved hx ht, hx0, abs_of_pos hp] at hs
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hc hM).trans (hi.trans hs)

theorem Closed.trace_growth (h : Closed single f T θ u) (ho : OddOdd f)
    (hb : 0 < b) (hM : 0 ≤ M) (hi : M * b ≤ f (b,b)) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x - y‖)
    (he : Real.exp (L * T) * b ≤ R)
    (hd : ∀ t ∈ Icc 0 T, ∀ x : Point, ‖x‖ ≤ R → d ≤ -(fderiv ℝ (u t) x (1, 0)).1) :
    M * Real.exp (d * T) ≤ slope (θ T) :=
  h.trace_growth_of_abs ho hb hM (hi.trans (le_abs_self _)) hL hu he hd

/-- Every sufficiently fine dyadic level stays within the prescribed radius. -/
theorem fine_levels {L T R : ℝ} (hR : 0 < R) :
    ∀ᶠ J : ℕ in atTop, Real.exp (L * T) * (1 / (2 : ℝ)^J) ≤ R := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num)).const_mul (Real.exp (L * T))
  simp only [div_pow, one_pow, mul_zero] at ht
  exact ht.eventually (ge_mem_nhds hR)

theorem fine_level (N : ℕ) {L T R : ℝ} (hR : 0 < R) :
    ∃ J : ℕ, N ≤ J ∧ Real.exp (L * T) * (1 / (2 : ℝ)^J) ≤ R :=
  ((eventually_ge_atTop N).and (fine_levels hR)).exists

end LogEuler.Plane
