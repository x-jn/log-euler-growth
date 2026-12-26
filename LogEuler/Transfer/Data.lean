/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Edge

/-! A smooth even cutoff opens a vertical strip of arbitrary half-width.
Translating the edges leaves the cost of the transition uniformly bounded. -/
@[expose] public section
noncomputable section
open Real Set
open scoped ContDiff NNReal
namespace LogEuler.Plane.Transfer

private def gate (N : ℕ) (a : ℝ) (z : Point) : ℝ :=
  smoothTransition ((2 : ℝ)^N * (z.1 - a)) +
    smoothTransition ((2 : ℝ)^N * (-z.1 - a))

private theorem gate_smooth (N : ℕ) (a : ℝ) : ContDiff ℝ ∞ (gate N a) := by
  unfold gate
  fun_prop

/-- At most one summand can contribute. The absolute value formula
is used only for range and difference estimates. -/
private theorem gate_eq (N : ℕ) {a : ℝ} (ha : 0 < a) (z : Point) :
    gate N a z = smoothTransition ((2 : ℝ)^N * (|z.1| - a)) := by
  unfold gate
  rcases le_total 0 z.1 with h | h
  · have hz : (2 : ℝ)^N * (-z.1 - a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    rw [abs_of_nonneg h, smoothTransition.zero_of_nonpos hz, add_zero]
  · have hz : (2 : ℝ)^N * (z.1 - a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    rw [abs_of_nonpos h, smoothTransition.zero_of_nonpos hz, zero_add]

private theorem gate_range (N : ℕ) {a : ℝ} (ha : 0 < a) (z : Point) :
    gate N a z ∈ Icc (0 : ℝ) 1 := by
  rw [gate_eq N ha]
  exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

private theorem gate_gradient :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (N : ℕ) (a : ℝ), 0 < a →
      ∀ z, ‖fderiv ℝ (gate N a) z‖ ≤ D * 2^N := by
  have h : ContDiffOn ℝ 1 smoothTransition (Icc 0 1) := smoothTransition.contDiff.contDiffOn
  obtain ⟨D, hD⟩ := h.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hl : LipschitzWith D smoothTransition := by
    simpa only [mul_one, Function.comp_def, domRestrict_apply, smoothTransition.projIcc] using
      hD.to_restrict.comp (LipschitzWith.projIcc zero_le_one)
  refine ⟨D, D.coe_nonneg, fun N a ha z => ?_⟩
  have hg : LipschitzWith (D * 2^N) (gate N a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [gate_eq N ha, gate_eq N ha]
    refine (hl.dist_le_mul _ _).trans ?_
    rw [Real.dist_eq, ← mul_sub, sub_sub_sub_cancel_right, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2^N), dist_eq_norm]
    push_cast
    rw [mul_assoc]
    have hd : abs (|x.1| - |y.1|) ≤ ‖x - y‖ :=
      (abs_norm_sub_norm_le x.1 y.1).trans (norm_fst_le (x - y))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity)) D.coe_nonneg
  simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := z) hg

private theorem gated_edge (N : ℕ) {a : ℝ} (ha : 0 < a) :
    Edge (plateauField N * gate N a) a ((1 / 2 : ℝ)^N) := by
  have hc : HasCompactSupport (plateauField N * gate N a) := (plateau_compact N).mul_right
  refine ⟨rapid_of_smooth_compact ((plateau_smooth N).mul (gate_smooth N a)) hc,
    hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply plateau_support N
    intro he
    exact hz (by rw [Pi.mul_apply, he, zero_mul])
  · intro x y
    obtain ⟨hx, hy⟩ := plateau_odd N x y
    simp only [Pi.mul_apply, hx, hy, gate_eq N ha, abs_neg, neg_mul, and_self]
  · intro z
    rw [Pi.mul_apply, ← mul_assoc]
    exact mul_nonneg (plateau_agrees N z) (gate_range N ha z).1
  · intro z
    rw [Pi.mul_apply, abs_mul, abs_of_nonneg (gate_range N ha z).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (gate_range N ha z).2).trans (plateau_abs N z)
  · intro x y hx
    have hz : (2 : ℝ)^N * (|x| - a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx)
    simp only [Pi.mul_apply, gate_eq N ha, smoothTransition.zero_of_nonpos hz, mul_zero]
  · intro x y hx hx' hy hy'
    have hx₀ : (1 / 2 : ℝ)^N ≤ x := (le_add_of_nonneg_left ha.le).trans hx
    have hpos : 0 ≤ x := (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ)^N).trans hx₀
    have hs : (1 / 2 : ℝ)^N ≤ x - a := by linarith
    rw [div_pow, one_pow, div_le_iff₀ (by positivity), mul_comm] at hs
    simp only [Pi.mul_apply, gate_eq N ha, abs_of_nonneg hpos, smoothTransition.one_of_one_le hs,
      plateauField, oddProfile_plateau hx₀ hx', oddProfile_plateau hy hy', one_mul]

/-- A single derivative constant works for every strip width and every
dyadic transition scale, including level zero. -/
theorem data :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (a : ℝ), 0 < a →
      ∃ f : Field, Edge f a ((1 / 2 : ℝ)^N) ∧ slope f ≤ C * 2^N := by
  obtain ⟨B, hB, hb⟩ := plateau_gradient_upper
  obtain ⟨D, hD, hd⟩ := gate_gradient
  refine ⟨D + B + 1, by linarith, fun N a ha =>
    ⟨plateauField N * gate N a, gated_edge N ha, slope_le fun z => ?_⟩⟩
  rw [fderiv_mul ((plateau_smooth N).differentiable (by simp) z)
    ((gate_smooth N a).differentiable (by simp) z)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (gate_range N ha z).1]
  refine (add_le_add
    ((mul_le_of_le_one_left (norm_nonneg _) (plateau_abs N z)).trans (hd N a ha z))
    ((mul_le_of_le_one_left (norm_nonneg _) (gate_range N ha z).2).trans (hb N z))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end LogEuler.Plane.Transfer
