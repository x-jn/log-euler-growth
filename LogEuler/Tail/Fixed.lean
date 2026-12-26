/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Tail.Contraction
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Normed

/-! The Picard iterates converge uniformly, including on the unbounded spatial
domain. Their limit is the unique continuous solution of the trajectory
integral equation with displacement at most one on the slab. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace LogEuler.Plane.Picard.Tail

variable {K : Kernel} {f : Field} {τ M : ℝ} {P Q : Map}
  {r : ℝ} {p : Space}

private theorem iter_increment (h : Admissible K f τ M) (n : ℕ) :
    ∀ r ∈ unit, ∀ p ∈ tube,
      ‖iter K f τ n r p - iter K f τ (n+1) r p‖ ≤ (1/16 : ℝ) * (1/2)^n := by
  induction n with
  | zero =>
    intro r hr p hp
    have hs := Perturbation.step_close h (iter_close h 0) hr hp
    rw [norm_sub_rev]
    simpa only [iter, pow_zero, mul_one] using hs
  | succ n ih =>
    intro r hr p hp
    have hm := Perturbation.step_cmp h (iter_cts h n) (iter_close h n)
      (iter_cts h (n+1)) (iter_close h (n+1))
      (iter_control h n) (A := 1 / 16 * (1/2)^n) (by positivity) ih r hr p hp
    rw [pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
    simpa only [iter] using hm

private theorem iter_dist (h : Admissible K f τ M) (hr : r ∈ unit) (hp : p ∈ tube) (n : ℕ) :
    dist (iter K f τ n r p) (iter K f τ (n+1) r p) ≤ (1/16 : ℝ) * (1/2)^n := by
  rw [dist_eq_norm]
  exact iter_increment h n r hr p hp

private def trajectory (K : Kernel) (f : Field) (τ : ℝ) : Map :=
  fun r p => limUnder atTop (fun n => iter K f τ n r p)

private theorem trajectory_tendsto (h : Admissible K f τ M) (hr : r ∈ unit) (hp : p ∈ tube) :
    Tendsto (fun n => iter K f τ n r p) atTop (𝓝 (trajectory K f τ r p)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) (1/16) (by norm_num) (iter_dist h hr hp)))

private def residual (n : ℕ) : ℝ := 1/16 * (1/2)^n / (1 - 1/2)

private theorem residual_tendsto : Tendsto residual atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  unfold residual
  simpa only [zero_div, mul_zero] using
    (h.const_mul (1/16 : ℝ)).div_const (1 - 1/2)

private theorem residual_bound (h : Admissible K f τ M) (n : ℕ) (r : ℝ) (hr : r ∈ unit)
    (p : Space) (hp : p ∈ tube) :
    ‖iter K f τ n r p - trajectory K f τ r p‖ ≤ residual n := by
  rw [← dist_eq_norm]
  exact dist_le_of_le_geometric_of_tendsto (1/2) (1/16) (by norm_num)
    (iter_dist h hr hp) (trajectory_tendsto h hr hp) n

private theorem trajectory_uniform (h : Admissible K f τ M) :
    TendstoUniformlyOn (fun n => Function.uncurry (iter K f τ n))
      (Function.uncurry (trajectory K f τ)) atTop (unit ×ˢ tube) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [residual_tendsto.eventually (gt_mem_nhds hε)] with n hn
  intro x hx
  rw [dist_comm, dist_eq_norm]
  exact (residual_bound h n x.1 hx.1 x.2 hx.2).trans_lt hn

private theorem trajectory_control (h : Admissible K f τ M) : Control (trajectory K f τ) := by
  intro r hr p hp q hq
  exact le_of_tendsto
    ((trajectory_tendsto h hr hp).sub (trajectory_tendsto h hr hq)).norm
    (Eventually.of_forall fun n => iter_control h n r hr p hp q hq)

private theorem trajectory_close (h : Admissible K f τ M) : Close (trajectory K f τ) := by
  intro r hr p hp
  exact le_of_tendsto ((trajectory_tendsto h hr hp).sub tendsto_const_nhds).norm
    (Eventually.of_forall fun n => iter_close h n r hr p hp)

private theorem trajectory_cts (h : Admissible K f τ M) : Cts (trajectory K f τ) :=
  (trajectory_uniform h).continuousOn (Eventually.of_forall (iter_cts h)).frequently

private theorem trajectory_fixed (h : Admissible K f τ M) :
    Fixed K f τ (trajectory K f τ) := by
  intro r hr p hp
  have ha := (tendsto_add_atTop_iff_nat 1).mpr (trajectory_tendsto h hr hp)
  have hc : Tendsto (fun n => residual n / 2) atTop (𝓝 0) := by
    simpa using residual_tendsto.div_const 2
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto (ha.sub tendsto_const_nhds).norm hc ?_
  apply Eventually.of_forall
  intro n
  have hn : 0 ≤ residual n := by unfold residual; positivity
  simpa only [iter] using Perturbation.step_cmp h (iter_cts h n) (iter_close h n)
    (trajectory_cts h) (trajectory_close h)
    (iter_control h n) hn (residual_bound h n) r hr p hp

/-- Uniform convergence holds all the way across the open time slab and the
whole plane. The displacement estimate holds for all intermediate times. -/
theorem fixed_exists_uniform (h : Admissible K f τ M) :
    ∃ P : Map, Cts P ∧ Control P ∧ Fixed K f τ P ∧
      (∀ r ∈ unit, ∀ p ∈ tube, ‖P r p - p.2‖ ≤ 1/16) ∧
      TendstoUniformlyOn (fun n => Function.uncurry (iter K f τ n))
        (Function.uncurry P) atTop (unit ×ˢ tube) := by
  refine ⟨trajectory K f τ, trajectory_cts h, trajectory_control h, trajectory_fixed h,
    ?_, trajectory_uniform h⟩
  intro r hr p hp
  rw [trajectory_fixed h r hr p hp]
  exact Perturbation.step_close h (trajectory_close h) hr hp

theorem fixed_exists (h : Admissible K f τ M) :
    ∃ P : Map, Cts P ∧ Control P ∧ Fixed K f τ P ∧
      Close P ∧
      ∀ r ∈ unit, ∀ p ∈ tube,
        Tendsto (fun n => iter K f τ n r p) atTop (𝓝 (P r p)) := by
  obtain ⟨P,c,lip,hP,b,hu⟩ := fixed_exists_uniform h
  exact ⟨P,c,lip,hP,fun r hr p hp => (b r hr p hp).trans (by norm_num),
    fun r hr p hp => hu.tendsto_at (x := (r,p)) ⟨hr,hp⟩⟩

/-- The basic iteration converges to every continuous fixed point
of displacement at most one, with uniform geometric error. No Lipschitz
hypothesis on this fixed point is needed. -/
theorem iter_error_of_fixed (h : Admissible K f τ M) (c : Cts P) (cp : Close P)
    (fp : Fixed K f τ P) (n : ℕ) :
    ∀ r ∈ unit, ∀ p ∈ tube,
      ‖iter K f τ n r p - P r p‖ ≤ (1/16 : ℝ) * (1/2)^n := by
  induction n with
  | zero =>
    intro r hr p hp
    rw [iter, fp r hr p hp, norm_sub_rev, pow_zero, mul_one]
    exact Perturbation.step_close h cp hr hp
  | succ n ih =>
    intro r hr p hp
    rw [iter, fp r hr p hp, pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
    exact Perturbation.step_cmp h (iter_cts h n) (iter_close h n) c cp (iter_control h n)
      (by positivity) ih r hr p hp

theorem iter_tendsto_of_fixed (h : Admissible K f τ M) (c : Cts P) (cp : Close P)
    (fp : Fixed K f τ P)
    (hr : r ∈ unit) (hp : p ∈ tube) :
    Tendsto (fun n => iter K f τ n r p) atTop (𝓝 (P r p)) := by
  have ht : Tendsto (fun n : ℕ => (1/16:ℝ) * (1/2)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul (1/16 : ℝ)
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun n => dist_nonneg) (fun n => by
    rw [dist_eq_norm]; exact iter_error_of_fixed h c cp fp n r hr p hp) ht

/-- Uniqueness is asserted only on the domain of the integral equation. -/
theorem fixed_unique_on (h : Admissible K f τ M) (cP : Cts P) (cp : Close P)
    (cQ : Cts Q) (cq : Close Q)
    (fp : Fixed K f τ P) (fq : Fixed K f τ Q) :
    ∀ r ∈ unit, ∀ p ∈ tube, P r p = Q r p :=
  fun _ hr _ hp => tendsto_nhds_unique (iter_tendsto_of_fixed h cP cp fp hr hp)
    (iter_tendsto_of_fixed h cQ cq fq hr hp)

end LogEuler.Plane.Picard.Tail
