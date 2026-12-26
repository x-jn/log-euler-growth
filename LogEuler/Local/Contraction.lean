/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Local.Core
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Uniform bounds for backward trajectories on the open time slab.
Each step keeps the same two-point Lipschitz constant. Its dependence on
the preceding trajectory is strictly contractive in the uniform norm. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Picard

variable {K : Kernel} {f : Field} {τ M : ℝ} {P Q : Map}
  {r s : ℝ} {p q : Space}

namespace Perturbation

private theorem positive_bound (h : Ready K f τ M) : 0 ≤ M :=
  zero_le_one.trans h.2.2.2.1

private theorem pair_continuous (c : Cts P) (hr : r ∈ unit) :
    ContinuousOn (P r) tube := by
  exact ContinuousOn.comp (f := fun p => (r, p)) (g := Function.uncurry P) c
    (by fun_prop) (fun _ hp => ⟨hr, hp⟩)

private theorem inner_continuous (c : Cts P) (hp : p ∈ tube) (z : Point) :
    ContinuousOn (fun a => inner P a z p) unit := by
  have ha : ContinuousOn (fun a => P a p) unit :=
    ContinuousOn.comp (f := fun a => (a, p)) (g := Function.uncurry P) c
      (by fun_prop) (fun _ h => ⟨h, hp⟩)
  exact ContinuousOn.prodMk (by fun_prop) (ha.sub continuousOn_const)

private theorem density_z (h : Ready K f τ M) (c : Cts P)
    {a : ℝ} (ha : a ∈ unit) (hp : p ∈ tube) :
    Continuous (fun z => density f P a z p) := by
  have h0 := pair_continuous c zero_mem
  apply h.2.1.1.continuous.comp
  exact h0.comp_continuous (f := fun z => inner P a z p)
    (by unfold inner; fun_prop) (fun _ => tube_mul ha hp _)

private theorem density_a (h : Ready K f τ M) (c : Cts P)
    (hp : p ∈ tube) (z : Point) :
    ContinuousOn (fun a => density f P a z p) unit := by
  exact h.2.1.1.continuous.comp_continuousOn
    ((pair_continuous c zero_mem).comp (inner_continuous c hp z)
      (fun _ ha => tube_mul ha hp _))

private theorem density_bound (h : Ready K f τ M) (a : ℝ) (z : Point) :
    ‖density f P a z p‖ ≤ M := by
  rw [Real.norm_eq_abs]
  exact h.2.2.2.2.2.1 _

private theorem force_integrable (h : Ready K f τ M) (c : Cts P)
    {a : ℝ} (ha : a ∈ unit) (hp : p ∈ tube) :
    Integrable (fun z => density f P a z p • K z) :=
  h.1.bdd_smul M (density_z h c ha hp).aestronglyMeasurable
    (Eventually.of_forall (density_bound h a))

theorem force_continuous (h : Ready K f τ M) (c : Cts P) (hp : p ∈ tube) :
    ContinuousOn (fun a => ∫ z, density f P a z p • K z) unit := by
  apply continuousOn_of_dominated (bound := fun z => M * ‖K z‖)
  · exact fun _ ha => (force_integrable h c ha hp).aestronglyMeasurable
  · intro a _
    exact Eventually.of_forall fun z => (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_right (density_bound h a z) (norm_nonneg _))
  · exact h.1.norm.const_mul M
  · exact Eventually.of_forall fun z => (density_a h c hp z).smul continuousOn_const

private theorem force_bound (h : Ready K f τ M) (a : ℝ) :
    ‖∫ z, density f P a z p • K z‖ ≤ M^2 := by
  calc
    _ ≤ ∫ z, M * ‖K z‖ := norm_integral_le_of_norm_le (h.1.norm.const_mul M)
      (Eventually.of_forall fun z => (norm_smul_le _ _).trans
        (mul_le_mul_of_nonneg_right (density_bound h a z) (norm_nonneg _)))
    _ = M * size K := integral_const_mul _ _
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left h.2.2.2.2.1 (positive_bound h)

private theorem slice_subset (hr : r ∈ unit) : Icc r 1 ⊆ unit :=
  Icc_subset_Icc hr.1 le_rfl

private theorem norm_slice {F : ℝ → Point} (hr : r ∈ unit)
    {A : ℝ} (ha : 0 ≤ A) (hF : ∀ a ∈ unit, ‖F a‖ ≤ A) :
    ‖∫ a in Icc r 1, F a‖ ≤ A := by
  have hlen : volume.real (Icc r 1) ≤ 1 := by
    rw [Real.volume_real_Icc]
    exact max_le (sub_le_self _ hr.1) zero_le_one
  exact (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ := volume))
    (fun _ hm => hF _ (slice_subset hr hm))).trans (mul_le_of_le_one_right ha hlen)

theorem average_bound (h : Ready K f τ M) (hr : r ∈ unit) :
    ‖average K f P r p‖ ≤ M^2 :=
  norm_slice hr (sq_nonneg _) (fun a _ => force_bound h a)

theorem average_diff (h : Ready K f τ M)
    (cP : Cts P) (cQ : Cts Q) (hr : r ∈ unit) (hp : p ∈ tube) (hq : q ∈ tube)
    {A : ℝ} (ha : 0 ≤ A)
    (hd : ∀ a ∈ unit, ∀ z, ‖density f P a z p - density f Q a z q‖ ≤ A) :
    ‖average K f P r p - average K f Q r q‖ ≤ A * M := by
  unfold average
  rw [← integral_sub ((force_continuous h cP hp).mono (slice_subset hr)).integrableOn_Icc
    ((force_continuous h cQ hq).mono (slice_subset hr)).integrableOn_Icc]
  apply norm_slice hr (mul_nonneg ha (positive_bound h))
  intro a ha'
  rw [← integral_sub (force_integrable h cP ha' hp) (force_integrable h cQ ha' hq)]
  calc
    _ ≤ ∫ z, A * ‖K z‖ := by
      apply norm_integral_le_of_norm_le (h.1.norm.const_mul A)
      exact Eventually.of_forall fun z => by
        rw [← sub_smul, norm_smul]
        exact mul_le_mul_of_nonneg_right (hd a ha' z) (norm_nonneg _)
    _ = A * size K := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h.2.2.2.2.1 ha

private theorem inner_dist (lip : Control P) {a : ℝ} (ha : a ∈ unit)
    (hp : p ∈ tube) (hq : q ∈ tube) (z : Point) :
    ‖inner P a z p - inner P a z q‖ ≤ 2 * ‖p-q‖ := by
  rw [Prod.norm_def]
  apply max_le
  · change ‖a * p.1 - a * q.1‖ ≤ _
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg ha.1]
    exact mul_le_mul (ha.2.trans (by norm_num)) (norm_fst_le (p-q))
      (norm_nonneg _) (by norm_num)
  · change ‖P a p - z - (P a q - z)‖ ≤ _
    rw [sub_sub_sub_cancel_right]
    exact lip a ha p hp q hq

theorem average_lip (h : Ready K f τ M) (c : Cts P) (lip : Control P)
    (hr : r ∈ unit) (hp : p ∈ tube) (hq : q ∈ tube) :
    ‖average K f P r p - average K f P r q‖ ≤ 4 * M^2 * ‖p - q‖ := by
  have hn := positive_bound h
  rw [show 4 * M^2 * ‖p - q‖ = M * (2 * (2 * ‖p-q‖)) * M by ring]
  refine average_diff h c c hr hp hq (by positivity) ?_
  intro a ha z
  rw [Real.norm_eq_abs]
  exact (h.2.2.2.2.2.2.1 _ _).trans (mul_le_mul_of_nonneg_left
    ((lip 0 zero_mem _ (tube_mul ha hp _) _ (tube_mul ha hq _)).trans
      (mul_le_mul_of_nonneg_left (inner_dist lip ha hp hq z) (by norm_num))) hn)

theorem average_cmp (h : Ready K f τ M) (cP : Cts P) (cQ : Cts Q) (lip : Control P)
    (hr : r ∈ unit) (hp : p ∈ tube) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ a ∈ unit, ∀ y ∈ tube, ‖P a y - Q a y‖ ≤ A) :
    ‖average K f P r p - average K f Q r p‖ ≤ 3 * M^2 * A := by
  have hn := positive_bound h
  rw [show 3 * M^2 * A = M * (2 * A + A) * M by ring]
  refine average_diff h cP cQ hr hp hp (by positivity) ?_
  intro a ha' z
  have hP : inner P a z p ∈ tube := tube_mul ha' hp _
  have hQ : inner Q a z p ∈ tube := tube_mul ha' hp _
  have hD : ‖inner P a z p - inner Q a z p‖ ≤ A := by
    rw [Prod.norm_def]
    apply max_le
    · change ‖a * p.1 - a * p.1‖ ≤ A
      simpa using ha
    · change ‖P a p - z - (Q a p - z)‖ ≤ _
      rw [sub_sub_sub_cancel_right]
      exact hb a ha' p hp
  rw [Real.norm_eq_abs]
  refine (h.2.2.2.2.2.2.1 _ _).trans (mul_le_mul_of_nonneg_left ?_ hn)
  calc
    _ ≤ ‖P 0 (inner P a z p) - P 0 (inner Q a z p)‖ +
        ‖P 0 (inner Q a z p) - Q 0 (inner Q a z p)‖ := by
      simp only [← dist_eq_norm]; exact dist_triangle _ _ _
    _ ≤ _ := add_le_add ((lip 0 zero_mem _ hP _ hQ).trans
      (mul_le_mul_of_nonneg_left hD (by norm_num))) (hb 0 zero_mem _ hQ)

private theorem scaled_time (h : Ready K f τ M) (hp : p ∈ tube) :
    ‖τ * p.1‖ ≤ τ := by
  rw [norm_mul, Real.norm_of_nonneg h.2.2.1.le, Real.norm_eq_abs]
  exact mul_le_of_le_one_right h.2.2.1.le (abs_lt.mpr hp.1).le

theorem step_close (h : Ready K f τ M) (hr : r ∈ unit) (hp : p ∈ tube) :
    ‖step K f τ P r p - p.2‖ ≤ 1 / 16 := by
  unfold step
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul]
  exact (mul_le_mul (scaled_time h hp) (average_bound h hr) (norm_nonneg _) h.2.2.1.le).trans
    h.2.2.2.2.2.2.2

theorem step_cmp (h : Ready K f τ M) (cP : Cts P) (cQ : Cts Q) (lip : Control P)
    {A : ℝ} (ha : 0 ≤ A) (hb : ∀ a ∈ unit, ∀ y ∈ tube, ‖P a y - Q a y‖ ≤ A)
    (r : ℝ) (hr : r ∈ unit) (p : Space) (hp : p ∈ tube) :
    ‖step K f τ P r p - step K f τ Q r p‖ ≤ A / 2 := by
  unfold step
  rw [sub_sub_sub_cancel_left, norm_sub_rev, ← smul_sub, norm_smul]
  calc
    _ ≤ τ * (3 * M^2 * A) :=
      mul_le_mul (scaled_time h hp) (average_cmp h cP cQ lip hr hp ha hb)
        (norm_nonneg _) h.2.2.1.le
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h.2.2.2.2.2.2.2 ha]

theorem average_time (h : Ready K f τ M) (c : Cts P)
    (hr : r ∈ unit) (hs : s ∈ unit) (hp : p ∈ tube) :
    ‖average K f P r p - average K f P s p‖ ≤ M^2 * ‖r - s‖ := by
  have hc := force_continuous h c hp
  have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hc.mono (uIcc_subset_Icc hr hs)).intervalIntegrable)
    ((hc.mono (uIcc_subset_Icc hs one_mem)).intervalIntegrable)
  unfold average
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hr.2, ← intervalIntegral.integral_of_le hs.2,
    ← hsum, add_sub_cancel_right, norm_sub_rev, Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun a _ => force_bound h a)

theorem average_cts (h : Ready K f τ M) (c : Cts P) (lip : Control P) :
    Cts (average K f P) := by
  apply LipschitzOnWith.continuousOn (K := ⟨5 * M^2, by positivity⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm]
  change ‖average K f P x.1 x.2 - average K f P y.1 y.2‖ ≤ 5 * M^2 * ‖x-y‖
  calc
    _ ≤ ‖average K f P x.1 x.2 - average K f P y.1 x.2‖ +
        ‖average K f P y.1 x.2 - average K f P y.1 y.2‖ := by
      simp only [← dist_eq_norm]; exact dist_triangle _ _ _
    _ ≤ M^2 * ‖x-y‖ + 4 * M^2 * ‖x-y‖ :=
      add_le_add ((average_time h c hx.1 hy.1 hx.2).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (x-y)) (sq_nonneg _)))
        ((average_lip h c lip hy.1 hx.2 hy.2).trans
          (mul_le_mul_of_nonneg_left (norm_snd_le (x-y)) (by positivity)))
    _ = _ := by ring

theorem step_cts (h : Ready K f τ M) (c : Cts P) (lip : Control P) :
    Cts (step K f τ P) := by
  have c1 : ContinuousOn (fun x : ℝ × Space => τ * x.2.1) (unit ×ˢ tube) := by fun_prop
  have c2 : ContinuousOn (fun x : ℝ × Space => x.2.2) (unit ×ˢ tube) := by fun_prop
  exact c2.sub (c1.smul (average_cts h c lip))

theorem step_control (h : Ready K f τ M) (c : Cts P) (lip : Control P) :
    Control (step K f τ P) := by
  intro r hr p hp q hq
  have hdiff : ‖(τ * p.1) • average K f P r p - (τ * q.1) • average K f P r q‖ ≤
      τ * (4 * M^2 * ‖p-q‖) + τ * ‖p-q‖ * M^2 := by
    calc
      _ ≤ ‖(τ * p.1) • average K f P r p - (τ * p.1) • average K f P r q‖ +
          ‖(τ * p.1) • average K f P r q - (τ * q.1) • average K f P r q‖ := by
        simp only [← dist_eq_norm]; exact dist_triangle _ _ _
      _ ≤ _ := by
        rw [← smul_sub, norm_smul, ← sub_smul, ← mul_sub, norm_smul,
          norm_mul τ (p.1 - q.1), Real.norm_of_nonneg h.2.2.1.le]
        exact add_le_add
          (mul_le_mul (scaled_time h hp) (average_lip h c lip hr hp hq)
            (norm_nonneg _) h.2.2.1.le)
          (mul_le_mul (mul_le_mul_of_nonneg_left (norm_fst_le (p-q)) h.2.2.1.le)
            (average_bound h hr) (norm_nonneg _) (mul_nonneg h.2.2.1.le (norm_nonneg _)))
  unfold step
  rw [sub_sub_sub_comm]
  refine (norm_sub_le_of_le (norm_snd_le (p-q)) hdiff).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right h.2.2.2.2.2.2.2 (norm_nonneg (p-q)),
    norm_nonneg (p-q)]

end Perturbation

private theorem iter_good (h : Ready K f τ M) (n : ℕ) :
    Cts (iter K f τ n) ∧ Control (iter K f τ n) := by
  induction n with
  | zero =>
    rw [iter]
    constructor
    · change ContinuousOn (fun x : ℝ × Space => x.2.2) (unit ×ˢ tube)
      fun_prop
    · intro _ _ p _ q _
      exact (norm_snd_le (p-q)).trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
  | succ n ih =>
    rw [iter]
    exact ⟨Perturbation.step_cts h ih.1 ih.2, Perturbation.step_control h ih.1 ih.2⟩

theorem iter_cts (h : Ready K f τ M) (n : ℕ) : Cts (iter K f τ n) :=
  (iter_good h n).1

theorem iter_control (h : Ready K f τ M) (n : ℕ) : Control (iter K f τ n) :=
  (iter_good h n).2

end LogEuler.Plane.Picard

