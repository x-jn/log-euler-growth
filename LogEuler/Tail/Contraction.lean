/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Tail.Weight
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue

/-! A uniform contraction for spatial kernels of controlled weighted mass.
The decay of the field compensates for the tail of the kernel. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Picard.Tail

variable {K : Kernel} {f : Field} {τ M : ℝ} {P Q : Map}
  {r s : ℝ} {p q : Space}

namespace Perturbation

private theorem positive_bound (h : Admissible K f τ M) : 0 ≤ M :=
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

private theorem density_z (h : Admissible K f τ M) (c : Cts P)
    {a : ℝ} (ha : a ∈ unit) (hp : p ∈ tube) :
    Continuous (fun z => density f P a z p) := by
  have h0 := pair_continuous c zero_mem
  apply h.2.1.1.continuous.comp
  exact h0.comp_continuous (f := fun z => inner P a z p)
    (by unfold inner; fun_prop) (fun _ => tube_mul ha hp _)

private theorem density_a (h : Admissible K f τ M) (c : Cts P)
    (hp : p ∈ tube) (z : Point) :
    ContinuousOn (fun a => density f P a z p) unit := by
  exact h.2.1.1.continuous.comp_continuousOn
    ((pair_continuous c zero_mem).comp (inner_continuous c hp z)
      (fun _ ha => tube_mul ha hp _))

theorem density_bound (h : Admissible K f τ M) (cp : Close P)
    {a : ℝ} (ha : a ∈ unit) (z : Point) (hp : p ∈ tube) :
    ‖density f P a z p‖ ≤ 81 * M * weight (p.2 - z) := by
  rw [Real.norm_eq_abs]
  exact (h.2.2.2.2.1.1 _).trans ((mul_le_mul_of_nonneg_left
    (weight_shift (inner_close cp ha z hp)) (positive_bound h)).trans_eq (by ring))

/-- If the two arguments are close, the entire comparison segment stays within
three of the first center. Otherwise the two field bounds suffice. -/
theorem density_difference (h : Admissible K f τ M) (cp : Close P) (cq : Close Q)
    {a : ℝ} (ha : a ∈ unit) (z : Point) (hp : p ∈ tube) (hq : q ∈ tube) :
    ‖density f P a z p - density f Q a z q‖ ≤
      256 * M * (weight (p.2 - z) + weight (q.2 - z)) *
        ‖P 0 (inner P a z p) - Q 0 (inner Q a z q)‖ := by
  let x := P 0 (inner P a z p)
  let y := Q 0 (inner Q a z q)
  have hm := positive_bound h
  have wp := weight_pos (p.2 - z)
  have wq := weight_pos (q.2 - z)
  rcases le_total ‖x-y‖ 1 with hd | hd
  · have hx : dist x (p.2 - z) ≤ 2 := by
      rw [dist_eq_norm]
      exact inner_close cp ha z hp
    have hy : dist y (p.2 - z) ≤ 3 := by
      have hd' : dist y x ≤ 1 := by rwa [dist_comm, dist_eq_norm]
      exact (dist_triangle _ x _).trans ((add_le_add hd' hx).trans_eq (by norm_num))
    refine (convex_closedBall (p.2 - z) 3).norm_image_sub_le_of_norm_fderiv_le
      (fun t _ => h.2.1.1.differentiable (by simp) t) ?_
      (Metric.mem_closedBall.mpr hy)
      (Metric.mem_closedBall.mpr (hx.trans (by norm_num)))
    intro t ht
    have hw := Metric.mem_closedBall.mp ht
    rw [dist_eq_norm] at hw
    refine (h.2.2.2.2.1.2 t).trans
      ((mul_le_mul_of_nonneg_left (weight_shift hw) hm).trans ?_)
    have : 0 ≤ M * weight (q.2 - z) := mul_nonneg hm wq.le
    linarith
  · refine (norm_sub_le _ _).trans
      ((add_le_add (density_bound h cp ha z hp) (density_bound h cq ha z hq)).trans ?_)
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hd)
    linarith [mul_nonneg hm wp.le, mul_nonneg hm wq.le]

private theorem force_dom (h : Admissible K f τ M) (cp : Close P)
    {a : ℝ} (ha : a ∈ unit) (hp : p ∈ tube) (z : Point) :
    ‖density f P a z p • K z‖ ≤ 81 * M * (weight (p.2 - z) * ‖K z‖) := by
  rw [norm_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (density_bound h cp ha z hp) (norm_nonneg _)

theorem force_integrable (h : Admissible K f τ M) (c : Cts P) (cp : Close P)
    {a : ℝ} (ha : a ∈ unit) (hp : p ∈ tube) :
    Integrable (fun z => density f P a z p • K z) :=
  ((h.1.centered p.2).1.const_mul (81 * M)).mono'
    ((density_z h c ha hp).aestronglyMeasurable.smul h.1.1)
    (Eventually.of_forall (force_dom h cp ha hp))

theorem force_continuous (h : Admissible K f τ M) (c : Cts P) (cp : Close P)
    (hp : p ∈ tube) : ContinuousOn (fun a => ∫ z, density f P a z p • K z) unit := by
  apply continuousOn_of_dominated (bound := fun z => 81 * M * (weight (p.2 - z) * ‖K z‖))
  · exact fun _ ha => (force_integrable h c cp ha hp).aestronglyMeasurable
  · exact fun _ ha => Eventually.of_forall (force_dom h cp ha hp)
  · exact (h.1.centered p.2).1.const_mul _
  · exact Eventually.of_forall fun z => (density_a h c hp z).smul continuousOn_const

theorem force_bound (h : Admissible K f τ M) (cp : Close P)
    {a : ℝ} (ha : a ∈ unit) (hp : p ∈ tube) :
    ‖∫ z, density f P a z p • K z‖ ≤ 81 * M^2 := by
  have hm := positive_bound h
  obtain ⟨hi, hl⟩ := h.1.centered p.2
  refine (norm_integral_le_of_norm_le (hi.const_mul _)
    (Eventually.of_forall (force_dom h cp ha hp))).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 81 * M)).trans_eq (by ring)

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

theorem average_bound (h : Admissible K f τ M) (cp : Close P)
    (hr : r ∈ unit) (hp : p ∈ tube) :
    ‖average K f P r p‖ ≤ 81 * M^2 :=
  norm_slice hr (by positivity) (fun _ ha => force_bound h cp ha hp)

theorem force_diff (h : Admissible K f τ M)
    (cP : Cts P) (cp : Close P) (cQ : Cts Q) (cq : Close Q)
    {a : ℝ} (ha : a ∈ unit) (hp : p ∈ tube) (hq : q ∈ tube)
    {A : ℝ} (hA : 0 ≤ A)
    (hd : ∀ z, ‖density f P a z p - density f Q a z q‖ ≤
      A * (weight (p.2 - z) + weight (q.2 - z))) :
    ‖(∫ z, density f P a z p • K z) - (∫ z, density f Q a z q • K z)‖ ≤ A * (M + M) := by
  rw [← integral_sub (force_integrable h cP cp ha hp) (force_integrable h cQ cq ha hq)]
  obtain ⟨ip, bp⟩ := h.1.centered p.2
  obtain ⟨iq, bq⟩ := h.1.centered q.2
  refine (norm_integral_le_of_norm_le ((ip.add iq).const_mul A)
    (Eventually.of_forall fun z => ?_)).trans ?_
  · rw [← sub_smul, norm_smul, Pi.add_apply]
    exact (mul_le_mul_of_nonneg_right (hd z) (norm_nonneg _)).trans_eq (by ring)
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add ip iq]
    exact mul_le_mul_of_nonneg_left (add_le_add bp bq) hA

theorem average_diff (h : Admissible K f τ M)
    (cP : Cts P) (cp : Close P) (cQ : Cts Q) (cq : Close Q)
    (hr : r ∈ unit) (hp : p ∈ tube) (hq : q ∈ tube)
    {A : ℝ} (ha : 0 ≤ A)
    (hd : ∀ a ∈ unit, ‖(∫ z, density f P a z p • K z) - (∫ z, density f Q a z q • K z)‖ ≤ A) :
    ‖average K f P r p - average K f Q r q‖ ≤ A := by
  unfold average
  rw [← integral_sub ((force_continuous h cP cp hp).mono (slice_subset hr)).integrableOn_Icc
    ((force_continuous h cQ cq hq).mono (slice_subset hr)).integrableOn_Icc]
  exact norm_slice hr ha hd

theorem inner_dist (lip : Control P) {a : ℝ} (ha : a ∈ unit)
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

theorem force_lip (h : Admissible K f τ M) (c : Cts P) (cp : Close P) (lip : Control P)
    {a : ℝ} (ha : a ∈ unit) (hp : p ∈ tube) (hq : q ∈ tube) :
    ‖(∫ z, density f P a z p • K z) - (∫ z, density f P a z q • K z)‖ ≤
      2048 * M^2 * ‖p - q‖ := by
  have hm := positive_bound h
  refine (force_diff h c cp c cp ha hp hq (A := 256 * M * (2 * (2 * ‖p - q‖)))
    (by positivity) ?_).trans_eq (by ring)
  intro z
  have hv := (lip 0 zero_mem _ (tube_mul ha hp (P a p - z)) _
    (tube_mul ha hq (P a q - z))).trans
      (mul_le_mul_of_nonneg_left (inner_dist lip ha hp hq z) (by norm_num))
  have wp := weight_pos (p.2 - z)
  have wq := weight_pos (q.2 - z)
  refine (density_difference h cp cp ha z hp hq).trans ?_
  rw [mul_right_comm (256 * M)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity)

theorem average_lip (h : Admissible K f τ M) (c : Cts P) (cp : Close P) (lip : Control P)
    (hr : r ∈ unit) (hp : p ∈ tube) (hq : q ∈ tube) :
    ‖average K f P r p - average K f P r q‖ ≤ 2048 * M^2 * ‖p - q‖ :=
  average_diff h c cp c cp hr hp hq (by positivity) (fun _ ha => force_lip h c cp lip ha hp hq)

theorem average_cmp (h : Admissible K f τ M)
    (cP : Cts P) (cp : Close P) (cQ : Cts Q) (cq : Close Q) (lip : Control P)
    (hr : r ∈ unit) (hp : p ∈ tube) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ a ∈ unit, ∀ y ∈ tube, ‖P a y - Q a y‖ ≤ A) :
    ‖average K f P r p - average K f Q r p‖ ≤ 1536 * M^2 * A := by
  have hm := positive_bound h
  refine average_diff h cP cp cQ cq hr hp hp (by positivity) (fun a ha' => ?_)
  refine (force_diff h cP cp cQ cq ha' hp hp (A := 256 * M * (2 * A + A))
    (by positivity) ?_).trans_eq (by ring)
  intro z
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
  have wp := weight_pos (p.2 - z)
  refine (density_difference h cp cq ha' z hp hp).trans ?_
  rw [mul_right_comm (256 * M)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  calc
    _ ≤ ‖P 0 (inner P a z p) - P 0 (inner Q a z p)‖ +
        ‖P 0 (inner Q a z p) - Q 0 (inner Q a z p)‖ := by
      simp only [← dist_eq_norm]; exact dist_triangle _ _ _
    _ ≤ _ := add_le_add ((lip 0 zero_mem _ hP _ hQ).trans
      (mul_le_mul_of_nonneg_left hD (by norm_num))) (hb 0 zero_mem _ hQ)

private theorem scaled_time (h : Admissible K f τ M) (hp : p ∈ tube) :
    ‖τ * p.1‖ ≤ τ := by
  rw [norm_mul, Real.norm_of_nonneg h.2.2.1.le, Real.norm_eq_abs]
  exact mul_le_of_le_one_right h.2.2.1.le (abs_lt.mpr hp.1).le

theorem step_close (h : Admissible K f τ M) (cp : Close P) (hr : r ∈ unit) (hp : p ∈ tube) :
    ‖step K f τ P r p - p.2‖ ≤ 1 / 16 := by
  unfold step
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul]
  refine (mul_le_mul (scaled_time h hp) (average_bound h cp hr hp)
    (norm_nonneg _) h.2.2.1.le).trans ?_
  linarith [h.2.2.2.2.2]

theorem step_cmp (h : Admissible K f τ M)
    (cP : Cts P) (cp : Close P) (cQ : Cts Q) (cq : Close Q) (lip : Control P)
    {A : ℝ} (ha : 0 ≤ A) (hb : ∀ a ∈ unit, ∀ y ∈ tube, ‖P a y - Q a y‖ ≤ A)
    (r : ℝ) (hr : r ∈ unit) (p : Space) (hp : p ∈ tube) :
    ‖step K f τ P r p - step K f τ Q r p‖ ≤ A / 2 := by
  unfold step
  rw [sub_sub_sub_cancel_left, norm_sub_rev, ← smul_sub, norm_smul]
  calc
    _ ≤ τ * (1536 * M^2 * A) :=
      mul_le_mul (scaled_time h hp) (average_cmp h cP cp cQ cq lip hr hp ha hb)
        (norm_nonneg _) h.2.2.1.le
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h.2.2.2.2.2 ha]

theorem average_time (h : Admissible K f τ M) (c : Cts P) (cp : Close P)
    (hr : r ∈ unit) (hs : s ∈ unit) (hp : p ∈ tube) :
    ‖average K f P r p - average K f P s p‖ ≤ 81 * M^2 * ‖r - s‖ := by
  have hc := force_continuous h c cp hp
  have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hc.mono (uIcc_subset_Icc hr hs)).intervalIntegrable)
    ((hc.mono (uIcc_subset_Icc hs one_mem)).intervalIntegrable)
  unfold average
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hr.2, ← intervalIntegral.integral_of_le hs.2,
    ← hsum, add_sub_cancel_right, norm_sub_rev, Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun a ha =>
    force_bound h cp (uIcc_subset_Icc hr hs (Ioc_subset_Icc_self ha)) hp)

theorem average_cts (h : Admissible K f τ M) (c : Cts P) (cp : Close P) (lip : Control P) :
    Cts (average K f P) := by
  apply LipschitzOnWith.continuousOn (K := ⟨2129 * M^2, by positivity⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm]
  change ‖average K f P x.1 x.2 - average K f P y.1 y.2‖ ≤ 2129 * M^2 * ‖x-y‖
  calc
    _ ≤ ‖average K f P x.1 x.2 - average K f P y.1 x.2‖ +
        ‖average K f P y.1 x.2 - average K f P y.1 y.2‖ := by
      simp only [← dist_eq_norm]; exact dist_triangle _ _ _
    _ ≤ 81 * M^2 * ‖x-y‖ + 2048 * M^2 * ‖x-y‖ :=
      add_le_add ((average_time h c cp hx.1 hy.1 hx.2).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (x-y)) (by positivity)))
        ((average_lip h c cp lip hy.1 hx.2 hy.2).trans
          (mul_le_mul_of_nonneg_left (norm_snd_le (x-y)) (by positivity)))
    _ = _ := by ring

theorem step_cts (h : Admissible K f τ M) (c : Cts P) (cp : Close P) (lip : Control P) :
    Cts (step K f τ P) := by
  have c1 : ContinuousOn (fun x : ℝ × Space => τ * x.2.1) (unit ×ˢ tube) := by fun_prop
  have c2 : ContinuousOn (fun x : ℝ × Space => x.2.2) (unit ×ˢ tube) := by fun_prop
  exact c2.sub (c1.smul (average_cts h c cp lip))

theorem step_control (h : Admissible K f τ M) (c : Cts P) (cp : Close P) (lip : Control P) :
    Control (step K f τ P) := by
  intro r hr p hp q hq
  have hdiff : ‖(τ * p.1) • average K f P r p - (τ * q.1) • average K f P r q‖ ≤
      τ * (2048 * M^2 * ‖p-q‖) + τ * ‖p-q‖ * (81 * M^2) := by
    calc
      _ ≤ ‖(τ * p.1) • average K f P r p - (τ * p.1) • average K f P r q‖ +
          ‖(τ * p.1) • average K f P r q - (τ * q.1) • average K f P r q‖ := by
        simp only [← dist_eq_norm]; exact dist_triangle _ _ _
      _ ≤ _ := by
        rw [← smul_sub, norm_smul, ← sub_smul, ← mul_sub, norm_smul,
          norm_mul τ (p.1 - q.1), Real.norm_of_nonneg h.2.2.1.le]
        exact add_le_add
          (mul_le_mul (scaled_time h hp) (average_lip h c cp lip hr hp hq)
            (norm_nonneg _) h.2.2.1.le)
          (mul_le_mul (mul_le_mul_of_nonneg_left (norm_fst_le (p-q)) h.2.2.1.le)
            (average_bound h cp hr hq) (norm_nonneg _) (mul_nonneg h.2.2.1.le (norm_nonneg _)))
  unfold step
  rw [sub_sub_sub_comm]
  refine (norm_sub_le_of_le (norm_snd_le (p-q)) hdiff).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right h.2.2.2.2.2 (norm_nonneg (p-q)),
    norm_nonneg (p-q)]

end Perturbation

private theorem iter_good (h : Admissible K f τ M) (n : ℕ) :
    Cts (iter K f τ n) ∧ Close (iter K f τ n) ∧ Control (iter K f τ n) := by
  induction n with
  | zero =>
    rw [iter]
    refine ⟨?_, ?_, ?_⟩
    · change ContinuousOn (fun x : ℝ × Space => x.2.2) (unit ×ˢ tube)
      fun_prop
    · intro _ _ p _
      simp
    · intro _ _ p _ q _
      exact (norm_snd_le (p-q)).trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
  | succ n ih =>
    rw [iter]
    exact ⟨Perturbation.step_cts h ih.1 ih.2.1 ih.2.2,
      fun _ hr _ hp => (Perturbation.step_close h ih.2.1 hr hp).trans (by norm_num),
      Perturbation.step_control h ih.1 ih.2.1 ih.2.2⟩

theorem iter_cts (h : Admissible K f τ M) (n : ℕ) : Cts (iter K f τ n) :=
  (iter_good h n).1

theorem iter_control (h : Admissible K f τ M) (n : ℕ) : Control (iter K f τ n) :=
  (iter_good h n).2.2

theorem iter_close (h : Admissible K f τ M) (n : ℕ) : Close (iter K f τ n) :=
  (iter_good h n).2.1

end LogEuler.Plane.Picard.Tail
