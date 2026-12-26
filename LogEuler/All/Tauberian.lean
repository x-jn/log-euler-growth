/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Approx
public import LogEuler.All.Radial
public import LogEuler.All.Weighted

/-! Convergence against continuous profiles with controlled endpoints. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace LogEuler.Plane.Higher

variable {n : ℕ} {m : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ]

/-- Scale each argument by q and normalize by the exact multiplier. -/
def rescaled (m : ℝ → ℝ) (μ : Measure ℝ) (f : ℝ → ℝ) (q : ℝ) : ℝ :=
  (q / m (√q)) * ∫ t, f (t*q) ∂μ

private def comb (n : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ S, a i * (weight n t * exp (-((i:ℝ)*t)))

theorem Law.weight_integrable (h : Law n m μ) (hs : Slowly m) {q : ℝ} (hq : 0 < q) :
    Integrable (fun t => weight n (t*q)) μ := by
  simpa only [zero_mul, neg_zero, exp_zero, mul_one] using (h.weighted hs hq 0 le_rfl).1

private theorem comb_integrable {ν : Measure ℝ} {x : ℝ → ℝ}
    (hr : ∀ i : ℕ, Integrable (fun t => weight n (x t) * exp (-((i:ℝ)*x t))) ν)
    (S : Finset ℕ) (a : ℕ → ℝ) :
    Integrable (fun t => comb n S a (x t)) ν :=
  integrable_finsetSum _ fun i _ => (hr i).const_mul _

private theorem comb_eq {ν : Measure ℝ} {x : ℝ → ℝ}
    (hr : ∀ i : ℕ, Integrable (fun t => weight n (x t) * exp (-((i:ℝ)*x t))) ν)
    (S : Finset ℕ) (a : ℕ → ℝ) (c : ℝ) :
    c * (∫ t, comb n S a (x t) ∂ν) =
    ∑ i ∈ S, a i * (c * (∫ t, weight n (x t) * exp (-((i:ℝ)*x t)) ∂ν)) := by
  unfold comb
  rw [integral_finsetSum S (fun i _ => (hr i).const_mul (a i)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, mul_left_comm]

private theorem comb_tendsto (h : Law n m μ) (hs : Slowly m)
    (S : Finset ℕ) (a : ℕ → ℝ) :
    Tendsto (rescaled m μ (comb n S a)) atTop
      (𝓝 ((n.factorial:ℝ)⁻¹ * ∫ t in Ioi (0:ℝ), comb n S a t)) := by
  rw [comb_eq (x := fun t => t) (fun i => (weighted_reference n i (by positivity)).1) S a]
  refine Tendsto.congr' ?_ (tendsto_finsetSum S fun i _ =>
    (h.weighted_tendsto hs i (by positivity)).const_mul (a i))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  exact (comb_eq (x := fun t => t*q)
    (fun i => (h.weighted hs hq i (by positivity)).1) S a _).symm

private theorem approx_error {ν : Measure ℝ} {x : ℝ → ℝ}
    {f g : ℝ → ℝ} {d ε : ℝ} (hd : 0 ≤ d)
    (hf : Integrable (fun t => f (x t)) ν)
    (hg : Integrable (fun t => g (x t)) ν)
    (hw : Integrable (fun t => weight n (x t)) ν)
    (hp : ∀ᵐ t ∂ν, 0 < x t)
    (ha : ∀ t : ℝ, 0 < t → |f t - g t| ≤ ε * weight n t) :
    |d * (∫ t, f (x t) ∂ν) - d * (∫ t, g (x t) ∂ν)| ≤
      ε * (d * (∫ t, weight n (x t) ∂ν)) := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hd, ← integral_sub hf hg,
    mul_left_comm ε, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hd
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hw.const_mul ε)
    (hp.mono fun t ht => by simpa only [Real.norm_eq_abs] using ha (x t) ht)

theorem radial_weight_le (n : ℕ) : ∃ D : ℝ, 0 < D ∧
    ∀ t : ℝ, 0 < t → |radial n t| ≤ D * weight n t := by
  obtain ⟨hl,hr⟩ := radial_weight n
  obtain ⟨S,a,ha⟩ := weighted_approx n (radial_smooth n).continuousOn hl hr zero_lt_one
  refine ⟨1 + ∑ i ∈ S, |a i|, by positivity, fun t ht => ?_⟩
  have hw : 0 < weight n t := by unfold weight; positivity
  have hb : |comb n S a t| ≤ (∑ i ∈ S, |a i|) * weight n t := by
    unfold comb
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_pos (mul_pos hw (exp_pos _))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hw.le (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (abs_nonneg _)
  rw [add_mul]
  exact (by simpa only [sub_zero] using abs_sub_le (radial n t) (comb n S a t) (0:ℝ) :
    |radial n t| ≤ |radial n t - comb n S a t| + |comb n S a t|).trans
    (add_le_add (ha t ht) hb)

theorem Law.integrable_radial (h : Law n m μ) (hs : Slowly m) {q : ℝ} (hq : 0 < q) :
    Integrable (fun t => radial n (t*q)) μ := by
  obtain ⟨D,_,hd⟩ := radial_weight_le n
  refine ((h.weight_integrable hs hq).const_mul D).mono' ?_ ?_
  · have hc : ContinuousOn (fun t => radial n (t*q)) (Ioi (0:ℝ)) :=
      (radial_smooth n).continuousOn.comp (f := fun t => t*q) (by fun_prop)
        (fun _ ht => mul_pos ht hq)
    rw [← Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) h.1]
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [h.1] with t ht
    rw [Real.norm_eq_abs]
    exact hd _ (mul_pos ht hq)

/-- A normalized limit with no residual constant depending on the heat order.
Both sides come from absolutely convergent integrals. -/
theorem Law.radial_tendsto (h : Law n m μ) (hs : Slowly m) :
    Tendsto (rescaled m μ (radial n)) atTop (𝓝 1) := by
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hm := h.weighted_mass_tendsto hs
  let D : ℝ := ((n+1).factorial:ℝ)⁻¹ + 1
  have hd : 0 < D := by unfold D; positivity
  have hw := (tendsto_order.mp hm).2 D (by unfold D; linarith)
  rw [Metric.tendsto_nhds]
  intro ε he
  let η := ε / (4 * D)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨hl,hr⟩ := radial_weight n
  obtain ⟨S,a,ha⟩ := weighted_approx n (radial_smooth n).continuousOn hl hr hη
  let Y := (n.factorial:ℝ)⁻¹ * ∫ t in Ioi (0:ℝ), comb n S a t
  have hu : (n.factorial:ℝ)⁻¹ * (∫ t in Ioi (0:ℝ), weight n t) ≤ D := by
    rw [(weight_integral n).2]
    have heq : (n.factorial:ℝ)⁻¹ * (1 / ((n:ℝ)+1)) = ((n+1).factorial:ℝ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [heq]
    exact le_add_of_nonneg_right zero_le_one
  have hy : |1 - Y| ≤ η * D := by
    have hg := comb_integrable (x := fun t => t) (fun i => (weighted_reference n i (by positivity)).1) S a
    have h1 := approx_error (x := fun t => t) (d := (n.factorial:ℝ)⁻¹)
      (f := radial n) (g := comb n S a) (inv_pos.mpr hf).le (radial_mass n).1 hg
      (weight_integral n).1 (ae_restrict_mem measurableSet_Ioi) ha
    simp only [(radial_mass n).2, inv_mul_cancel₀ hf.ne'] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hu hη.le)
  have hnear : ∀ᶠ q in atTop, dist (rescaled m μ (comb n S a) q) Y < ε / 2 :=
    (Metric.tendsto_nhds.mp (comb_tendsto h hs S a)) _ (half_pos he)
  filter_upwards [hnear,hw,eventually_gt_atTop (0:ℝ)] with q hq' hw' hq
  have hp : 0 < m (√q) := hs.1 _ (by positivity)
  have hg := comb_integrable (x := fun t => t*q)
    (fun i => (h.weighted hs hq i (by positivity)).1) S a
  have hx : |rescaled m μ (radial n) q - rescaled m μ (comb n S a) q| ≤ η * D :=
    (approx_error (x := fun t => t*q) (d := q / m (√q))
      (f := radial n) (g := comb n S a) (by positivity) (h.integrable_radial hs hq)
      hg (h.weight_integrable hs hq) (h.1.mono fun _ ht => mul_pos ht hq) ha).trans
      (mul_le_mul_of_nonneg_left hw'.le hη.le)
  have heq : η * D = ε / 4 := by unfold η; field_simp
  rw [Real.dist_eq] at hq' ⊢
  exact (abs_sub_le _ (rescaled m μ (comb n S a) q) _).trans_lt (by
    linarith only [hx,hy,hq',heq,abs_sub_le (rescaled m μ (comb n S a) q) Y 1,abs_sub_comm Y 1])

end LogEuler.Plane.Higher
