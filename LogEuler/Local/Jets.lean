/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Local.Core
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Bounds for the affine and bilinear operations in the flow equation. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff NNReal
namespace LogEuler.Plane.Picard

theorem scalar_vector_norm {g : Space → ℝ} (h : ContDiffOn ℝ ∞ g tube) (v : Point)
    (k : ℕ) {p : Space} (hp : p ∈ tube) :
    ‖iteratedFDeriv ℝ k (fun q => g q • v) p‖ ≤ ‖iteratedFDeriv ℝ k g p‖ * ‖v‖ := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  change ‖iteratedFDeriv ℝ k (L ∘ g) p‖ ≤ _
  rw [L.iteratedFDeriv_comp_left (h.contDiffAt (tube_open.mem_nhds hp)) (by simp)]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro m
  change ‖iteratedFDeriv ℝ k g p m • v‖ ≤ _
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right ((iteratedFDeriv ℝ k g p).le_opNorm m)
    (norm_nonneg v)).trans_eq (mul_right_comm _ _ _)

theorem linear_higher_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Space →L[ℝ] F) (p : Space) (k : ℕ) : iteratedFDeriv ℝ (k+2) L p = 0 := by
  ext m
  rw [iteratedFDeriv_succ_apply_right]
  simp only [L.fderiv, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  rfl

theorem linear_pos_norm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Space →L[ℝ] F) (p : Space) {k : ℕ} (hk : 1 ≤ k) :
    ‖iteratedFDeriv ℝ k L p‖ ≤ ‖L‖ := by
  match k with
  | 0 => omega
  | 1 => rw [norm_iteratedFDeriv_one, L.fderiv]
  | n+2 => rw [linear_higher_zero, norm_zero]; exact norm_nonneg _

theorem time_norm {a : ℝ} (ha : 0 ≤ a) (p : Space) {k : ℕ} (hk : 1 ≤ k) :
    ‖iteratedFDeriv ℝ k (fun q : Space => a*q.1) p‖ ≤ a := by
  let L := a • (ContinuousLinearMap.fst ℝ ℝ Point)
  refine (linear_pos_norm L p hk).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ ha (fun q => ?_)
  change ‖a * q.1‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (norm_fst_le q) ha

theorem space_norm (p : Space) {k : ℕ} (hk : 1 ≤ k) :
    ‖iteratedFDeriv ℝ k (fun q : Space => q.2) p‖ ≤ 1 := by
  refine (linear_pos_norm (ContinuousLinearMap.snd ℝ ℝ Point) p hk).trans ?_
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    rw [one_mul]
    exact norm_snd_le q

theorem inner_smooth {P : Map} (h : Smooth P) {a : ℝ} (ha : a ∈ unit) (z : Point) :
    ContDiffOn ℝ ∞ (inner P a z) tube :=
  (contDiffOn_const.mul contDiffOn_fst).prodMk ((h.2.1 a ha).sub contDiffOn_const)

theorem inner_norm {P : Map} (h : Smooth P) {a : ℝ} (ha : a ∈ unit) (z : Point)
    {p : Space} (hp : p ∈ tube) {k : ℕ} (hk : 1 ≤ k) :
    ‖iteratedFDeriv ℝ k (inner P a z) p‖ ≤ 1 + ‖iteratedFDeriv ℝ k (P a) p‖ := by
  have ht : ContDiffAt ℝ ∞ (fun q : Space => a*q.1) p := by fun_prop
  have hx := (h.2.1 a ha).contDiffAt (tube_open.mem_nhds hp)
  have hy : ContDiffAt ℝ ∞ (fun _ : Space => z) p := contDiffAt_const
  have hxz : ContDiffAt ℝ ∞ (P a - (fun _ : Space => z) : Space → Point) p := hx.sub hy
  change ‖iteratedFDeriv ℝ k (fun q : Space => (a*q.1, (P a - (fun _ : Space => z) : Space → Point) q)) p‖ ≤ _
  rw [iteratedFDeriv_prodMk ht hxz (by simp),
    iteratedFDeriv_sub_apply (hx.of_le (by simp)) (hy.of_le (by simp)),
    iteratedFDeriv_const_of_ne (by omega : k ≠ 0) z, Pi.zero_apply, sub_zero]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro m
  rw [ContinuousMultilinearMap.prod_apply, Prod.norm_def]
  refine max_le ((ContinuousMultilinearMap.le_opNorm _ _).trans ?_)
    ((ContinuousMultilinearMap.le_opNorm _ _).trans ?_)
  · exact mul_le_mul_of_nonneg_right ((time_norm ha.1 p hk).trans
      (ha.2.trans (le_add_of_nonneg_right (norm_nonneg _)))) (by positivity)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem control_norm {P : Map} (h : Control P) {r : ℝ} (hr : r ∈ unit) {p : Space}
    (hp : p ∈ tube) : ‖iteratedFDeriv ℝ 1 (P r) p‖ ≤ 2 := by
  have hl : LipschitzOnWith 2 (P r) tube := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using h r hr x hx y hy
  rw [norm_iteratedFDeriv_one]
  simpa using norm_fderiv_le_of_lipschitzOn ℝ (tube_open.mem_nhds hp) hl

theorem time_product_norm {g : Space → Point} (hg : ContDiffOn ℝ ∞ g tube)
    {τ : ℝ} (hτ : 0 ≤ τ) {p : Space} (hp : p ∈ tube) {k : ℕ} (hk : 1 ≤ k) :
    ‖iteratedFDeriv ℝ k (fun q => (τ*q.1) • g q) p‖ ≤
      τ * |p.1| * ‖iteratedFDeriv ℝ k g p‖ +
        k * τ * ‖iteratedFDeriv ℝ (k-1) g p‖ := by
  obtain _ | n := k
  · omega
  let L := τ • (ContinuousLinearMap.fst ℝ ℝ Point)
  have hL : ContDiffOn ℝ ∞ L tube := L.contDiff.contDiffOn
  have hb := norm_iteratedFDerivWithin_smul_le hL hg
    tube_open.uniqueDiffOn hp (n := n+1) (by simp)
  simp_rw [iteratedFDerivWithin_of_isOpen _ tube_open hp] at hb
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hb
  simp only [linear_higher_zero L, norm_zero, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.choose_one_right,
    norm_iteratedFDeriv_zero] at hb
  have h0 : ‖L p‖ = τ * |p.1| := by
    change ‖τ * p.1‖ = _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hτ]
  rw [h0, add_comm (_ : ℝ)] at hb
  apply hb.trans
  have ht : ‖iteratedFDeriv ℝ 1 L p‖ ≤ τ := time_norm hτ p le_rfl
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)) (norm_nonneg _))

theorem step_norm {K : Kernel} {f : Field} {P : Map} {r τ : ℝ}
    (hav : ContDiffOn ℝ ∞ (average K f P r) tube) (hτ : 0 ≤ τ)
    {p : Space} (hp : p ∈ tube) {k : ℕ} (hk : 1 ≤ k) :
    ‖iteratedFDeriv ℝ k (step K f τ P r) p‖ ≤
      1 + (τ * |p.1| * ‖iteratedFDeriv ℝ k (average K f P r) p‖ +
        k * τ * ‖iteratedFDeriv ℝ (k-1) (average K f P r) p‖) := by
  have hg : ContDiffOn ℝ ∞ (fun q : Space => (τ*q.1) • average K f P r q) tube :=
    (contDiffOn_const.mul contDiffOn_fst).smul hav
  change ‖iteratedFDeriv ℝ k ((fun q : Space => q.2) -
    fun q => (τ*q.1) • average K f P r q) p‖ ≤ _
  rw [iteratedFDeriv_sub_apply contDiffAt_snd
    ((hg.contDiffAt (tube_open.mem_nhds hp)).of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (space_norm p hk) (time_product_norm hav hτ hp hk))

end LogEuler.Plane.Picard
