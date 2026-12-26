/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module

public import LogEuler.Local.Core
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Passing smoothness and derivative bounds through Picard limits

At one point at a time, compactness of the derivative ball supplies a convergent
subsequence. A uniform quadratic remainder identifies its limit uniquely. Iterating
this argument requires only pointwise convergence of the original maps.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace LogEuler.Plane.Picard

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def BoundedJets (f : ℕ → Space → F) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n, ∀ x ∈ tube, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C

private theorem uniform_remainder {f : Space → F} (hs : ContDiffOn ℝ ∞ f tube)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z ∈ tube, ‖iteratedFDeriv ℝ 2 f z‖ ≤ C)
    {x y : Space} (hx : x ∈ tube) (hy : y ∈ tube) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ * ‖y - x‖ := by
  have hd : ∀ z ∈ tube, DifferentiableAt ℝ f z := fun z hz =>
    (hs.contDiffAt (tube_open.mem_nhds hz)).differentiableAt (by simp)
  have hs' : ContDiffOn ℝ ∞ (fderiv ℝ f) tube := hs.fderiv_of_isOpen tube_open (by simp)
  have hd' : ∀ z ∈ tube, DifferentiableAt ℝ (fderiv ℝ f) z := fun z hz =>
    (hs'.contDiffAt (tube_open.mem_nhds hz)).differentiableAt (by simp)
  have h2 : ∀ z ∈ tube, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C := by
    intro z hz
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb z hz
  have hv := tube_convex.inter (convex_closedBall x ‖y - x‖)
  refine Convex.norm_image_sub_le_of_norm_fderiv_le'
    (s := tube ∩ Metric.closedBall x ‖y - x‖) (fun z hz => hd z hz.1) ?_ hv
    ⟨hx, Metric.mem_closedBall_self (norm_nonneg _)⟩ ⟨hy, by simp [dist_eq_norm]⟩
  intro z hz
  exact (tube_convex.norm_image_sub_le_of_norm_fderiv_le hd' h2 hx hz.1).trans
    (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz.2) hC)

variable {f : ℕ → Space → F} {g : Space → F}

private theorem identify_derivative
    (hs : ∀ n, ContDiffOn ℝ ∞ (f n) tube)
    (hl : ∀ y ∈ tube, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (hb : BoundedJets f) {x : Space} (hx : x ∈ tube)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {A : Space →L[ℝ] F}
    (hA : Tendsto (fun n => fderiv ℝ (f (φ n)) x) atTop (𝓝 A)) :
    HasFDerivAt g A x := by
  obtain ⟨C, hC, h2⟩ := hb 2 (by decide)
  have hr : ∀ y ∈ tube, ‖g y - g x - A (y - x)‖ ≤ C * ‖y - x‖ * ‖y - x‖ := by
    intro y hy
    have hD : Tendsto (fun n => fderiv ℝ (f (φ n)) x (y - x)) atTop (𝓝 (A (y - x))) :=
      ((ContinuousLinearMap.apply ℝ F (y - x)).continuous.tendsto A).comp hA
    apply le_of_tendsto' ((((hl y hy).comp hφ).sub ((hl x hx).comp hφ)).sub hD).norm
    intro n
    exact uniform_remainder (hs (φ n)) hC (h2 (φ n)) hx hy
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have htt : Tendsto (fun y => C * ‖y - x‖) (𝓝 x) (𝓝 (0 : ℝ)) := by
    have hcont : Continuous (fun y => C * ‖y - x‖) := by fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using hcont.tendsto x
  filter_upwards [tube_open.mem_nhds hx, htt.eventually (gt_mem_nhds hε)] with y hy he
  exact (hr y hy).trans (mul_le_mul_of_nonneg_right (le_of_lt he) (norm_nonneg _))

private theorem derivative_limit [FiniteDimensional ℝ F]
    (hs : ∀ n, ContDiffOn ℝ ∞ (f n) tube)
    (hl : ∀ y ∈ tube, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (hb : BoundedJets f) {x : Space} (hx : x ∈ tube) :
    DifferentiableAt ℝ g x ∧
      Tendsto (fun n => fderiv ℝ (f n) x) atTop (𝓝 (fderiv ℝ g x)) := by
  let d := fun n => fderiv ℝ (f n) x
  obtain ⟨C, _, h1⟩ := hb 1 le_rfl
  let K := Metric.closedBall (0 : Space →L[ℝ] F) C
  have hK : IsCompact K := isCompact_closedBall _ _
  have hd : ∀ n, d n ∈ K := by
    intro n
    simpa only [K, d, Metric.mem_closedBall, dist_zero_right, norm_iteratedFDeriv_one] using h1 n x hx
  constructor
  · obtain ⟨A, _, φ, hφ, hA⟩ := hK.tendsto_subseq hd
    exact (identify_derivative hs hl hb hx hφ.tendsto_atTop hA).differentiableAt
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    by_contra h
    let B := Metric.ball (fderiv ℝ g x) ε
    have hbad : ∃ᶠ n in atTop, d n ∉ B := by
      change ¬ ∀ᶠ n in atTop, ¬ d n ∉ B
      simpa only [not_not, B, d, Metric.mem_ball] using h
    have hcompact : IsCompact (K ∩ Bᶜ) := hK.inter_right Metric.isOpen_ball.isClosed_compl
    obtain ⟨A, hA, φ, hφ, ha⟩ := hcompact.tendsto_subseq' (x := d)
      (hbad.mono fun n hn => ⟨hd n, hn⟩)
    have hEq := (identify_derivative hs hl hb hx hφ.tendsto_atTop ha).fderiv
    exact hA.2 (hEq ▸ Metric.mem_ball_self hε)

end

private theorem limits_at_order (k : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {f : ℕ → Space → F} {g : Space → F},
      (∀ n, ContDiffOn ℝ ∞ (f n) tube) →
      (∀ x ∈ tube, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
      BoundedJets f →
      ContDiffOn ℝ k g tube ∧ ∀ x ∈ tube,
        Tendsto (fun n => ‖iteratedFDeriv ℝ k (f n) x‖) atTop (𝓝 ‖iteratedFDeriv ℝ k g x‖) := by
  induction k with
  | zero =>
    intro F _ _ _ f g hs hl hb
    constructor
    · rw [Nat.cast_zero, contDiffOn_zero]
      exact fun x hx => (derivative_limit hs hl hb hx).1.continuousAt.continuousWithinAt
    · intro x hx
      simpa only [norm_iteratedFDeriv_zero] using (hl x hx).norm
  | succ k ih =>
    intro F _ _ _ f g hs hl hb
    have hdiff : DifferentiableOn ℝ g tube :=
      fun x hx => (derivative_limit hs hl hb hx).1.differentiableWithinAt
    have hs' : ∀ n, ContDiffOn ℝ ∞ (fderiv ℝ (f n)) tube := fun n =>
      ((contDiffOn_infty_iff_fderiv_of_isOpen tube_open).mp (hs n)).2
    have hl' : ∀ x ∈ tube,
        Tendsto (fun n => fderiv ℝ (f n) x) atTop (𝓝 (fderiv ℝ g x)) :=
      fun x hx => (derivative_limit hs hl hb hx).2
    have hb' : BoundedJets (fun n => fderiv ℝ (f n)) := by
      intro j _
      obtain ⟨C, hC, h⟩ := hb (j + 1) (Nat.succ_pos j)
      refine ⟨C, hC, ?_⟩
      intro n x hx
      rw [norm_iteratedFDeriv_fderiv]
      exact h n x hx
    obtain ⟨hreg, hlim⟩ := ih hs' hl' hb'
    constructor
    · rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen tube_open]
      exact ⟨hdiff, by simp, hreg⟩
    · intro x hx
      simpa only [norm_iteratedFDeriv_fderiv] using hlim x hx

/-- A continuous pointwise Picard limit is smooth in all tube variables.
For each positive derivative order the original common bound passes to the limit. -/
theorem smooth_limit {P : ℕ → Map} {Q : Map} (hp : ∀ n, Smooth (P n)) (hc : Cts Q)
    (hlim : ∀ r ∈ unit, ∀ p ∈ tube,
      Tendsto (fun n => P n r p) atTop (𝓝 (Q r p)))
    (hder : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n, ∀ r ∈ unit, ∀ p ∈ tube, ‖iteratedFDeriv ℝ k (P n r) p‖ ≤ C) :
    Smooth Q := by
  have hb (r : ℝ) (hr : r ∈ unit) : BoundedJets (fun n => P n r) := by
    intro k hk
    obtain ⟨C, hC, h⟩ := hder k hk
    exact ⟨C, hC, fun n => h n r hr⟩
  refine ⟨hc, ?_, ?_⟩
  · intro r hr
    rw [contDiffOn_infty]
    exact fun k => (limits_at_order k (fun n => (hp n).2.1 r hr) (hlim r hr) (hb r hr)).1
  · intro k hk
    obtain ⟨C, hC, h⟩ := hder k hk
    refine ⟨C, hC, ?_⟩
    intro r hr p hp'
    exact le_of_tendsto'
      ((limits_at_order k (fun n => (hp n).2.1 r hr) (hlim r hr) (hb r hr)).2 p hp')
      (fun n => h n r hr p hp')

end LogEuler.Plane.Picard
