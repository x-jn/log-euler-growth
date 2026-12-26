/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Dipole.Invariant
public import LogEuler.Dipole.Lobe
public import LogEuler.Saddle.Tracks
public import LogEuler.Saddle.Triangle
public import LogEuler.Saddle.Jacobian
public import LogEuler.Steady.Slab

/-! Construction of the area-preserving flow on any closed single-logarithm
slab, and conservation for the signed scalar and its positive lobe. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Dipole
open Saddle Steady
variable {f : Field} {θ : History} {u : Wind} {T t A δ : ℝ}

private theorem scale_decay (p : ℝ) :
    Tendsto (fun R : ℝ => R * logScale p (1 + log (2/R))) (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto (fun R : ℝ => 2 / R) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  have hl : Tendsto (fun R : ℝ => 1 + log (2/R)) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) (tendsto_log_atTop.comp hr)
  have he : Tendsto (fun L : ℝ => 2*exp 1*(L^(1+p)*exp (-L))) atTop (𝓝 0) := by
    simpa only [neg_one_mul,mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1+p) 1 zero_lt_one).const_mul (2*exp 1)
  refine (he.comp hl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  change 0 < R at hR
  dsimp only [Function.comp_apply,logScale]
  rw [exp_neg, exp_add, exp_log (by positivity)]
  field_simp

/-- The scalar gradient and amplitude bounds on the slab give a common
Lipschitz constant. The limit of the area of small material triangles then
gives volume preservation, with no flow assumptions on the solution. -/
theorem flow_of_single (h : Closed single f T θ u) :
    ∃ L : ℝ, 0 ≤ L ∧ Separates u T L ∧ ∃ Φ : Flow, Tracks u T Φ ∧ Area Φ T := by
  obtain ⟨B,hB⟩ := h.2.2.2.2.1 0 0
  obtain ⟨G,hG,hgrad⟩ := h.gradient_bound
  obtain ⟨C,_,hlip⟩ := single_estimate
  let M := max B G
  have hM : 0 < M := hG.trans_le (le_max_right B G)
  let L := |C*M*logScale 1 (1 + log 1)|
  have hs : Separates u T L := by
    intro s hs x y
    have hA (z : Point) : |θ s z| ≤ M := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
        (hB s hs z).trans (le_max_left B G)
    have hd (z : Point) : ‖fderiv ℝ (θ s) z‖ ≤ M * 1 := by
      rw [mul_one]
      exact (hgrad s hs z).trans (le_max_right B G)
    exact (hlip (h.2.2.2.2.2 s hs).2.1 (h.rapid_at hs) M 1 hM le_rfl hA hd x y).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  obtain ⟨Φ,hf⟩ := tracks h (abs_nonneg _) hs
  refine ⟨L,abs_nonneg _,hs,Φ,hf,area_of_det hf ?_⟩
  intro t ht s hs' x hx
  exact det_of_tri hx (small_triangle h SymbolBound.single_bound single_estimate
    (fun l hl => rpow_nonneg (zero_le_one.trans hl) _) (scale_decay 1) hf ht hs' x)

/-- Both integral invariants hold directly for a compactly supported datum. -/
theorem closed_invariants (h : Closed single f T θ u) (hc : HasCompactSupport f)
    (ht : t ∈ Icc 0 T) : impulse (θ t) = impulse f ∧ S (θ t) (θ t) = S f f := by
  obtain ⟨_,_,_,Φ,hf,hv⟩ := flow_of_single h
  exact ⟨moment_fixed h hf hv hc ht,hamiltonian h hf hv hc ht⟩

/-- Pull back the positive part to conserve its mass. Reflection converts
the signed invariants into the impulse and energy of that one lobe. -/
theorem pool_preservation (h : Closed single (pair f) T θ u) (hp : Pool A f)
    (ht : t ∈ Icc 0 T) :
    Pool A (upper (θ t)) ∧ energy (upper (θ t)) = energy f := by
  obtain ⟨L,hL,hs,Φ,hf,hv⟩ := flow_of_single h
  obtain ⟨hc,ha⟩ := upper_cap h hf hL hs hp ht
  obtain ⟨hI,hE⟩ := pair_invariants h hf hv hp.toCap.toTest hc.toTest ht (lobe_eq h ht)
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,h.1.le⟩
  have hm : mass (upper (θ t)) = mass f := by
    rw [mass,← pull_int hf hv h₀ ht (upper (θ t))]
    apply integral_congr_ae
    filter_upwards with z
    rw [upper_track h hf ht z,h.2.1,hp.pair_upper]
  exact ⟨⟨hc,ha,hm.trans hp.unit,hI.trans hp.mom⟩,hE⟩

/-- An initial energy deficit bound persists with the same constant. -/
theorem Near.transported (hp : Near A δ f) (h : Closed single (pair f) T θ u)
    (ht : t ∈ Icc 0 T) : Near A δ (upper (θ t)) := by
  obtain ⟨htest,hE⟩ := pool_preservation h hp.toPool ht
  refine ⟨htest,?_⟩
  intro g hg
  rw [hE]
  exact hp.top g hg

end LogEuler.Plane.Dipole
