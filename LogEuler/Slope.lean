/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Uniqueness
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Spatial gradient suprema and level crossing on closed solution slabs. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace LogEuler.Plane

/-- Supremum of the spatial differential in the operator norm on the plane. -/
def slope (g : Field) : ℝ := ⨆ x, ‖fderiv ℝ g x‖

variable {f g : Field} {B : ℝ}

theorem Rapid.bdd_gradient (hf : Rapid f) :
    BddAbove (range (fun x => ‖fderiv ℝ f x‖)) := by
  obtain ⟨C, hC⟩ := hf.2 0 1
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_one] using hC x

theorem Rapid.le_slope (hf : Rapid f) (x : Point) : ‖fderiv ℝ f x‖ ≤ slope f :=
  le_ciSup hf.bdd_gradient x

theorem slope_le (hb : ∀ x, ‖fderiv ℝ f x‖ ≤ B) : slope f ≤ B :=
  ciSup_le hb

theorem Rapid.slope_nonneg (hf : Rapid f) : 0 ≤ slope f :=
  (norm_nonneg _).trans (hf.le_slope 0)

theorem Rapid.slope_le_iff (hf : Rapid f) : slope f ≤ B ↔ ∀ x, ‖fderiv ℝ f x‖ ≤ B :=
  ciSup_le_iff hf.bdd_gradient

private theorem gradient_tail {x : Point} {C ε : ℝ}
    (hC : (1 + ‖x‖)^1 * ‖iteratedFDeriv ℝ 1 f x‖ ≤ C) (hε : 0 < ε)
    (hx : C / ε < ‖x‖) : ‖fderiv ℝ f x‖ < ε := by
  rw [pow_one, norm_iteratedFDeriv_one] at hC
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1 + ‖x‖ by positivity)
  exact hC.trans_lt (((div_lt_iff₀ hε).mp hx).trans
    (mul_lt_mul_of_pos_right (lt_add_of_pos_left _ zero_lt_one) hε))

/-- The supremum is attained even when the field is identically zero. -/
theorem Rapid.exists_slope (hf : Rapid f) : ∃ x, ‖fderiv ℝ f x‖ = slope f := by
  by_cases h : ∃ x, 0 < ‖fderiv ℝ f x‖
  · obtain ⟨x, hx⟩ := h
    obtain ⟨C, hC⟩ := hf.2 1 1
    let R := max ‖x‖ (C / ‖fderiv ℝ f x‖)
    have hxR : x ∈ Metric.closedBall (0 : Point) R := mem_closedBall_zero_iff.mpr (le_max_left _ _)
    obtain ⟨z, _, hz⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨_, hxR⟩
      (hf.1.continuous_fderiv (by simp)).norm.continuousOn
    refine ⟨z, le_antisymm (hf.le_slope z) (slope_le fun y => ?_)⟩
    by_cases hy : ‖y‖ ≤ R
    · exact hz (mem_closedBall_zero_iff.mpr hy)
    · exact (gradient_tail (hC y) hx ((le_max_right _ _).trans_lt (lt_of_not_ge hy))).le.trans
        (hz hxR)
  · have hzero (x : Point) : ‖fderiv ℝ f x‖ ≤ 0 := le_of_not_gt (fun hx => h ⟨x, hx⟩)
    exact ⟨0, le_antisymm (hf.le_slope 0) ((slope_le hzero).trans (norm_nonneg _))⟩

theorem Rapid.dist_slope_le (hf : Rapid f) (hg : Rapid g)
    (hb : ∀ x, dist (fderiv ℝ f x) (fderiv ℝ g x) ≤ B) :
    dist (slope f) (slope g) ≤ B := by
  have aux {a b : Field} (h : Rapid b)
      (hd : ∀ x, dist (fderiv ℝ a x) (fderiv ℝ b x) ≤ B) : slope a - slope b ≤ B := by
    apply sub_le_iff_le_add.mpr
    apply slope_le
    intro x
    have hx := hd x
    rw [dist_comm, dist_eq_norm] at hx
    rw [add_comm]
    exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (h.le_slope x) hx)
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨aux hg hb, aux hf (fun x => (dist_comm _ _).le.trans (hb x))⟩

variable {m : ℝ → ℝ} {T : ℝ} {θ : History} {u : ℝ → Point → Point}

/-- On the time faces, restrict the differential within the slab to spatial directions. -/
theorem Closed.continuous_spatial_derivative (h : Closed m f T θ u) :
    ContinuousOn (fun p : ℝ × Point => fderiv ℝ (θ p.1) p.2) (Icc 0 T ×ˢ univ) := by
  have hd := h.2.2.1.continuousOn_fderivWithin
    ((uniqueDiffOn_Icc h.1).prod uniqueDiffOn_univ) (by simp)
  refine (hd.clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ Point))).congr ?_
  rintro ⟨t, x⟩ hp
  have hs := ((h.2.2.1.differentiableOn (by simp)) (t,x) hp).hasFDerivWithinAt
  exact (hs.comp_hasFDerivAt x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    (Eventually.of_forall fun y => ⟨hp.1, mem_univ y⟩)).fderiv

/-- Uniform continuity in time in the supremum norm of the spatial differential.
Only one spatial weight is needed to control the noncompact part of the slab. -/
theorem Closed.uniform_spatial_derivative (h : Closed m f T θ u) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, dist t s < δ →
      ∀ x : Point, dist (fderiv ℝ (θ t) x) (fderiv ℝ (θ s) x) < ε := by
  obtain ⟨C, hC⟩ := h.2.2.2.2.1 1 1
  let R := C / (ε / 2)
  have hc := (isCompact_Icc.prod (isCompact_closedBall (0 : Point) R)).uniformContinuousOn_of_continuous
    (h.continuous_spatial_derivative.mono (prod_mono (Subset.refl _) (subset_univ _)))
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  refine ⟨δ, hδ, fun t ht s hs hts x => ?_⟩
  rcases le_or_gt ‖x‖ R with hx | hx
  · have hxR := mem_closedBall_zero_iff.mpr hx
    apply hd (t,x) ⟨ht, hxR⟩ (s,x) ⟨hs, hxR⟩
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hts
  · rw [dist_eq_norm]
    refine (norm_sub_le _ _).trans_lt ?_
    exact (add_lt_add (gradient_tail (hC t ht x) (half_pos hε) hx)
      (gradient_tail (hC s hs x) (half_pos hε) hx)).trans_eq (add_halves ε)

theorem Closed.continuous_slope (h : Closed m f T θ u) :
    ContinuousOn (fun t => slope (θ t)) (Icc 0 T) := by
  apply UniformContinuousOn.continuousOn
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h.uniform_spatial_derivative (half_pos hε)
  refine ⟨δ, hδ, fun s hs t ht hst => ?_⟩
  exact ((h.rapid_at hs).dist_slope_le (h.rapid_at ht)
    (fun x => (hd s hs t ht hst x).le)).trans_lt (half_lt_self hε)

/-- The first crossing is an equality, with strict inequality at every prior observation. -/
theorem Closed.first_slope_between (h : Closed m f T θ u) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ T) (hab : a ≤ b)
    (haB : slope (θ a) < B) (hbB : B ≤ slope (θ b)) :
    ∃ t ∈ Ioc a b, slope (θ t) = B ∧ ∀ s ∈ Ico a t, slope (θ s) < B := by
  let w : ℝ → ℝ := fun t => slope (θ t)
  have hc : ContinuousOn w (Icc a b) := h.continuous_slope.mono (Icc_subset_Icc ha hb)
  let A := Icc a b ∩ w ⁻¹' {B}
  have hk : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := B))) inter_subset_left
  obtain ⟨r, hr, hrB⟩ := intermediate_value_Icc hab hc (show B ∈ Icc (w a) (w b) from ⟨haB.le, hbB⟩)
  obtain ⟨t, ht⟩ := hk.exists_isLeast ⟨r, hr, hrB⟩
  have htB : w t = B := ht.1.2
  have hat : a < t := ht.1.1.1.lt_of_ne (fun e => haB.ne ((congrArg w e).trans htB))
  refine ⟨t, ⟨hat, ht.1.1.2⟩, htB, fun s hs => ?_⟩
  by_contra! hbad
  have hsb := hs.2.le.trans ht.1.1.2
  obtain ⟨q, hq, hqB⟩ := intermediate_value_Icc hs.1 (hc.mono (Icc_subset_Icc_right hsb))
    (show B ∈ Icc (w a) (w s) from ⟨haB.le, hbad⟩)
  have htq : t ≤ q := ht.2 (show q ∈ A from ⟨⟨hq.1, hq.2.trans hsb⟩, hqB⟩)
  exact hs.2.not_ge (htq.trans hq.2)

theorem Closed.first_slope (h : Closed m f T θ u)
    (h₀ : slope f < B) (hT : B ≤ slope (θ T)) :
    ∃ t ∈ Ioc 0 T, slope (θ t) = B ∧ ∀ s ∈ Ico 0 t, slope (θ s) < B :=
  h.first_slope_between le_rfl le_rfl h.1.le (by rwa [h.2.1]) hT

/-- A single large sample anywhere on the slab gives a first hitting time and
an actual spatial maximizer there, without assuming monotone growth. -/
theorem Closed.first_slope_point (h : Closed m f T θ u)
    (h₀ : slope f < B) (hB : ∃ s ∈ Icc 0 T, ∃ z, B ≤ ‖fderiv ℝ (θ s) z‖) :
    ∃ t ∈ Ioc 0 T, slope (θ t) = B ∧ (∃ x, ‖fderiv ℝ (θ t) x‖ = B) ∧
      ∀ s ∈ Ico 0 t, slope (θ s) < B := by
  obtain ⟨s, hs, z, hz⟩ := hB
  obtain ⟨t, ht, he, hp⟩ := h.first_slope_between le_rfl hs.2 hs.1
    (by rwa [h.2.1]) (hz.trans ((h.rapid_at hs).le_slope z))
  have htT := ht.2.trans hs.2
  obtain ⟨x, hx⟩ := (h.rapid_at ⟨ht.1.le, htT⟩).exists_slope
  exact ⟨t, ⟨ht.1, htT⟩, he, ⟨x, hx.trans he⟩, hp⟩

end LogEuler.Plane
