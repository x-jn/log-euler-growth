/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Problem
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
open Set Filter
open scoped ContDiff Topology NNReal
namespace LogEuler.Plane

/-- A trajectory of the given velocity on a closed slab. Only its continuity
is required at the endpoints. -/
def Characteristic (u : ℝ → Point → Point) (T : ℝ) (X : ℝ → Point) : Prop :=
  ContinuousOn X (Icc 0 T) ∧ ∀ t ∈ Ioo 0 T, HasDerivAt X (u t (X t)) t

variable {m : ℝ → ℝ} {f : Field} {T t : ℝ} {θ : History}
  {u : ℝ → Point → Point} {X Y : ℝ → Point}

/-- Chain rule in a time slab, with the two partial derivatives extracted
from the same space-time differential. -/
theorem Closed.material_derivative (h : Closed m f T θ u)
    (ht : t ∈ Ioo 0 T) (hX : HasDerivAt X (u t (X t)) t) :
    HasDerivAt (fun s => θ s (X s)) 0 t := by
  let D := fderiv ℝ (Function.uncurry θ) (t, X t)
  have hN := Icc_mem_nhds ht.1 ht.2
  have hD : HasFDerivAt (Function.uncurry θ) D (t, X t) :=
    ((h.2.2.1.contDiffAt (prod_mem_nhds hN univ_mem)).differentiableAt (by simp)).hasFDerivAt
  have hslice := h.2.2.2.2.2 t (Ioo_subset_Icc_self ht)
  have htime : D (1, 0) = -fderiv ℝ (θ t) (X t) (u t (X t)) :=
    (hD.comp_hasDerivAt (l := Function.uncurry θ) (l' := D) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (X t)))).unique
      ((hslice.2.2 (X t)).hasDerivAt hN)
  have hspace : D (0, u t (X t)) = fderiv ℝ (θ t) (X t) (u t (X t)) := by
    have hc := hD.comp (g := Function.uncurry θ) (g' := D) (X t)
      ((hasFDerivAt_const (𝕜 := ℝ) t (X t)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (X t)))
    exact DFunLike.congr_fun (hc.unique ((hslice.1.differentiable (by simp)) (X t)).hasFDerivAt)
      (u t (X t))
  have hall : D (1, u t (X t)) = 0 := by
    rw [show ((1 : ℝ), u t (X t)) = (1, 0) + (0, u t (X t)) by simp,
        map_add, htime, hspace, neg_add_cancel]
  rw [← hall]
  exact hD.comp_hasDerivAt (l := Function.uncurry θ) (l' := D) t ((hasDerivAt_id' t).prodMk hX)

/-- Conservation on any subinterval where the curve follows the true field. -/
theorem Closed.conserved_between (h : Closed m f T θ u) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ T) (hab : a ≤ b)
    (hc : ContinuousOn X (Icc a b))
    (hd : ∀ r ∈ Ioo a b, HasDerivAt X (u r (X r)) r) :
    θ b (X b) = θ a (X a) := by
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  have hg : ContinuousOn (fun s => θ s (X s)) (Icc a b) :=
    h.2.2.1.continuousOn.comp (continuousOn_id.prodMk hc)
      fun _ hs => ⟨Icc_subset_Icc ha hb hs, mem_univ _⟩
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope (fun s => θ s (X s)) (fun _ => 0) hab hg
    (fun s hs => h.material_derivative ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩ (hd s hs))
  have hh := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he
  rw [zero_mul] at hh
  exact sub_eq_zero.mp hh.symm

/-- The advected scalar equals its initial value, including at the terminal time. -/
theorem Closed.conserved (h : Closed m f T θ u)
    (hX : Characteristic u T X) (ht : t ∈ Icc 0 T) :
    θ t (X t) = f (X 0) := by
  rw [← h.2.1]
  exact h.conserved_between le_rfl ht.2 ht.1 (hX.1.mono (Icc_subset_Icc_right ht.2))
    (fun s hs => hX.2 s ⟨hs.1, hs.2.trans_le ht.2⟩)

/-- An exact directional derivative identity on the segment between two particles. -/
theorem Closed.segment_derivative (h : Closed m f T θ u)
    (hX : Characteristic u T X) (hY : Characteristic u T Y) (ht : t ∈ Icc 0 T) :
    ∃ z ∈ segment ℝ (X t) (Y t),
      f (Y 0) - f (X 0) = fderiv ℝ (θ t) z (Y t - X t) := by
  rw [← h.conserved hY ht, ← h.conserved hX ht]
  exact domain_mvt
    (fun z _ => (((h.2.2.2.2.2 t ht).1.differentiable (by simp)) z).hasFDerivAt.hasFDerivWithinAt)
    (convex_univ : Convex ℝ (univ : Set Point)) (mem_univ _) (mem_univ _)

/-- Pointwise gradient lower bound on the actual connecting segment. -/
theorem Closed.segment_gradient (h : Closed m f T θ u)
    (hX : Characteristic u T X) (hY : Characteristic u T Y) (ht : t ∈ Icc 0 T) :
    ∃ z ∈ segment ℝ (X t) (Y t),
      |f (Y 0) - f (X 0)| ≤ ‖fderiv ℝ (θ t) z‖ * ‖Y t - X t‖ := by
  obtain ⟨z, hz, he⟩ := h.segment_derivative hX hY ht
  refine ⟨z, hz, ?_⟩
  rw [he, ← Real.norm_eq_abs]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Distinct levels cannot coincide, even at the ends of the slab. -/
theorem Closed.no_collision (h : Closed m f T θ u)
    (hX : Characteristic u T X) (hY : Characteristic u T Y)
    (ha : f (X 0) ≠ f (Y 0)) (ht : t ∈ Icc 0 T) : X t ≠ Y t := by
  intro he
  exact ha ((h.conserved hX ht).symm.trans ((congrArg (θ t) he).trans (h.conserved hY ht)))

/-- A single finite gradient bound for a smooth closed solution. -/
theorem Closed.gradient_bound (h : Closed m f T θ u) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (θ t) z‖ ≤ B := by
  obtain ⟨C, hC⟩ := h.2.2.2.2.1 0 1
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun t ht z => ?_⟩
  apply le_trans _ (le_max_left _ _)
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_one] using hC t ht z

/-- Separation is uniform in both labels and time, up to the size of the initial jump. -/
theorem Closed.separation (h : Closed m f T θ u) :
    ∃ B : ℝ, 0 < B ∧ ∀ X Y : ℝ → Point, Characteristic u T X → Characteristic u T Y →
      ∀ t ∈ Icc 0 T, |f (Y 0) - f (X 0)| / B ≤ ‖Y t - X t‖ := by
  obtain ⟨B, hB, hb⟩ := h.gradient_bound
  refine ⟨B, hB, fun X Y hX hY t ht => ?_⟩
  obtain ⟨z, _, he⟩ := h.segment_gradient hX hY ht
  rw [div_le_iff₀ hB, mul_comm]
  exact he.trans (mul_le_mul_of_nonneg_right (hb t ht z) (norm_nonneg _))

/-- Restriction preserves the one-sided time equation at the new endpoint. -/
theorem Closed.restrict (h : Closed m f T θ u) {S : ℝ} (hS : 0 < S) (hST : S ≤ T) :
    Closed m f S θ u := by
  have hs : Icc (0 : ℝ) S ⊆ Icc 0 T := Icc_subset_Icc_right hST
  have hprod : Icc (0 : ℝ) S ×ˢ (univ : Set Point) ⊆ Icc 0 T ×ˢ univ :=
    prod_mono hs (fun _ hx => hx)
  refine ⟨hS, h.2.1, h.2.2.1.mono hprod, h.2.2.2.1.mono hprod, ?_, ?_⟩
  · intro a b
    obtain ⟨C, hC⟩ := h.2.2.2.2.1 a b
    exact ⟨C, fun t ht => hC t (hs ht)⟩
  · intro t ht
    obtain ⟨hd, hv, hp⟩ := h.2.2.2.2.2 t (hs ht)
    exact ⟨hd, hv, fun x => (hp x).mono hs⟩

/-- No nontrivial global-in-time assumption is needed to pass from unbounded
spatial gradients along a solution to the nonexistence of any closed solution
through its endpoint. Uniqueness rules out a different history for the same datum. -/
theorem breakdown_of_gradient (hu : Unique m) (hf : Rapid f) (hT : 0 < T)
    (hs : ∀ S ∈ Ioo 0 T, Closed m f S θ u)
    (hg : ∀ M : ℝ, ∃ t ∈ Ioo 0 T, ∃ z, M < ‖fderiv ℝ (θ t) z‖) :
    Breakdown m := by
  refine ⟨f, hf, T, hT, θ, u, hs, ?_, ?_⟩
  · rintro ⟨η, v, hv⟩
    obtain ⟨B, _, hb⟩ := hv.gradient_bound
    obtain ⟨s, hst, z, hz⟩ := hg B
    have he := (hu f s θ u η v (hs s hst) (hv.restrict hst.1 hst.2.le)
      s ⟨hst.1.le, le_rfl⟩).1
    rw [he] at hz
    exact hz.not_ge (hb s (Ioo_subset_Icc_self hst) z)
  · intro M
    obtain ⟨s, hst, z, hz⟩ := hg M
    exact ⟨s, ⟨hst.1.le, hst.2⟩, z, hz⟩

/-- A two-particle criterion allowing the particles, the level gap and
the observation time to vary. All samples must come from the same history. -/
theorem breakdown_of_compression (hu : Unique m) (hf : Rapid f) (hT : 0 < T)
    (hs : ∀ S ∈ Ioo 0 T, Closed m f S θ u)
    (hc : ∀ M : ℝ, 0 < M → ∃ t ∈ Ioo 0 T, ∃ X Y : ℝ → Point,
      Characteristic u t X ∧ Characteristic u t Y ∧
      M * ‖Y t - X t‖ < |f (Y 0) - f (X 0)|) :
    Breakdown m := by
  apply breakdown_of_gradient hu hf hT hs
  intro M
  obtain ⟨s, hst, X, Y, hX, hY, he⟩ :=
    hc (max M 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  obtain ⟨z, _, hz⟩ := (hs s hst).segment_gradient hX hY (t := s) ⟨hst.1.le, le_rfl⟩
  exact ⟨s, hst, z, (le_max_left M 1).trans_lt
    (lt_of_mul_lt_mul_right (he.trans_le hz) (norm_nonneg _))⟩

/-- Even if the two trajectories have no common limiting position, shrinking
distance between two fixed, different labels suffices. -/
theorem breakdown_of_approach (hu : Unique m) (hf : Rapid f) (hT : 0 < T)
    (hs : ∀ S ∈ Ioo 0 T, Closed m f S θ u)
    (hX : ∀ S ∈ Ioo 0 T, Characteristic u S X)
    (hY : ∀ S ∈ Ioo 0 T, Characteristic u S Y)
    (ha : f (X 0) ≠ f (Y 0))
    (hd : Tendsto (fun s => ‖Y s - X s‖) (𝓝[<] T) (𝓝 0)) :
    Breakdown m := by
  apply breakdown_of_compression hu hf hT hs
  intro M _
  have hp : M * 0 < |f (Y 0) - f (X 0)| := by
    rw [mul_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr ha.symm)
  have hI : ∀ᶠ s in 𝓝[<] T, s ∈ Ioo 0 T := Ioo_mem_nhdsLT hT
  obtain ⟨s, hsT, he⟩ := (hI.and ((hd.const_mul M).eventually_lt_const hp)).exists
  exact ⟨s, hsT, X, Y, hX s hsT, hY s hsT, he⟩

/-- If the two trajectories have a common limit, every neighborhood of the limit
contains arbitrarily large gradients at **all** sufficiently late times. -/
theorem local_gradient_of_approach (hT : 0 < T)
    (hs : ∀ S ∈ Ioo 0 T, Closed m f S θ u)
    (hX : ∀ S ∈ Ioo 0 T, Characteristic u S X)
    (hY : ∀ S ∈ Ioo 0 T, Characteristic u S Y)
    (ha : f (X 0) ≠ f (Y 0)) {p : Point}
    (hx : Tendsto X (𝓝[<] T) (𝓝 p)) (hy : Tendsto Y (𝓝[<] T) (𝓝 p))
    {V : Set Point} (hV : V ∈ 𝓝 p) (M : ℝ) :
    ∀ᶠ s in 𝓝[<] T, ∃ z ∈ V, M < ‖fderiv ℝ (θ s) z‖ := by
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  have hp : M * ‖p - p‖ < |f (Y 0) - f (X 0)| := by
    rw [sub_self, norm_zero, mul_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr ha.symm)
  have hI : ∀ᶠ s in 𝓝[<] T, s ∈ Ioo 0 T := Ioo_mem_nhdsLT hT
  filter_upwards [hI, hx.eventually (Metric.ball_mem_nhds p hr),
    hy.eventually (Metric.ball_mem_nhds p hr),
    ((hy.sub hx).norm.const_mul M).eventually_lt_const hp] with s hst hx' hy' he
  obtain ⟨z, hz, h⟩ := (hs s hst).segment_gradient (hX s hst) (hY s hst)
    (t := s) ⟨hst.1.le, le_rfl⟩
  exact ⟨z, hrV ((convex_ball p r).segment_subset hx' hy' hz),
    lt_of_mul_lt_mul_right (he.trans_le h) (norm_nonneg _)⟩

/-! ### Recovering trajectories of all nonzero levels

The definition of a closed solution imposes no global growth bound on
the velocity. A nonzero level nevertheless remains in a bounded box by
the weighted scalar estimate. Solve the ODE with the spatial input clipped
to this box, then rule out an exit by transport. -/

private theorem clipped_path (h : Closed m f T θ u) (ht : t ∈ Icc 0 T)
    (x : Point) {R : ℝ} (hR : 0 ≤ R) :
    ∃ X : ℝ → Point, X t = x ∧ ContinuousOn X (Icc 0 T) ∧
      ∀ s ∈ Ioo 0 T, ‖X s‖ ≤ R → HasDerivAt X (u s (X s)) s := by
  let S := Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Point) R
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hu : ContDiffOn ℝ ∞ (Function.uncurry u) S :=
    h.2.2.2.1.mono (prod_mono (fun _ ht => ht) (subset_univ _))
  obtain ⟨K, hk⟩ := hu.exists_lipschitzOnWith (by simp)
    ((convex_Icc _ _).prod (convex_closedBall _ _)) hc
  obtain ⟨C, hb⟩ := hc.exists_bound_of_continuousOn hu.continuousOn
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  let a : ℝ≥0 := ⟨(L : ℝ) * T, mul_nonneg L.val_nonneg h.1.le⟩
  have hRR := neg_le_self hR
  let q := projIcc (-R) R hRR
  let P : Point → Point := fun y => (q y.1, q y.2)
  have hp (y : Point) : P y ∈ Metric.closedBall (0 : Point) R := by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (abs_le.mpr (q y.1).property) (abs_le.mpr (q y.2).property)
  have he (y : Point) (hy : ‖y‖ ≤ R) : P y = y := by
    rw [Prod.norm_def] at hy
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp hy
    change ((projIcc _ _ hRR y.1 : ℝ), (projIcc _ _ hRR y.2 : ℝ)) = y
    rw [projIcc_of_mem hRR (abs_le.mp h₁), projIcc_of_mem hRR (abs_le.mp h₂)]
  have hd (y z : Point) : dist (P y) (P z) ≤ dist y z := by
    have hj (b c : ℝ) : dist (q b) (q c) ≤ dist b c := by
      simpa only [NNReal.coe_one, one_mul] using (LipschitzWith.projIcc hRR).dist_le_mul b c
    rw [Prod.dist_eq, Prod.dist_eq (x := y)]
    exact max_le_max (hj _ _) (hj _ _)
  let W : ℝ → Point → Point := fun s y => u s (P y)
  let t₀ : Icc (0 : ℝ) T := ⟨t, ht⟩
  have hl : IsPicardLindelof W t₀ x a 0 L K := by
    constructor
    · intro s hs
      apply LipschitzOnWith.of_dist_le_mul
      intro y _ z _
      apply (hk.dist_le_mul (s, P y) ⟨hs, hp y⟩ (s, P z) ⟨hs, hp z⟩).trans
      apply mul_le_mul_of_nonneg_left _ K.val_nonneg
      rw [Prod.dist_eq]
      exact max_le ((dist_self _).le.trans dist_nonneg) (hd y z)
    · intro y _
      exact hu.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun s hs => ⟨hs, hp y⟩)
    · intro s hs y _
      exact (hb (s, P y) ⟨hs, hp y⟩).trans (le_max_left C 0)
    · change (L : ℝ) * max (T - t) (t - 0) ≤ L * T - (0 : ℝ≥0)
      rw [NNReal.coe_zero, sub_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ ht.1) ht.2) L.val_nonneg
  obtain ⟨X, hx, hx'⟩ := hl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨X, hx, HasDerivWithinAt.continuousOn hx', fun s hs hxs => ?_⟩
  have hz := (hx' s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  simpa only [W, he _ hxs] using hz

/-- Through every nonzero scalar value there is a trajectory spanning the
whole closed time interval, with no spatial decay assumption on the velocity. -/
theorem Closed.characteristic_nonzero (h : Closed m f T θ u) (ht : t ∈ Icc 0 T)
    {x : Point} (hx : θ t x ≠ 0) :
    ∃ X : ℝ → Point, Characteristic u T X ∧ X t = x := by
  obtain ⟨C, hC⟩ := h.2.2.2.2.1 1 0
  have hc := abs_pos.mpr hx
  let R := |C| / |θ t x| + 1
  have hr : 0 ≤ R := add_nonneg (div_nonneg (abs_nonneg C) hc.le) zero_le_one
  have hlevel (s : ℝ) (hs : s ∈ Icc 0 T) (y : Point) (hy : θ s y = θ t x) : ‖y‖ < R := by
    have hb := hC s hs y
    rw [pow_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs, hy] at hb
    have hu := (le_div_iff₀ hc).mpr (hb.trans (le_abs_self C))
    dsimp [R]
    linarith
  obtain ⟨X, he, hX, hd⟩ := clipped_path h ht x hr
  suffices hh : ∀ s ∈ Icc 0 T, ‖X s‖ < R from
    ⟨X, ⟨hX, fun s hs => hd s hs (hh s (Ioo_subset_Icc_self hs)).le⟩, he⟩
  intro s hs
  by_contra! hs'
  let B := {b : Icc (0 : ℝ) T | R ≤ ‖X b‖}
  have hcB : IsClosed B := isClosed_le continuous_const
    (continuousOn_iff_continuous_domRestrict.mp hX).norm
  obtain ⟨b, hb, hm⟩ := hcB.isCompact.exists_isMinOn (show B.Nonempty from ⟨⟨s, hs⟩, hs'⟩)
    (f := fun b => |(b : ℝ) - t|) (continuous_subtypeVal.sub continuous_const).abs.continuousOn
  have hgd (r : ℝ) (hrt : r ∈ Ioo 0 T) (hrb : |r - t| < |(b : ℝ) - t|) :
      HasDerivAt X (u r (X r)) r := by
    apply hd r hrt
    apply le_of_not_gt
    intro hr'
    exact hrb.not_ge (hm (a := ⟨r, Ioo_subset_Icc_self hrt⟩) hr'.le)
  apply (hlevel b b.property (X b) _).not_ge hb
  rw [← he]
  rcases le_total (b : ℝ) t with hbt | htb
  · symm
    apply h.conserved_between b.property.1 ht.2 hbt (hX.mono (Icc_subset_Icc b.property.1 ht.2))
    intro r hr'
    apply hgd r ⟨b.property.1.trans_lt hr'.1, hr'.2.trans_le ht.2⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hr'.2.le), abs_of_nonpos (sub_nonpos.mpr hbt)]
    exact neg_lt_neg (sub_lt_sub_right hr'.1 t)
  · apply h.conserved_between ht.1 b.property.2 htb (hX.mono (Icc_subset_Icc ht.1 b.property.2))
    intro r hr'
    apply hgd r ⟨ht.1.trans_lt hr'.1, hr'.2.trans_le b.property.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hr'.1.le), abs_of_nonneg (sub_nonneg.mpr htb)]
    exact sub_lt_sub_right hr'.2 t

/-- The set of attained nonzero scalar levels is preserved in both directions. -/
theorem Closed.nonzero_range (h : Closed m f T θ u) (ht : t ∈ Icc 0 T)
    {c : ℝ} (hc : c ≠ 0) : c ∈ range (θ t) ↔ c ∈ range f := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨X, hX, he⟩ := h.characteristic_nonzero ht (hx ▸ hc : θ t x ≠ 0)
    exact ⟨X 0, (h.conserved hX ht).symm.trans (he ▸ hx)⟩
  · rintro ⟨x, hx⟩
    have h0 : θ 0 x ≠ 0 := by
      rw [h.2.1, hx]
      exact hc
    obtain ⟨X, hX, he⟩ := h.characteristic_nonzero ⟨le_rfl, h.1.le⟩ h0
    exact ⟨X t, (h.conserved hX ht).trans (he ▸ hx)⟩

/-- Maximum principle, expressed as preservation of every nonnegative bound.
No real-valued supremum of an unbounded set is used. -/
theorem Closed.bound_iff (h : Closed m f T θ u) (ht : t ∈ Icc 0 T) {A : ℝ} (ha : 0 ≤ A) :
    (∀ x, |θ t x| ≤ A) ↔ ∀ x, |f x| ≤ A := by
  constructor
  · intro hθ x
    by_cases hx : f x = 0
    · rwa [hx, abs_zero]
    obtain ⟨y, hy⟩ := (h.nonzero_range ht hx).mpr ⟨x, rfl⟩
    rw [← hy]
    exact hθ y
  · intro hf x
    by_cases hx : θ t x = 0
    · rwa [hx, abs_zero]
    obtain ⟨y, hy⟩ := (h.nonzero_range ht hx).mp ⟨x, rfl⟩
    rw [← hy]
    exact hf y

/-- A large derivative is witnessed by a secant joining two nonzero levels
in any prescribed neighborhood of the test point. -/
private theorem large_secant {g : Field} (hg : ContDiff ℝ ∞ g)
    {M : ℝ} (hM : 0 ≤ M) {p : Point} (hp : M < ‖fderiv ℝ g p‖)
    {V : Set Point} (ho : IsOpen V) (hpV : p ∈ V) :
    ∃ x ∈ V, ∃ y ∈ V, g x ≠ 0 ∧ g y ≠ 0 ∧ M * ‖y - x‖ < |g y - g x| := by
  have hex : ∃ x ∈ V, g x ≠ 0 ∧ M < ‖fderiv ℝ g x‖ := by
    by_contra! hn
    have hzero : g =ᶠ[𝓝 p] Function.const Point 0 := by
      have hh := (hg.continuous_fderiv (by simp)).norm.continuousAt (x := p)
      filter_upwards [ho.mem_nhds hpV, continuousAt_const.eventually_lt hh hp] with y hy he
      show g y = 0
      by_contra hne
      exact he.not_ge (hn y hy hne)
    rw [hzero.fderiv_eq, fderiv_const, Pi.zero_apply, norm_zero] at hp
    exact hp.not_ge hM
  obtain ⟨x, hx, hnx, hdx⟩ := hex
  by_contra! hn
  apply hdx.not_ge
  apply ((hg.differentiable (by simp)) x).hasFDerivAt.le_of_lip' hM
  filter_upwards [ho.mem_nhds hx, hg.continuous.continuousAt.eventually_ne hnx] with y hy hny
  rw [Real.norm_eq_abs]
  exact hn x hx y hy hnx hny

/-- Exact characterization on open convex windows. Both levels can be taken
nonzero, the particles can vary freely, and the norm is that of the differential
for the coordinate maximum norm used in the plane specification. -/
theorem Closed.gradient_iff_compression (h : Closed m f T θ u) (ht : t ∈ Icc 0 T)
    {M : ℝ} (hM : 0 ≤ M)
    {V : Set Point} (ho : IsOpen V) (hc : Convex ℝ V) :
    (∃ p ∈ V, M < ‖fderiv ℝ (θ t) p‖) ↔
      ∃ X Y : ℝ → Point, Characteristic u T X ∧ Characteristic u T Y ∧
        X t ∈ V ∧ Y t ∈ V ∧ f (X 0) ≠ 0 ∧ f (Y 0) ≠ 0 ∧
        M * ‖Y t - X t‖ < |f (Y 0) - f (X 0)| := by
  constructor
  · rintro ⟨p, hpV, hp⟩
    obtain ⟨x, hx, y, hy, hnx, hny, hd⟩ :=
      large_secant (h.2.2.2.2.2 t ht).1 hM hp ho hpV
    obtain ⟨X, hX, rfl⟩ := h.characteristic_nonzero ht hnx
    obtain ⟨Y, hY, rfl⟩ := h.characteristic_nonzero ht hny
    refine ⟨X, Y, hX, hY, hx, hy, ?_⟩
    rw [← h.conserved hX ht, ← h.conserved hY ht]
    exact ⟨hnx, hny, hd⟩
  · rintro ⟨X, Y, hX, hY, hx, hy, _, _, hd⟩
    obtain ⟨z, hz, hle⟩ := h.segment_gradient hX hY ht
    exact ⟨z, hc.segment_subset hx hy hz, lt_of_mul_lt_mul_right
      (hd.trans_le hle) (norm_nonneg _)⟩

/-- For a fixed symbol with uniqueness, breakdown is equivalent to arbitrary
compression on a single history. Tests can be confined to arbitrarily late
times, arbitrarily short chords, and nonzero scalar values. The levels and
particles may depend on the scale. -/
theorem breakdown_iff_compression (hu : Unique m) :
    Breakdown m ↔
    ∃ f, Rapid f ∧ ∃ T : ℝ, 0 < T ∧ ∃ θ u,
      (∀ S ∈ Ioo 0 T, Closed m f S θ u) ∧
      ∀ a ∈ Ioo 0 T, ∀ r : ℝ, 0 < r → ∀ M : ℝ, 0 < M →
        ∃ t ∈ Ioo a T, ∃ X Y : ℝ → Point,
          Characteristic u t X ∧ Characteristic u t Y ∧
          f (X 0) ≠ 0 ∧ f (Y 0) ≠ 0 ∧ ‖Y t - X t‖ < r ∧
          M * ‖Y t - X t‖ < |f (Y 0) - f (X 0)| := by
  constructor
  · rintro ⟨f, hf, T, hT, θ, u, hs, _, hg⟩
    refine ⟨f, hf, T, hT, θ, u, hs, ?_⟩
    intro a ha r hr M hM
    obtain ⟨B, _, hb⟩ := (hs a ha).gradient_bound
    obtain ⟨s, hst, z, hz⟩ := hg (max M B)
    have has : a < s := by
      apply lt_of_not_ge
      intro hsa
      exact hz.not_ge ((hb s ⟨hst.1, hsa⟩ z).trans (le_max_right _ _))
    have hsol := hs s ⟨ha.1.trans has, hst.2⟩
    have hl := hsol.gradient_iff_compression (t := s) ⟨hsol.1.le, le_rfl⟩ hM.le
      Metric.isOpen_ball (convex_ball z (r / 2))
    obtain ⟨X, Y, hX, hY, hx, hy, hnx, hny, hgap⟩ := hl.mp
      ⟨z, Metric.mem_ball_self (half_pos hr), (le_max_left M B).trans_lt hz⟩
    refine ⟨s, ⟨has, hst.2⟩, X, Y, hX, hY, hnx, hny, ?_, hgap⟩
    rw [← dist_eq_norm]
    have hd := (dist_triangle_right (Y s) (X s) z).trans_lt
      (add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hx))
    rwa [add_halves] at hd
  · rintro ⟨f, hf, T, hT, θ, u, hs, hc⟩
    apply breakdown_of_compression hu hf hT hs
    intro M hM
    obtain ⟨s, hst, X, Y, hX, hY, _, _, _, hgap⟩ :=
      hc (T / 2) ⟨half_pos hT, half_lt_self hT⟩ 1 zero_lt_one M hM
    exact ⟨s, ⟨(half_pos hT).trans hst.1, hst.2⟩, X, Y, hX, hY, hgap⟩

end LogEuler.Plane
