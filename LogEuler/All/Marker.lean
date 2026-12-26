/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Marker
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! For any symbol with the required polynomial bound and a unique flow, follow a marker
up to its first exit. Incompressibility cancels
the central strain in the derivative of the product of its coordinates. This
bounds the initial cost in terms of the desired gain and the local oscillation. -/
@[expose] public section
noncomputable section
open Set Real
open scoped ContDiff
namespace LogEuler.Plane

variable {m : ℝ → ℝ} {f : Field} {T L t d R b B M : ℝ} {θ : History}
  {u : ℝ → Point → Point} {X : ℝ → Point}

/-- Stop at the first point outside the open ball, or at the final time. -/
private theorem marker_stop (hT : 0 ≤ T) (hx : ContinuousOn X (Icc 0 T)) (R : ℝ) :
    ∃ t ∈ Icc 0 T, (∀ s ∈ Ioo 0 t, ‖X s‖ ≤ R) ∧ (t = T ∨ R ≤ ‖X t‖) := by
  let S := Icc 0 T ∩ (fun s => ‖X s‖) ⁻¹' Ici R
  by_cases hn : S.Nonempty
  · have hk : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hx.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨t, ht, hmin⟩ := hk.exists_isLeast hn
    refine ⟨t, ht.1, fun s hs => ?_, Or.inr ht.2⟩
    by_contra! hbad
    exact hs.2.not_ge (hmin ⟨⟨hs.1.le, hs.2.le.trans ht.1.2⟩, hbad.le⟩)
  · refine ⟨T, ⟨hT, le_rfl⟩, fun s hs => ?_, Or.inl rfl⟩
    by_contra! hbad
    exact hn ⟨s, Ioo_subset_Icc_self hs, hbad.le⟩

/-- The two normal velocities sample the horizontal strain on two different
segments. Their sum after division by the corresponding coordinates is
bounded by the spatial oscillation of the strain. -/
theorem Closed.axis_product_rate_of_symbol (h : Closed m f T θ u)
    (hm : SymbolBound m) (huniq : Unique m) (ho : OddOdd f)
    (ht : t ∈ Icc 0 T) {x : Point} (hx : ‖x‖ ≤ R) (hx₁ : 0 < x.1) (hx₂ : 0 < x.2)
    (hc : ∀ z : Point, ‖z‖ ≤ R → d ≤ -(fderiv ℝ (u t) z (1, 0)).1)
    (hw : ∀ z : Point, ‖z‖ ≤ R → ∀ w : Point, ‖w‖ ≤ R →
      -(fderiv ℝ (u t) w (1, 0)).1 - (-(fderiv ℝ (u t) z (1, 0)).1) ≤ B) :
    (u t x).1 + d * x.1 ≤ 0 ∧
    (u t x).1 * x.2 + x.1 * (u t x).2 ≤ B * (x.1 * x.2) := by
  have hc' : ContDiff ℝ ∞ (u t) := h.2.2.2.1.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)
  let a : Point := (0, x.2)
  let b : Point := (x.1, 0)
  obtain ⟨z, hz, ez⟩ := domain_mvt
    (fun y _ => ((hc'.differentiable (by simp) y).hasFDerivAt.fst).hasFDerivWithinAt)
    (convex_univ : Convex ℝ (univ : Set Point)) (mem_univ a) (mem_univ x)
  obtain ⟨w, hw', ew⟩ := domain_mvt
    (fun y _ => ((hc'.differentiable (by simp) y).hasFDerivAt.snd).hasFDerivWithinAt)
    (convex_univ : Convex ℝ (univ : Set Point)) (mem_univ b) (mem_univ x)
  have ha : (u t a).1 = 0 := (h.axes huniq ho ht x.2).1
  have hb : (u t b).2 = 0 := (h.axes huniq ho ht x.1).2
  change (u t x).1 - (u t a).1 = (fderiv ℝ (u t) z (x - a)).1 at ez
  change (u t x).2 - (u t b).2 = (fderiv ℝ (u t) w (x - b)).2 at ew
  rw [ha, sub_zero, show x - a = x.1 • ((1, 0) : Point) by ext <;> simp [a],
    map_smul, Prod.smul_fst, smul_eq_mul] at ez
  rw [hb, sub_zero, show x - b = x.2 • ((0, 1) : Point) by ext <;> simp [b],
    map_smul, Prod.smul_snd, smul_eq_mul] at ew
  have hseg {y v : Point} (hy : ‖y‖ ≤ ‖x‖) (hv : v ∈ segment ℝ y x) : ‖v‖ ≤ R :=
    mem_closedBall_zero_iff.mp ((convex_closedBall (0 : Point) R).segment_subset
      (mem_closedBall_zero_iff.mpr (hy.trans hx)) (mem_closedBall_zero_iff.mpr hx) hv)
  have hzr := hseg (by simp [a, Prod.norm_def]) hz
  have hwr := hseg (by simp [b, Prod.norm_def]) hw'
  have hdiv := (h.2.2.2.2.2 t ht).2.1.divergence_of_bound hm (h.rapid_at ht).moments w
  have hdiff : (fderiv ℝ (u t) z (1, 0)).1 + (fderiv ℝ (u t) w (0, 1)).2 ≤ B := by
    linarith only [hw z hzr w hwr, hdiv]
  rw [ez, ew]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (hc z hzr) hx₁.le]
  · linarith only [mul_le_mul_of_nonneg_right hdiff (mul_nonneg hx₁.le hx₂.le)]

/-- The first coordinate shrinks and the product may grow only at the
oscillation rate. Both conclusions include the stopping time itself. -/
private theorem marker_bounds (hx : Characteristic u T X) (ht : t ∈ Icc 0 T)
    (hr : ∀ s ∈ Ioo 0 t, (u s (X s)).1 + d * (X s).1 ≤ 0 ∧
      (u s (X s)).1 * (X s).2 + (X s).1 * (u s (X s)).2 ≤ B * ((X s).1 * (X s).2)) :
    exp (d * t) * (X t).1 ≤ (X 0).1 ∧
    (X t).1 * (X t).2 ≤ exp (B * t) * ((X 0).1 * (X 0).2) := by
  have hc := hx.1.mono (Icc_subset_Icc_right ht.2)
  have hsub (s : ℝ) (hs : s ∈ Ioo 0 t) : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
  have ht' : t ∈ Icc 0 t := ⟨ht.1, le_rfl⟩
  refine ⟨axis_weighted_comparison hc.fst
    (fun s hs => hx.first_derivative s (hsub s hs)) (fun s hs => (hr s hs).1) ht', ?_⟩
  have hprod := axis_weighted_comparison (a := -B) (hc.fst.mul hc.snd)
    (fun s hs => (hx.first_derivative s (hsub s hs)).mul (hx.second_derivative s (hsub s hs)))
    (fun s hs => by
      simp only [Pi.mul_apply, neg_mul]
      linarith only [(hr s hs).2]) ht'
  rw [neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _)] at hprod
  exact hprod

/-- An exit can only be vertical. The height of the marker then converts the
product bound into the full required horizontal compression. -/
private theorem marker_at_exit {x : Point} (ht : t ∈ Icc 0 T) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hb : 0 < b) (he : exp ((d + B) * T) * b < R) (hr : R ≤ ‖x‖)
    (hx₁ : 0 < x.1) (hx₂ : 0 < x.2) (hc : exp (d * t) * x.1 ≤ b)
    (hp : x.1 * x.2 ≤ exp (B * t) * (b * b)) : exp (d * T) * x.1 ≤ b := by
  have ht' := ht.1.trans ht.2
  have hbR : b < R := lt_of_le_of_lt
    (le_mul_of_one_le_left hb.le (one_le_exp (by positivity))) he
  have hle : x.1 ≤ b :=
    (le_mul_of_one_le_left hx₁.le (one_le_exp (mul_nonneg hd ht.1))).trans hc
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hx₁, abs_of_pos hx₂] at hr
  have hR₂ := (le_max_iff.mp hr).resolve_left (hle.trans_lt hbR).not_ge
  apply le_of_mul_le_mul_right _ hx₂
  calc
    _ = exp (d * T) * (x.1 * x.2) := mul_assoc _ _ _
    _ ≤ exp (d * T) * (exp (B * t) * (b * b)) := mul_le_mul_of_nonneg_left hp (exp_pos _).le
    _ = exp (d * T + B * t) * b * b := by rw [exp_add]; ring
    _ ≤ exp ((d + B) * T) * b * b := by
      have hl : d * T + B * t ≤ (d + B) * T := by
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 hB)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr hl) hb.le) hb.le
    _ ≤ b * x.2 := by
      rw [mul_comm b x.2]
      exact mul_le_mul_of_nonneg_right (he.le.trans hR₂) hb.le

/-- A lower strain bound `d` and a spatial oscillation bound `B` cost
only `exp ((d+B) T)` in initial radius, independently of the velocity's
Lipschitz constant. The observation time need not be terminal. -/
theorem Closed.trace_growth_oscillation_of_symbol (h : Closed m f T θ u)
    (hm : SymbolBound m) (huniq : Unique m) (ho : OddOdd f)
    (hb : 0 < b) (hM : 0 ≤ M) (hi : M * b ≤ |f (b,b)|) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x - y‖)
    (hd : 0 ≤ d) (hB : 0 ≤ B) (he : exp ((d + B) * T) * b < R)
    (hc : ∀ t ∈ Icc 0 T, ∀ z : Point, ‖z‖ ≤ R → d ≤ -(fderiv ℝ (u t) z (1, 0)).1)
    (hw : ∀ t ∈ Icc 0 T, ∀ z : Point, ‖z‖ ≤ R → ∀ w : Point, ‖w‖ ≤ R →
      -(fderiv ℝ (u t) w (1, 0)).1 - (-(fderiv ℝ (u t) z (1, 0)).1) ≤ B) :
    ∃ t ∈ Icc 0 T, M * exp (d * T) ≤ slope (θ t) := by
  obtain ⟨X, hx, hx0⟩ := h.path hL hu (t := 0) ⟨le_rfl, h.1.le⟩ (b, b)
  have hpos (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < (X s).1 ∧ 0 < (X s).2 := by
    obtain ⟨h₁, h₂, -⟩ := h.axis_distortion_of_unique huniq ho hL hu hx hs
    rw [hx0] at h₁ h₂
    exact ⟨h₁.mp hb, h₂.mp hb⟩
  obtain ⟨t, ht, hstay, hstop⟩ := marker_stop h.1.le hx.1 R
  obtain ⟨hc₁, hp⟩ := marker_bounds (d := d) (B := B) hx ht (fun s hs => by
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    exact h.axis_product_rate_of_symbol hm huniq ho hs' (hstay s hs) (hpos s hs').1 (hpos s hs').2
      (hc s hs') (hw s hs'))
  rw [hx0] at hc₁ hp
  obtain ⟨hx₁, hx₂⟩ := hpos t ht
  have hgain : exp (d * T) * (X t).1 ≤ b := by
    rcases hstop with rfl | hexit
    · exact hc₁
    · exact marker_at_exit ht hd hB hb he hexit hx₁ hx₂ hc₁ hp
  have hs := (h.parity huniq ho ht).1.marker_slope (h.rapid_at ht) (X t)
  rw [h.conserved hx ht, hx0, abs_of_pos hx₁] at hs
  refine ⟨t, ht, le_of_mul_le_mul_right ?_ hx₁⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hgain hM).trans (hi.trans hs)

/-- Centered strain control, with a stopping time in the closed smooth slab. -/
theorem Closed.trace_growth_of_symbol (h : Closed m f T θ u)
    (hm : SymbolBound m) (huniq : Unique m) (ho : OddOdd f)
    (hb : 0 < b) (hM : 0 ≤ M) (hi : M * b ≤ f (b,b)) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x - y‖)
    (hd : 0 < d) (he : exp (3 * d * T) * b < R)
    (hc : ∀ t ∈ Icc 0 T, 2 * d ≤ -(fderiv ℝ (u t) 0 (1, 0)).1)
    (hw : ∀ t ∈ Icc 0 T, ∀ x : Point, ‖x‖ ≤ R →
      |-(fderiv ℝ (u t) x (1, 0)).1 - (-(fderiv ℝ (u t) 0 (1, 0)).1)| ≤ d) :
    ∃ t ∈ Icc 0 T, M * exp (d * T) ≤ slope (θ t) := by
  refine h.trace_growth_oscillation_of_symbol hm huniq ho hb hM (hi.trans (le_abs_self _)) hL hu hd.le
    (R := R) (B := 2 * d) (by positivity) ?_ ?_ ?_
  · rwa [show d + 2 * d = 3 * d by ring]
  · intro t ht z hz
    linarith only [hc t ht, (abs_le.mp (hw t ht z hz)).1]
  · intro t ht z hz w hw'
    linarith only [(abs_le.mp (hw t ht z hz)).1, (abs_le.mp (hw t ht w hw')).2]

end LogEuler.Plane
