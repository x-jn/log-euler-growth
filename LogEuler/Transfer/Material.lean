/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Edge
public import LogEuler.All.Marker

/-! Signed compression in both coordinate equations on a common ball. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

open Saddle
variable {T t R d : ℝ} {u : Wind} {f : Field} {θ : History}

/-- Only the horizontal derivative is tested. The vertical rate follows from
the zero divergence of the original Fourier multiplier. -/
theorem rate_on_ball (h : Closed single f T θ u) (ho : OddOdd f)
    (ht : t ∈ Icc 0 T) {x : Point} (hx : ‖x‖ ≤ R) (hx₁ : 0 < x.1) (hx₂ : 0 < x.2)
    (hc : ∀ z : Point, ‖z‖ ≤ R → d ≤ -(fderiv ℝ (u t) z (1, 0)).1) :
    (u t x).1 + d * x.1 ≤ 0 ∧ d * x.2 ≤ (u t x).2 := by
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
  have ha : (u t a).1 = 0 := (h.axes unique_single ho ht x.2).1
  have hb : (u t b).2 = 0 := (h.axes unique_single ho ht x.1).2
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
  have hdiv := (h.2.2.2.2.2 t ht).2.1.divergence_of_bound SymbolBound.single_bound (h.rapid_at ht).moments w
  rw [ez,ew]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (hc z hzr) hx₁.le]
  · rw [mul_comm d]
    exact mul_le_mul_of_nonneg_left (by linarith only [hc w hwr,hdiv]) hx₂.le

theorem compression (h : Closed single f T θ u) (ho : OddOdd f) (ht : t ∈ Icc 0 T)
    {X : ℝ → Point} (hx : Characteristic u T X)
    (hb : ∀ s ∈ Icc 0 t, ‖X s‖ ≤ R ∧ 0 < (X s).1 ∧ 0 < (X s).2)
    (hc : ∀ s ∈ Icc 0 T, ∀ z : Point, ‖z‖ ≤ R → d ≤ -(fderiv ℝ (u s) z (1,0)).1) :
    exp (d*t) * (X t).1 ≤ (X 0).1 ∧ (X 0).2 ≤ exp (-(d*t)) * (X t).2 := by
  have hit : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      (u s (X s)).1 + d * (X s).1 ≤ 0 ∧ d * (X s).2 ≤ (u s (X s)).2 := by
    have hi := Ioo_subset_Icc_self hs
    have ht' := Ioo_subset_Icc_self (hit hs)
    obtain ⟨hz,h1,h2⟩ := hb s hi
    exact rate_on_ball h ho ht' hz h1 h2 (hc s ht')
  have hh : t ∈ Icc 0 t := ⟨ht.1,le_rfl⟩
  constructor
  · exact axis_weighted_comparison (D := fun s => (u s (X s)).1)
      (hx.1.fst.mono (Icc_subset_Icc_right ht.2))
      (fun s hs => hx.first_derivative s (hit hs)) (fun s hs => (hd s hs).1) hh
  · have h' := axis_weighted_comparison (D := fun s => -(u s (X s)).2) (a := -d)
      (hx.1.snd.neg.mono (Icc_subset_Icc_right ht.2))
      (fun s hs => (hx.second_derivative s (hit hs)).neg)
      (fun s hs => by dsimp; linarith only [(hd s hs).2]) hh
    simpa only [Pi.neg_apply,neg_mul,mul_neg,neg_le_neg_iff] using h'

end LogEuler.Plane.Transfer
