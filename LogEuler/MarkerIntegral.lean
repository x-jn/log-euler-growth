/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Marker

/-! Marker estimates specialized to the exact single logarithm. -/
@[expose] public section
noncomputable section
open Set Real
namespace LogEuler.Plane

variable {f : Field} {T L t d R b B M : ℝ} {θ : History} {u : ℝ → Point → Point}

theorem Closed.axis_product_rate (h : Closed single f T θ u) (ho : OddOdd f)
    (ht : t ∈ Icc 0 T) {x : Point} (hx : ‖x‖ ≤ R) (hx₁ : 0 < x.1) (hx₂ : 0 < x.2)
    (hc : ∀ z : Point, ‖z‖ ≤ R → d ≤ -(fderiv ℝ (u t) z (1, 0)).1)
    (hw : ∀ z : Point, ‖z‖ ≤ R → ∀ w : Point, ‖w‖ ≤ R →
      -(fderiv ℝ (u t) w (1, 0)).1 - (-(fderiv ℝ (u t) z (1, 0)).1) ≤ B) :
    (u t x).1 + d * x.1 ≤ 0 ∧
    (u t x).1 * x.2 + x.1 * (u t x).2 ≤ B * (x.1 * x.2) :=
  h.axis_product_rate_of_symbol SymbolBound.single_bound unique_single
    ho ht hx hx₁ hx₂ hc hw

theorem Closed.trace_growth_oscillation (h : Closed single f T θ u) (ho : OddOdd f)
    (hb : 0 < b) (hM : 0 ≤ M) (hi : M * b ≤ |f (b,b)|) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x - y‖)
    (hd : 0 ≤ d) (hB : 0 ≤ B) (he : exp ((d + B) * T) * b < R)
    (hc : ∀ t ∈ Icc 0 T, ∀ z : Point, ‖z‖ ≤ R → d ≤ -(fderiv ℝ (u t) z (1, 0)).1)
    (hw : ∀ t ∈ Icc 0 T, ∀ z : Point, ‖z‖ ≤ R → ∀ w : Point, ‖w‖ ≤ R →
      -(fderiv ℝ (u t) w (1, 0)).1 - (-(fderiv ℝ (u t) z (1, 0)).1) ≤ B) :
    ∃ t ∈ Icc 0 T, M * exp (d * T) ≤ slope (θ t) :=
  h.trace_growth_oscillation_of_symbol SymbolBound.single_bound unique_single
    ho hb hM hi hL hu hd hB he hc hw

theorem Closed.trace_growth_integral (h : Closed single f T θ u) (ho : OddOdd f)
    (hb : 0 < b) (hM : 0 ≤ M) (hi : M * b ≤ f (b,b)) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x - y‖)
    (hd : 0 < d) (he : exp (3 * d * T) * b < R)
    (hc : ∀ t ∈ Icc 0 T, 2 * d ≤ -(fderiv ℝ (u t) 0 (1, 0)).1)
    (hw : ∀ t ∈ Icc 0 T, ∀ x : Point, ‖x‖ ≤ R →
      |-(fderiv ℝ (u t) x (1, 0)).1 - (-(fderiv ℝ (u t) 0 (1, 0)).1)| ≤ d) :
    ∃ t ∈ Icc 0 T, M * exp (d * T) ≤ slope (θ t) :=
  h.trace_growth_of_symbol SymbolBound.single_bound unique_single
    ho hb hM hi hL hu hd he hc hw

end LogEuler.Plane
