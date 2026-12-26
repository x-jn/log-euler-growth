/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Precision.Core
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A vertical-axis derivative gives a lower bound with the exact initial prefactor. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace LogEuler.Plane.Precision

open Steady

variable {M S d r R L : ℝ} {f : Field} {θ : History} {u : ℝ → Point → Point}

/-- Follow a point with independent initial horizontal and vertical coordinates.
The estimate does not require a lower bound on its scalar amplitude. -/
private theorem transported_value (h : Closed single f S θ u) (ho : OddOdd f) (hL : 0 ≤ L)
    (hu : GlobalLip u S L) (hc : Compress u S R d) (he : exp (L*S)*r < R)
    {x b : ℝ} (hx : x ∈ Ioo (0:ℝ) r) (hb : b ∈ Ioo (0:ℝ) r) :
    ∀ t ∈ Icc 0 S, f (x,b) * exp (d*t) ≤ x * slope (θ t) := by
  obtain ⟨X,hX,hX₀⟩ := h.path hL hu (t := 0) ⟨le_rfl,h.1.le⟩ (x,b)
  have hstay (s : ℝ) (hs : s ∈ Icc 0 S) : ‖X s‖ ≤ R ∧ 0 < (X s).1 := by
    obtain ⟨hp,_,h₁,h₂,_⟩ := h.axis_distortion ho hL hu hX hs
    simp only [hX₀, abs_of_pos hx.1, abs_of_pos hb.1] at hp h₁ h₂
    have hl {z : ℝ} (hz : z ∈ Ioo (0:ℝ) r) : exp (L*s)*z ≤ R :=
      (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL))
        hz.2.le hz.1.le (exp_pos _).le).trans he.le
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨max_le (h₁.trans (hl hx)) (h₂.trans (hl hb)), hp.mp hx.1⟩
  intro t ht
  have hcomp : exp (d*t) * (X t).1 ≤ x := by
    rcases ht.1.eq_or_lt with ht₀ | ht₀
    · rw [← ht₀, mul_zero, exp_zero, one_mul, hX₀]
    have hXt : Characteristic u t X :=
      ⟨hX.1.mono (Icc_subset_Icc_right ht.2), fun s hs => hX.2 s ⟨hs.1, hs.2.trans_le ht.2⟩⟩
    have he' := (h.restrict ht₀ ht.2).axis_compress ho hXt
      (fun s hs => hstay s (Icc_subset_Icc_right ht.2 hs))
      (fun s hs => hc s (Icc_subset_Icc_right ht.2 hs))
    rwa [hX₀] at he'
  have hs := (h.parity unique_single ho ht).1.marker_slope (h.rapid_at ht) (X t)
  rw [h.conserved hX ht, hX₀, abs_of_pos (hstay t ht).2] at hs
  calc
    _ ≤ slope (θ t) * (X t).1 * exp (d*t) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hs) (exp_pos _).le
    _ = exp (d*t) * (X t).1 * slope (θ t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcomp (h.rapid_at ht).slope_nonneg

/-- Take the right derivative at the vertical axis, with a fixed positive
height. All the transported values come from the same smooth solution. -/
theorem exact_lower (h : Closed single f S θ u) (ho : OddOdd f) (hL : 0 ≤ L)
    (hu : GlobalLip u S L) (hc : Compress u S R d) (he : exp (L*S)*r < R)
    (hb : ∃ b ∈ Ioo (0:ℝ) r, fderiv ℝ f (0,b) (1,0) = M) :
    ∀ t ∈ Icc 0 S, M * exp (d*t) ≤ slope (θ t) := by
  obtain ⟨b,hb,hm⟩ := hb
  have hf : Rapid f := by rw [← h.2.1]; exact h.rapid_at ⟨le_rfl,h.1.le⟩
  have hz : f (0,b) = 0 := ho.vanish (by simp)
  have hd : HasDerivAt (fun x : ℝ => f (x,b)) M 0 := by
    rw [← hm]
    exact (hf.1.differentiable (by simp) (0,b)).hasFDerivAt.comp_hasDerivAt
      (f := fun x : ℝ => (x,b)) 0 ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 b))
  intro t ht
  apply le_of_tendsto (hd.tendsto_slope_zero_right.mul_const (exp (d*t)))
  filter_upwards [Ioo_mem_nhdsGT (hb.1.trans hb.2)] with x hx
  rw [smul_eq_mul, zero_add, hz, sub_zero, mul_assoc, inv_mul_le_iff₀ hx.1]
  exact transported_value h ho hL hu hc he hx hb t ht

end LogEuler.Plane.Precision
