/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Saddle.Core
import LogEuler.Axis
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Uniform dependence on labels and invariance of a material horizontal axis. -/
@[expose] public section
noncomputable section
open Real Set
namespace LogEuler.Plane.Saddle

variable {m : ℝ → ℝ} {f : Field} {u : Wind} {θ : History} {T t L : ℝ} {Φ : Flow}

/-- A single spatial Lipschitz constant works for all pairs of times. -/
theorem tracks (h : Closed m f T θ u) (hL : 0 ≤ L) (hs : Separates u T L) :
    ∃ Φ : Flow, Tracks u T Φ := by
  obtain ⟨Φ, hp, hc, hb⟩ := h.bilipschitz_flow hL hs
  refine ⟨Φ, hp, hc, exp (L * T), ?_, ?_⟩
  · exact exp_zero ▸ exp_le_exp.mpr (mul_nonneg hL h.1.le)
  · intro t ht s hs x y
    have hst : |s - t| ≤ T := abs_le.mpr
      ⟨by linarith [ht.2, hs.1], by linarith [ht.1, hs.2]⟩
    exact (hb t ht s hs x y).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hL))
        (norm_nonneg _))

/-- Propagate the vanishing of one scalar coordinate through an arbitrary
time in the slab. Only interior derivatives are needed. -/
private theorem vanish {Y D : ℝ → ℝ} (hc : ContinuousOn Y (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt Y (D s) s)
    (hb : ∀ s ∈ Ioo 0 T, |D s| ≤ L * |Y s|) (ht : t ∈ Icc 0 T) (hz : Y t = 0) :
    ∀ r ∈ Icc 0 T, Y r = 0 := by
  have hsq (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun r => Y r ^ 2) (2 * Y s * D s) s := by
    simpa using (hd s hs).fun_pow 2
  have hprod (s : ℝ) (hs : s ∈ Ioo 0 T) : |Y s * D s| ≤ L * Y s ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (hb s hs) (abs_nonneg _)).trans_eq ?_
    rw [← mul_assoc, mul_comm _ L, mul_assoc, ← pow_two, sq_abs]
  have h₀ := axis_weighted_comparison (Y := fun s => -(Y s ^ 2))
    (D := fun s => -(2 * Y s * D s)) (a := 2 * L) (hc.pow 2).neg
    (fun s hs => (hsq s hs).neg) (fun s hs => by linarith [(abs_le.mp (hprod s hs)).1]) ht
  simp only [hz, zero_pow (by decide : 2 ≠ 0), neg_zero, mul_zero, neg_nonneg] at h₀
  intro r hr
  have h₁ := axis_weighted_comparison (Y := fun s => Y s ^ 2) (a := -2 * L)
    (hc.pow 2) hsq (fun s hs => by linarith [(abs_le.mp (hprod s hs)).2]) hr
  exact sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right (h₁.trans h₀) (exp_pos _)) (sq_nonneg _))

/-- A trajectory meeting the horizontal axis stays there at all earlier and
later times, provided the normal velocity vanishes on the axis. -/
theorem Tracks.axis (h : Tracks u T Φ) (ht : t ∈ Icc 0 T)
    (hL : 0 ≤ L) (hs : Separates u T L)
    (ha : ∀ r ∈ Icc 0 T, ∀ y, (u r (y,0)).2 = 0) (y : ℝ) :
    ∀ r ∈ Icc 0 T, (Φ t (y,0) r).2 = 0 := by
  obtain ⟨hp, hz⟩ := h.1 t ht (y, 0)
  refine vanish (L := L) hp.1.snd hp.second_derivative ?_ ht (by rw [hz])
  intro r hr
  have hi := Ioo_subset_Icc_self hr
  let z := Φ t (y, 0) r
  have hv := (norm_snd_le _).trans (hs r hi z (z.1, 0))
  rw [Prod.snd_sub, ha r hi, sub_zero, Real.norm_eq_abs] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (by simp [Prod.norm_def, z]) hL)

end LogEuler.Plane.Saddle
