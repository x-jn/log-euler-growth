/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Edge
public import LogEuler.Transfer.AreaForce

/-! Uniform pressure supplied by a coarser block before and during the entry. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

open Saddle
variable {T t L a w : ℝ} {u : Wind} {f : Field} {θ : History} {N n m j : ℕ}

private theorem initial_coordinate {x y D : ℝ} (hy : y ∈ coreInterval N n)
    (hs : 0 < x ↔ 0 < y) (hxy : |y| ≤ D * |x|) (hyx : |x| ≤ D * |y|)
    (hD : D ≤ (2 : ℝ) ^ n) : x ∈ Icc ((1 / 2 : ℝ) ^ N) 1 := by
  have hp : 0 < y := lt_of_lt_of_le (by positivity) hy.1
  have hx := hs.mpr hp
  rw [abs_of_pos hp, abs_of_pos hx] at hxy hyx
  have htwo : 0 < (2 : ℝ) ^ n := by positivity
  constructor
  · by_contra! hh
    have hv := hy.1.trans (hxy.trans (mul_le_mul_of_nonneg_right hD hx.le))
    exact (mul_lt_mul_of_pos_left hh htwo).not_ge hv
  · refine hyx.trans ((mul_le_mul hD hy.2 hp.le htwo.le).trans_eq ?_)
    rw [← mul_pow]
    norm_num

theorem unit_content (hf : ∀ z ∈ square j, f z = 1) : content f j = 1 := by
  have he : EqOn f (fun _ => (1 : ℝ)) (square j) := fun _ hz => hf _ hz
  rw [content, setIntegral_congr_fun (show MeasurableSet (square j) from box_meas _ _) he,
    setIntegral_const, smul_eq_mul, mul_one, square, box_area (width_pos _) (width_pos _),
    ← pow_two,div_self (pow_ne_zero _ (width_pos _).ne')]

theorem middle (h : Closed single f T θ u) (he : Edge f a w) (ha : 0 < a)
    (hh : a+w ≤ (1/2:ℝ)^N) (hL : 0 ≤ L) (hu : Separates u T L)
    (hD : exp (L*T) ≤ (2:ℝ)^n) (ht : t ∈ Icc 0 T)
    (hm : n ≤ m) (hN : 2*m+n ≤ N) :
    gain * (m : ℝ)^2 ≤ -(fderiv ℝ (u t) 0 (1,0)).1 := by
  obtain ⟨_,_,_,ho,hs,_,_,h1⟩ := he
  have hs' := (h.symmetry unique_single ho hs ht).2.1
  have hc (i : ℕ) (hi : i < m) : (1:ℝ) ≤ content (θ t) (m+i) := by
    apply ge_of_eq
    apply unit_content
    intro z hz
    obtain ⟨X,hx,rfl⟩ := h.path hL hu ht z
    obtain ⟨p₁,p₂,a₁,a₂,b₁,b₂⟩ := h.axis_distortion ho hL hu hx ht
    have hd := (exp_monotone (mul_le_mul_of_nonneg_left ht.2 hL)).trans hD
    have hg := initial_coordinate
      (coreInterval_contains (N := N) (n := n) (j := m+i) hz.1 (by omega) (by omega))
      p₁ a₁ b₁ hd
    have hj := initial_coordinate
      (coreInterval_contains (N := N) (n := n) (j := m+i) hz.2 (by omega) (by omega))
      p₂ a₂ b₂ hd
    rw [h.conserved hx ht]
    exact h1 _ _ (hh.trans hg.1) hg.2 (by linarith only [ha,hh,hj.1]) hj.2
  have hg := h.rapid_at ht
  have hv := (h.2.2.2.2.2 t ht).2.1
  rw [hv.fderiv_horizontal hg.moments,neg_neg,hg.compression_eq.2]
  refine le_trans ?_ (force zero_le_one hg.integrable hg.compression_eq.1 hs' hc)
  nlinarith only [mul_nonneg gain_pos.le (Nat.cast_nonneg (α := ℝ) m)]

end LogEuler.Plane.Transfer
