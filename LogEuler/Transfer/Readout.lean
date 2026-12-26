/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Delivery
public import LogEuler.Transfer.Coarse

/-! Gradient and pressure measurements from the same activated squares. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

open Saddle

theorem edge_slope {a w : ℝ} {g : Field} (hg : Edge g a w) (hw : 0 < w)
    (ha : 0 < a) (h : a+w ≤ 1) : 1 ≤ slope g * w := by
  have hx := hg.2.2.2.2.2.2.2 1 w h le_rfl le_rfl (by linarith)
  have hz := hg.2.2.2.1.vanish (z := (1,0)) (by simp)
  have hs := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hg.1.1.differentiable (by simp) x) (fun x _ => hg.1.le_slope x)
    (mem_univ (1,0)) (mem_univ (1,w))
  simpa [Prod.norm_def,hx,hz,abs_of_pos hw,max_eq_right hw.le] using hs

theorem gap_slope {j : ℕ} {v : ℝ} {g : Field} (hg : Rapid g) (h : Active g j v) :
    1 ≤ slope g * v := by
  obtain ⟨x,z,y,_,_,_,hlt,hxz,hx,hz⟩ := h.2
  have hs := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hg.1.differentiable (by simp) x) (fun x _ => hg.le_slope x)
    (mem_univ (x,y)) (mem_univ (z,y))
  have hd : 1 ≤ slope g * (z-x) := by
    simpa [Prod.norm_def,hx,hz,abs_of_pos (sub_pos.mpr hlt),max_eq_left (sub_nonneg.mpr hlt.le)] using hs
  exact hd.trans (mul_le_mul_of_nonneg_left hxz hg.slope_nonneg)

theorem pressure_readout {g : Field} {v : Point → Point} {k r : ℕ} {w : ℝ}
    (hg : Rapid g) (hs : agrees g) (hu : Velocity single g v) (hk : r ≤ k)
    (h : ∀ j < r, Active g (k+j) w) :
    let q := selection g 1 k r
    Split g q v ∧ gain * (r:ℝ)^2 ≤ (∫ p in mixDomain, mixtureValue q p) ∧
      (∫ p in mixDomain, mixtureValue q p) ≤ -(fderiv ℝ v 0 (1,0)).1 := by
  let q := selection g 1 k r
  obtain ⟨hi,hm,_,hc⟩ := selection_charge (k := k) (r := r) (v := 1) hg
  have hd := split_of_charge hg hu hm hc
  have hh (i : ℕ) (ih : i < r) : 1 ≤ content q (k+i) := by
    apply ge_of_eq
    apply unit_content
    intro z hz
    have h1 := (h i ih).1 z hz
    have he : z ∈ (⋃ j ∈ Finset.range r, square (k+j)) ∩ g ⁻¹' Ici 1 :=
      ⟨mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_range.mpr ih,hz⟩⟩,h1.ge⟩
    rw [show q z = g z from indicator_of_mem he g,h1]
  refine ⟨hd,le_trans ?_ (force zero_le_one hi hd.2.1 (selection_sign zero_lt_one) hh),
    hd.actual hs⟩
  rw [mul_one,pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right zero_le_one)) gain_pos.le)
    (Nat.cast_nonneg _)

end LogEuler.Plane.Transfer
