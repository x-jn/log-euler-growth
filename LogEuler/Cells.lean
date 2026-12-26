/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Compression

/-! Disjoint parameter rectangles yield the logarithmic gain. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace LogEuler.Plane

def width (j : ℕ) : ℝ := (1 / ((2 : ℕ) : ℝ) : ℝ) ^ (j + 1)
def box (a b : ℝ) : Set Point := Ioo a (((2 : ℕ) : ℝ)*a) ×ˢ Ioo b (((2 : ℕ) : ℝ)*b)
def square (j : ℕ) : Set Point := box (width j) (width j)
def tile (j i : ℕ) : Set Point := box (width i) (width j ^ 2 / width i)
def band (j : ℕ) : Set Point :=
  mixDomain ∩ (fun p => p.1 * p.2) ⁻¹' Ioo (width j ^ 2) (4 * width j ^ 2)

theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity

theorem width_anti : Antitone width := by
  intro i j hij
  unfold width
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hij 1)

theorem width_le_half (j : ℕ) : width j ≤ 1/2 := by
  simpa [width] using width_anti (Nat.zero_le j)

theorem width_gap {i j : ℕ} (h : i < j) : 2 * width j ≤ width i := by
  have he : width (i+1) = width i * (1/2) := pow_succ _ _
  have hh : width j ≤ width (i+1) := width_anti h
  rw [he] at hh
  linarith

theorem box_meas (a b : ℝ) : MeasurableSet (box a b) :=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem box_finite (a b : ℝ) : volume (box a b) ≠ ⊤ := by
  rw [box, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem box_area {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume.real (box a b) = a * b := by
  rw [measureReal_def, box, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod,
      Nat.cast_ofNat, Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_mul, two_mul, two_mul,
      add_sub_cancel_right, add_sub_cancel_right, ENNReal.toReal_ofReal ha.le,
      ENNReal.toReal_ofReal hb.le]

theorem tile_area (j i : ℕ) : volume.real (tile j i) = width j ^ 2 := by
  have hi := width_pos i
  have hj := width_pos j
  rw [tile, box_area hi (by positivity)]
  field_simp

theorem tile_sub (j i : ℕ) : tile j i ⊆ band j := by
  intro p hp
  have hi := width_pos i
  have hj := width_pos j
  have h0 : 0 < width j ^ 2 / width i := by positivity
  have h2 : width i * (width j ^ 2 / width i) = width j ^ 2 := by field_simp
  obtain ⟨⟨ha,hb⟩, hc, hd⟩ := hp
  change p.1 < 2 * width i at hb
  refine ⟨⟨⟨hi.trans ha, hb.trans_le (by linarith [width_le_half i])⟩, h0.trans hc⟩, ?_⟩
  change width j ^ 2 < p.1 * p.2 ∧ p.1 * p.2 < 4 * width j ^ 2
  constructor
  · calc
      _ = _ := h2.symm
      _ < _ := (mul_lt_mul_of_pos_left hc hi).trans (mul_lt_mul_of_pos_right ha (h0.trans hc))
  · calc
      _ < 2 * width i * (2 * (width j ^ 2 / width i)) :=
        (mul_lt_mul_of_pos_left hd (hi.trans ha)).trans (mul_lt_mul_of_pos_right hb (by positivity))
      _ = _ := by field_simp; ring

theorem tile_disjoint (j : ℕ) : Pairwise (fun i k => Disjoint (tile j i) (tile j k)) := by
  intro i k h
  apply Set.disjoint_left.mpr
  intro p hp hq
  rcases lt_or_gt_of_ne h with h | h
  · exact (hp.1.1.trans hq.1.2).not_ge (width_gap h)
  · exact (hq.1.1.trans hp.1.2).not_ge (width_gap h)

theorem band_meas (j : ℕ) : MeasurableSet (band j) :=
  measurableSet_mixDomain.inter (measurableSet_Ioo.preimage (by fun_prop))

theorem band_disjoint : Pairwise (fun i k => Disjoint (band i) (band k)) := by
  have haux : ∀ i k, i < k → 4 * width k ^ 2 ≤ width i ^ 2 := by
    intro i k h
    have hk := width_pos k
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * width k) (width_gap h) 2
    nlinarith
  intro i k h
  apply Set.disjoint_left.mpr
  intro p hp hq
  rcases lt_or_gt_of_ne h with h | h
  · exact (hp.2.1.trans hq.2.2).not_ge (haux i k h)
  · exact (hq.2.1.trans hp.2.2).not_ge (haux k i h)

theorem sum_integrals_le {F : Point → ℝ} {U : Set Point} {V : ℕ → Set Point}
    (n : ℕ) (hm : ∀ i, MeasurableSet (V i)) (hd : Pairwise fun i k => Disjoint (V i) (V k))
    (hs : ∀ i < n, V i ⊆ U) (hi : IntegrableOn F U) (hp : 0 ≤ᵐ[volume.restrict U] F) :
    ∑ i ∈ Finset.range n, (∫ x in V i, F x) ≤ ∫ x in U, F x := by
  rw [← integral_biUnion_finset (Finset.range n) (s := V) (fun i _ => hm i)
    (fun _ _ _ _ h => hd h) (fun i h => hi.mono_set (hs i (Finset.mem_range.mp h)))]
  apply setIntegral_mono_set hi hp
  exact Filter.Eventually.of_forall (show (⋃ i ∈ Finset.range n, V i) ⊆ U from
    iUnion₂_subset fun i hi' => hs i (Finset.mem_range.mp hi'))

end LogEuler.Plane
