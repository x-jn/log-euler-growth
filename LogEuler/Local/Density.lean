/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Local.Composition
public import LogEuler.Local.Jets

/-! Uniform bounds for the scalar pulled back along two stages of a Picard iterate. -/
@[expose] public section
noncomputable section
open scoped ContDiff
namespace LogEuler.Plane.Picard

variable {P : Map} {f : Field}

/-- Smoothness on the open slab uses the fact that the rescaled time
in the second evaluation remains in the same slab. -/
theorem density_smooth (h : Smooth P) (hf : Rapid f) {a : ℝ} (ha : a ∈ unit) (z : Point) :
    ContDiffOn ℝ ∞ (density f P a z) tube := by
  have hmaps : Set.MapsTo (inner P a z) tube tube := fun _ hp => tube_mul ha hp _
  exact (hf.1.comp_contDiffOn (h.2.1 0 zero_mem)).comp (inner_smooth h ha z) hmaps

private theorem rapid_orders (hf : Rapid f) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i : ℕ, i ≤ k → ∀ x : Point, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  have hbound (i : ℕ) : ∃ C : ℝ, ∀ x : Point, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
    simpa using hf.2 0 i
  induction k with
  | zero =>
    obtain ⟨C, hC⟩ := hbound 0
    refine ⟨max 1 C, le_max_left _ _, ?_⟩
    intro i hi x
    rw [show i = 0 by omega]
    exact (hC x).trans (le_max_right _ _)
  | succ k ih =>
    obtain ⟨C, hC, hc⟩ := ih
    obtain ⟨D, hd⟩ := hbound (k + 1)
    refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
    intro i hi x
    rcases hi.eq_or_lt with rfl | hi
    · exact (hd x).trans (le_max_right _ _)
    · exact (hc _ (Nat.le_of_lt_succ hi) x).trans (le_max_left _ _)

private theorem smooth_orders (h : Smooth P) (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ r ∈ unit, ∀ p ∈ tube,
      ‖iteratedFDeriv ℝ i (P r) p‖ ≤ M := by
  induction k with
  | zero =>
    exact ⟨1, le_rfl, fun _ hi hi' => by omega⟩
  | succ k ih =>
    obtain ⟨M, hM, hm⟩ := ih
    obtain ⟨D, _, hd⟩ := h.2.2 (k + 1) (by omega)
    refine ⟨max M D, hM.trans (le_max_left _ _), ?_⟩
    intro i hi hi' r hr p hp
    rcases hi'.eq_or_lt with rfl | hlt
    · exact (hd r hr p hp).trans (le_max_right _ _)
    · exact (hm _ hi (Nat.le_of_lt_succ hlt) r hr p hp).trans (le_max_left _ _)

/-- Uniform control of the first composition, before the spatial translation. -/
private theorem outer_orders (hf : Rapid f) (k : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Map, Smooth P →
      (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ r ∈ unit, ∀ p ∈ tube,
        ‖iteratedFDeriv ℝ i (P r) p‖ ≤ M) →
      ∀ p ∈ tube, ∀ i : ℕ, 1 ≤ i → i ≤ k →
        ‖iteratedFDeriv ℝ i (f ∘ P 0) p‖ ≤ C := by
  obtain ⟨D, hD, hd⟩ := rapid_orders hf k
  have hu : 1 ≤ max D M := hM.trans (le_max_right _ _)
  obtain ⟨C, hC, hc⟩ := exists_comp_through (E := Space) (F := Point) (G := ℝ) k hu
  refine ⟨C, hC, ?_⟩
  intro P h hm p hp
  exact hc hf.1.contDiffAt ((h.2.1 0 zero_mem).contDiffAt (tube_open.mem_nhds hp))
    (fun i _ hi => (hd i hi _).trans (le_max_left _ _))
    (fun i hi hi' => (hm i hi hi' 0 zero_mem p hp).trans (le_max_right _ _))

/-- The constant is uniform in `P`, the time fraction, the integration
variable and the point in the open slab. -/
theorem density_norm_uniform (hf : Rapid f) (k : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Map, Smooth P →
      (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ r ∈ unit, ∀ p ∈ tube,
        ‖iteratedFDeriv ℝ i (P r) p‖ ≤ M) →
      ∀ a ∈ unit, ∀ z : Point, ∀ p ∈ tube, ‖iteratedFDeriv ℝ k (density f P a z) p‖ ≤ C := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨C, hC, hc⟩ := rapid_orders hf 0
    refine ⟨C, hC, ?_⟩
    intro P _ _ a _ z p _
    simpa only [norm_iteratedFDeriv_zero, density] using hc 0 le_rfl (P 0 (inner P a z p))
  obtain ⟨B, hB, hb⟩ := outer_orders hf k hM
  let U := max B (1 + M)
  have hU : 1 ≤ U := hB.trans (le_max_left _ _)
  refine ⟨compConst k U, compConst_ge_one k hU, ?_⟩
  intro P h hm a ha z p hp
  have hi : inner P a z p ∈ tube := tube_mul ha hp _
  have ho := (hf.1.comp_contDiffOn (h.2.1 0 zero_mem)).contDiffAt (tube_open.mem_nhds hi)
  have hj := (inner_smooth h ha z).contDiffAt (tube_open.mem_nhds hp)
  exact norm_comp_le (f := f ∘ P 0) (g := inner P a z) (x := p) hk hU ho hj
    (fun i h₁ h₂ => (hb P h hm _ hi i h₁ h₂).trans (le_max_left _ _))
    (fun i h₁ h₂ => (inner_norm h ha z hp h₁).trans
      ((add_le_add_right (hm i h₁ h₂ a ha p hp) 1).trans (le_max_right _ _)))

theorem density_norm (h : Smooth P) (hf : Rapid f) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ unit, ∀ z : Point, ∀ p ∈ tube,
      ‖iteratedFDeriv ℝ k (density f P a z) p‖ ≤ C := by
  obtain ⟨M, hM, hm⟩ := smooth_orders h k
  obtain ⟨C, hC, hc⟩ := density_norm_uniform hf k hM
  exact ⟨C, hC, hc P h hm⟩

/-- Bound the highest derivative by an affine expression in the two
highest derivatives of the iterate. The multiplier is independent of `P`. -/
theorem density_norm_top (hf : Rapid f) {k : ℕ} (hk : 2 ≤ k) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Map, Smooth P →
      (∀ i : ℕ, 1 ≤ i → i < k → ∀ r ∈ unit, ∀ p ∈ tube,
        ‖iteratedFDeriv ℝ i (P r) p‖ ≤ M) →
      ∀ a ∈ unit, ∀ z : Point, ∀ p ∈ tube,
        ‖iteratedFDeriv ℝ k (density f P a z) p‖ ≤
          C * (1 + ‖iteratedFDeriv ℝ k (P 0) (inner P a z p)‖ +
            ‖iteratedFDeriv ℝ k (P a) p‖) := by
  obtain ⟨D, hD, hd⟩ := rapid_orders hf k
  obtain ⟨B, hB, hb⟩ := outer_orders hf (k - 1) hM
  let V := max D M
  let U := max B (1 + M)
  have hV : 1 ≤ V := hM.trans (le_max_right _ _)
  have hU : 1 ≤ U := hB.trans (le_max_left _ _)
  let A := compConst k V
  let L := compConst k U
  have hA : 1 ≤ A := compConst_ge_one k hV
  have hL : 1 ≤ L := compConst_ge_one k hU
  have hA₀ := zero_le_one.trans hA
  have hL₀ := zero_le_one.trans hL
  have hD₀ := zero_le_one.trans hD
  have hR : 1 ≤ 2 + A * (1 + D) := by linarith [mul_nonneg hA₀ (add_nonneg zero_le_one hD₀)]
  refine ⟨L * (2 + A * (1 + D)), one_le_mul_of_one_le_of_one_le hL hR, ?_⟩
  intro P h hm a ha z p hp
  have hi : inner P a z p ∈ tube := tube_mul ha hp _
  have ho := (hf.1.comp_contDiffOn (h.2.1 0 zero_mem)).contDiffAt (tube_open.mem_nhds hi)
  have hj := (inner_smooth h ha z).contDiffAt (tube_open.mem_nhds hp)
  have h₀ := (h.2.1 0 zero_mem).contDiffAt (tube_open.mem_nhds hi)
  have hlow := hb P h (fun i h₁ h₂ => hm i h₁ (by omega)) _ hi
  have htop := norm_comp_top (f := f) (g := P 0) (x := inner P a z p) hk hV
    hf.1.contDiffAt h₀
    (fun i _ h₂ => (hd i h₂.le _).trans (le_max_left _ _))
    (fun i h₁ h₂ => (hm i h₁ h₂ 0 zero_mem _ hi).trans (le_max_right _ _))
  refine (norm_comp_top (f := f ∘ P 0) (g := inner P a z) (x := p) hk hU ho hj
    (fun i h₁ h₂ => (hlow i h₁ (by omega)).trans (le_max_left _ _))
    (fun i h₁ h₂ => (inner_norm h ha z hp h₁).trans
      ((add_le_add_right (hm i h₁ h₂ a ha p hp) 1).trans (le_max_right _ _)))).trans ?_
  let X := ‖iteratedFDeriv ℝ k (P 0) (inner P a z p)‖
  let Y := ‖iteratedFDeriv ℝ k (P a) p‖
  have hX : 0 ≤ X := norm_nonneg _
  have hY : 0 ≤ Y := norm_nonneg _
  have hout : ‖iteratedFDeriv ℝ k (f ∘ P 0) (inner P a z p)‖ ≤ A * (1 + D + X) :=
    htop.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_right (hd k le_rfl _) 1) X) hA₀)
  rw [mul_assoc L]
  refine mul_le_mul_of_nonneg_left ((add_le_add (add_le_add_right hout 1)
    (inner_norm h ha z hp (by omega : 1 ≤ k))).trans ?_) hL₀
  change 1 + A * (1 + D + X) + (1 + Y) ≤ (2 + A * (1 + D)) * (1 + X + Y)
  linarith only [hX, hY, mul_nonneg hA₀ hY, mul_nonneg (mul_nonneg hA₀ hD₀) hX,
    mul_nonneg (mul_nonneg hA₀ hD₀) hY]

end LogEuler.Plane.Picard
