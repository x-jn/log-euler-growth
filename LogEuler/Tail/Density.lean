/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Local.Density
public import LogEuler.Tail.Weight

/-! Uniform decay of the scalar and its derivatives along the Picard maps. -/
@[expose] public section
noncomputable section
open scoped ContDiff
namespace LogEuler.Plane.Picard.Tail

variable {f : Field} {P : Map}

/-- Freeze the polynomial factor at the point where the outer jets are used.
Differentiation therefore never falls on the norm in the weight. -/
private def scaled (f : Field) (y : Point) : Field := (1 + ‖y‖)^4 • f

private theorem scaled_smooth (hf : Rapid f) (y : Point) :
    ContDiff ℝ ∞ (scaled f y) :=
  hf.1.const_smul ((1 + ‖y‖)^4)

private theorem finite_upper (k : ℕ) (d : ℕ → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i : ℕ, i ≤ k → d i ≤ C := by
  obtain ⟨A, hA⟩ := ((Set.finite_Iic k).image d).bddAbove
  exact ⟨max 1 A, le_max_left _ _, fun i hi =>
    (hA ⟨i, hi, rfl⟩).trans (le_max_right _ _)⟩

private theorem scaled_orders (hf : Rapid f) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i : ℕ, i ≤ k → ∀ y : Point,
      ‖iteratedFDeriv ℝ i (scaled f y) y‖ ≤ C := by
  choose d hd using hf.2 4
  obtain ⟨C, hC, hc⟩ := finite_upper k d
  refine ⟨C, hC, ?_⟩
  intro i hi y
  rw [scaled, iteratedFDeriv_const_smul_apply (hf.1.contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (hd i y).trans (hc i hi)

private theorem smooth_orders (h : Smooth P) (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ r ∈ unit, ∀ p ∈ tube,
      ‖iteratedFDeriv ℝ i (P r) p‖ ≤ M := by
  choose d hd using h.2.2
  obtain ⟨M, hM, hm⟩ := finite_upper k (fun j => d (j + 1) (by omega))
  refine ⟨M, hM, ?_⟩
  intro i hi hik r hr p hp
  cases i with
  | zero => omega
  | succ j => exact ((hd _ hi).2 r hr p hp).trans (hm j (by omega))

private theorem unscale {g : Space → Point} {x : Space} (hf : Rapid f)
    (hg : ContDiffAt ℝ ∞ g x) {k : ℕ} {D : ℝ}
    (hd : ‖iteratedFDeriv ℝ k (scaled f (g x) ∘ g) x‖ ≤ D) :
    ‖iteratedFDeriv ℝ k (f ∘ g) x‖ ≤ D * weight (g x) := by
  have hfg := hf.1.contDiffAt.comp x hg
  change ‖iteratedFDeriv ℝ k ((1 + ‖g x‖)^4 • (f ∘ g)) x‖ ≤ D at hd
  rw [iteratedFDeriv_const_smul_apply (hfg.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (by positivity)] at hd
  rwa [weight_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]

private theorem weighted_comp (hf : Rapid f) (k : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {g : Space → Point} {x : Space},
      ContDiffAt ℝ ∞ g x →
      (∀ i : ℕ, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i g x‖ ≤ M) →
      ‖iteratedFDeriv ℝ k (f ∘ g) x‖ ≤ C * weight (g x) := by
  obtain ⟨D, hD, hd⟩ := scaled_orders hf k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨D, hD, ?_⟩
    intro g x hg _
    apply unscale hf hg
    simpa only [norm_iteratedFDeriv_zero, Function.comp_apply] using hd 0 le_rfl (g x)
  have hu : 1 ≤ max D M := hM.trans (le_max_right _ _)
  refine ⟨compConst k (max D M), compConst_ge_one k hu, ?_⟩
  intro g x hg hm
  apply unscale hf hg
  exact norm_comp_le hk hu (scaled_smooth hf (g x)).contDiffAt hg
    (fun i _ hi => (hd i hi _).trans (le_max_left _ _))
    (fun i hi hij => (hm i hi hij).trans (le_max_right _ _))

/-- The exterior weight persists after the first evaluation of the map. -/
theorem outer_weight (hf : Rapid f) (hs : Smooth P) (hc : Close P) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ tube,
      ‖iteratedFDeriv ℝ k (f ∘ P 0) p‖ ≤ C * weight p.2 := by
  obtain ⟨M, hM, hm⟩ := smooth_orders hs k
  obtain ⟨A, hA, ha⟩ := weighted_comp hf k hM
  refine ⟨A * (1 + 1)^4, one_le_mul_of_one_le_of_one_le hA (by norm_num), ?_⟩
  intro p hp
  refine (ha ((hs.2.1 0 zero_mem).contDiffAt (tube_open.mem_nhds hp))
    (fun i hi hik => hm i hi hik 0 zero_mem p hp)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (weight_shift (hc 0 zero_mem p hp)) (zero_le_one.trans hA)

/-- Jet bounds for the map at which the scalar is evaluated. -/
private theorem nested_orders (k : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ P : Map, Smooth P →
      (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ r ∈ unit, ∀ p ∈ tube,
        ‖iteratedFDeriv ℝ i (P r) p‖ ≤ M) →
      ∀ a ∈ unit, ∀ z : Point, ∀ p ∈ tube,
        ContDiffAt ℝ ∞ (P 0 ∘ inner P a z) p ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i (P 0 ∘ inner P a z) p‖ ≤ B := by
  have hu : 1 ≤ 1 + M := by linarith
  obtain ⟨B, hB, hb⟩ := exists_comp_through (E := Space) (F := Space) (G := Point) k hu
  refine ⟨B, hB, ?_⟩
  intro P hs hm a ha z p hp
  have hi : inner P a z p ∈ tube := tube_mul ha hp _
  have h₀ := (hs.2.1 0 zero_mem).contDiffAt (tube_open.mem_nhds hi)
  have hj := (inner_smooth hs ha z).contDiffAt (tube_open.mem_nhds hp)
  exact ⟨h₀.comp p hj, hb h₀ hj
    (fun i h₁ h₂ => (hm i h₁ h₂ 0 zero_mem _ hi).trans (le_add_of_nonneg_left zero_le_one))
    (fun i h₁ h₂ => (inner_norm hs ha z hp h₁).trans
      (add_le_add_right (hm i h₁ h₂ a ha p hp) 1))⟩

/-- A single constant controls all maps with the stated derivative and
displacement bounds, including order zero. -/
theorem density_norm_uniform (hf : Rapid f) (k : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Map, Smooth P → Close P →
      (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ r ∈ unit, ∀ p ∈ tube,
        ‖iteratedFDeriv ℝ i (P r) p‖ ≤ M) →
      ∀ a ∈ unit, ∀ z : Point, ∀ p ∈ tube,
        ‖iteratedFDeriv ℝ k (density f P a z) p‖ ≤ C * weight (p.2 - z) := by
  obtain ⟨B, hB, hb⟩ := nested_orders k hM
  obtain ⟨D, hD, hd⟩ := weighted_comp hf k hB
  refine ⟨D * (1 + 2)^4, one_le_mul_of_one_le_of_one_le hD (by norm_num), ?_⟩
  intro P hs hc hm a ha z p hp
  obtain ⟨hg, hg'⟩ := hb P hs hm a ha z p hp
  refine (hd hg hg').trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (weight_shift (inner_close hc ha z hp)) (zero_le_one.trans hD)

theorem density_norm (h : Smooth P) (hc : Close P) (hf : Rapid f) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ unit, ∀ z : Point, ∀ p ∈ tube,
      ‖iteratedFDeriv ℝ k (density f P a z) p‖ ≤ C * weight (p.2 - z) := by
  obtain ⟨M, hM, hm⟩ := smooth_orders h k
  obtain ⟨C, hC, hd⟩ := density_norm_uniform hf k hM
  exact ⟨C, hC, hd P h hc hm⟩

/-- The decay factor is retained in the estimate affine in both top
derivatives. The constant uses only lower derivative bounds on the maps. -/
theorem density_norm_top (hf : Rapid f) {k : ℕ} (hk : 2 ≤ k) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Map, Smooth P → Close P →
      (∀ i : ℕ, 1 ≤ i → i < k → ∀ r ∈ unit, ∀ p ∈ tube,
        ‖iteratedFDeriv ℝ i (P r) p‖ ≤ M) →
      ∀ a ∈ unit, ∀ z : Point, ∀ p ∈ tube,
        ‖iteratedFDeriv ℝ k (density f P a z) p‖ ≤
          C * weight (p.2 - z) * (1 + ‖iteratedFDeriv ℝ k (P 0) (inner P a z p)‖ +
            ‖iteratedFDeriv ℝ k (P a) p‖) := by
  obtain ⟨D, hD, hd⟩ := scaled_orders hf k
  obtain ⟨B, hB, hb⟩ := nested_orders (k - 1) hM
  have hu : 1 ≤ 1 + M := by linarith
  have hv : 1 ≤ max D B := hB.trans (le_max_right _ _)
  let A := compConst k (1 + M)
  let L := compConst k (max D B)
  have hA : 1 ≤ A := compConst_ge_one k hu
  have hL : 1 ≤ L := compConst_ge_one k hv
  have hA₀ := zero_le_one.trans hA
  have hL₀ := zero_le_one.trans hL
  let R := 1 + D + 2 * A
  have hR : 1 ≤ R := by unfold R; linarith
  refine ⟨L * R * (1 + 2)^4, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hL hR) (by norm_num), ?_⟩
  intro P hs hc hm a ha z p hp
  let g := P 0 ∘ inner P a z
  obtain ⟨hg, hg'⟩ := hb P hs (fun i h₁ h₂ => hm i h₁ (by omega)) a ha z p hp
  have hi : inner P a z p ∈ tube := tube_mul ha hp _
  have h₀ := (hs.2.1 0 zero_mem).contDiffAt (tube_open.mem_nhds hi)
  have hj := (inner_smooth hs ha z).contDiffAt (tube_open.mem_nhds hp)
  have htop := norm_comp_top (f := P 0) (g := inner P a z) (x := p) hk hu h₀ hj
    (fun i h₁ h₂ => (hm i h₁ h₂ 0 zero_mem _ hi).trans (le_add_of_nonneg_left zero_le_one))
    (fun i h₁ h₂ => (inner_norm hs ha z hp h₁).trans
      (add_le_add_right (hm i h₁ h₂ a ha p hp) 1))
  let X := ‖iteratedFDeriv ℝ k (P 0) (inner P a z p)‖
  let Y := ‖iteratedFDeriv ℝ k (P a) p‖
  have hX : 0 ≤ X := norm_nonneg _
  have hY : 0 ≤ Y := norm_nonneg _
  have hgt : ‖iteratedFDeriv ℝ k g p‖ ≤ A * (1 + X + (1 + Y)) := by
    refine htop.trans (mul_le_mul_of_nonneg_left ?_ hA₀)
    exact add_le_add_right (inner_norm hs ha z hp (by omega : 1 ≤ k)) _
  have hdg : ‖iteratedFDeriv ℝ k (scaled f (g p) ∘ g) p‖ ≤ L * R * (1 + X + Y) := by
    refine (norm_comp_top (f := scaled f (g p)) (g := g) (x := p) hk hv
      (scaled_smooth hf _).contDiffAt hg
      (fun i _ h₂ => (hd i h₂.le _).trans (le_max_left _ _))
      (fun i h₁ h₂ => (hg' i h₁ (by omega)).trans (le_max_right _ _))).trans ?_
    rw [mul_assoc L]
    refine mul_le_mul_of_nonneg_left ((add_le_add
      (add_le_add_right (hd k le_rfl (g p)) 1) hgt).trans ?_) hL₀
    unfold R
    have hD₀ := zero_le_one.trans hD
    linarith only [hX, hY, mul_nonneg hD₀ hX, mul_nonneg hD₀ hY,
      mul_nonneg hA₀ hX, mul_nonneg hA₀ hY]
  refine (unscale hf hg hdg).trans ?_
  calc
    _ ≤ L * R * (1 + X + Y) * ((1 + 2)^4 * weight (p.2 - z)) :=
      mul_le_mul_of_nonneg_left (weight_shift (inner_close hc ha z hp))
        (by have := zero_le_one.trans hR; positivity)
    _ = L * R * (1 + 2)^4 * weight (p.2 - z) * (1 + X + Y) := by ring

end LogEuler.Plane.Picard.Tail
