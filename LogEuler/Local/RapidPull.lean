/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Local.Core
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Uniform Schwartz bounds for the scalar pulled back by a smooth backward map. -/
@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace LogEuler.Plane.Picard

variable {P : Map} {f : Field} {τ : ℝ}

private theorem pull_mem_tube (hτ : 0 < τ) {t : ℝ} (ht : t ∈ Ioo (-τ) τ) (x : Point) :
    (t / τ, x) ∈ tube := by
  refine ⟨⟨(lt_div_iff₀ hτ).mpr ?_, (div_lt_one hτ).mpr ht.2⟩, mem_univ _⟩
  simpa using ht.1

/-- Joint smoothness on the physical open slab. -/
theorem pull_smooth (hτ : 0 < τ) (hf : Rapid f) (hs : Smooth P) :
    ContDiffOn ℝ ∞ (Function.uncurry (pull P f τ)) (Ioo (-τ) τ ×ˢ (univ : Set Point)) := by
  have hL : ContDiff ℝ ∞ (fun p : Space => (p.1 / τ, p.2)) := by fun_prop
  exact (hf.1.comp_contDiffOn (hs.2.1 0 zero_mem)).comp hL.contDiffOn
    (fun p hp => pull_mem_tube hτ hp.1 p.2)

private theorem outer_bounds (hf : Rapid f) (a b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ b, ∀ y : Point, (1 + ‖y‖)^a * ‖iteratedFDeriv ℝ i f y‖ ≤ C := by
  induction b with
  | zero =>
    obtain ⟨C, hC⟩ := hf.2 a 0
    refine ⟨max 0 C, le_max_left _ _, fun i hi y => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi]
    exact (hC y).trans (le_max_right _ _)
  | succ b ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨D, hD⟩ := hf.2 a (b+1)
    refine ⟨max C D, hC.trans (le_max_left _ _), fun i hi y => ?_⟩
    rcases hi.eq_or_lt with h' | h'
    · exact h' ▸ (hD y).trans (le_max_right _ _)
    · exact (h i (Nat.le_of_lt_succ h') y).trans (le_max_left _ _)

/-- Only strictly positive orders of the backward map may be bounded uniformly. -/
private theorem inner_bounds (hs : Smooth P) (b : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i : ℕ, 1 ≤ i → i ≤ b → ∀ p ∈ tube,
      ‖iteratedFDerivWithin ℝ i (P 0) tube p‖ ≤ D := by
  induction b with
  | zero =>
    exact ⟨1, le_rfl, fun _ hi hi' => (Nat.not_succ_le_zero _ (hi.trans hi')).elim⟩
  | succ b ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨D, _, hD⟩ := hs.2.2 (b+1) (Nat.succ_pos b)
    refine ⟨max C D, hC.trans (le_max_left _ _), fun i hi hi' p hp => ?_⟩
    rcases hi'.eq_or_lt with h' | h'
    · rw [h', iteratedFDerivWithin_of_isOpen _ tube_open hp]
      exact (hD 0 zero_mem p hp).trans (le_max_right _ _)
    · exact (h i hi (Nat.le_of_lt_succ h') p hp).trans (le_max_left _ _)

/-- Spatially weighted bounds on all derivatives, including time derivatives, in
the rescaled variables. The constant works simultaneously up to order `b`. -/
theorem pull_tube_bounds (hf : Rapid f) (hs : Smooth P)
    (hdis : ∃ B : ℝ, ∀ p ∈ tube, ‖P 0 p - p.2‖ ≤ B) (a b : ℕ) :
    ∃ A : ℝ, ∀ j ≤ b, ∀ p ∈ tube,
      (1 + ‖p.2‖)^a * ‖iteratedFDeriv ℝ j (f ∘ P 0) p‖ ≤ A := by
  obtain ⟨C, hC, hc⟩ := outer_bounds hf a b
  obtain ⟨D, hD, hd⟩ := inner_bounds hs b
  obtain ⟨B, hB⟩ := hdis
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  refine ⟨(1 + |B|)^a * (b.factorial : ℝ) * C * D^b, fun j hj p hp => ?_⟩
  have hw : 1 + ‖p.2‖ ≤ (1 + |B|) * (1 + ‖P 0 p‖) := by
    linarith [norm_le_norm_add_norm_sub (P 0 p) p.2, hB p hp, le_abs_self B,
      mul_nonneg (abs_nonneg B) (norm_nonneg (P 0 p))]
  have hcomp : ‖iteratedFDerivWithin ℝ j (f ∘ P 0) tube p‖ ≤
      (j.factorial : ℝ) * (C / (1 + ‖P 0 p‖)^a) * D^j := by
    apply norm_iteratedFDerivWithin_comp_le (t := univ) hf.1.contDiffOn
      (hs.2.1 0 zero_mem) (by simp) uniqueDiffOn_univ tube_open.uniqueDiffOn
      (fun _ _ => mem_univ _) hp
    · intro i hi
      rw [iteratedFDerivWithin_univ, le_div_iff₀ (by positivity), mul_comm]
      exact hc i (hi.trans hj) _
    · intro i hi hi'
      exact (hd i hi (hi'.trans hj) p hp).trans (le_self_pow₀ hD (Nat.ne_of_gt hi))
  rw [iteratedFDerivWithin_of_isOpen _ tube_open hp] at hcomp
  calc
    _ ≤ ((1 + |B|) * (1 + ‖P 0 p‖))^a *
        ((b.factorial : ℝ) * (C / (1 + ‖P 0 p‖)^a) * D^b) := by
      refine mul_le_mul (pow_le_pow_left₀ (by positivity) hw a) (hcomp.trans ?_)
        (norm_nonneg _) (by positivity)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hj)) (by positivity))
        (pow_le_pow_right₀ hD hj) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; field_simp

/-- Each space slice is the norm-one inclusion followed by translation. -/
private theorem slice_bound (s : ℝ) (x : Point) (i : ℕ) (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun y : Point => (s,y)) x‖ ≤ (1 : ℝ)^i := by
  let L := ContinuousLinearMap.inr ℝ ℝ Point
  have he : (fun y : Point => (s,y)) = fun y => L y + (s,0) := by
    funext y
    simp [L]
  rw [he, iteratedFDeriv_add_const_apply hi]
  match i with
  | 0 => exact (Nat.not_succ_le_zero _ hi).elim
  | 1 => rw [norm_iteratedFDeriv_one, L.fderiv, ContinuousLinearMap.norm_inr, pow_one]
  | n + 2 =>
    have hL : fderiv ℝ (⇑L) = fun _ => L := funext (fun _ => L.fderiv)
    rw [← norm_iteratedFDeriv_fderiv, hL, iteratedFDeriv_succ_const]
    simp

/-- Uniform Schwartz seminorms on the entire open physical time interval. -/
theorem pull_rapid (hτ : 0 < τ) (hf : Rapid f) (hs : Smooth P)
    (hdis : ∃ B : ℝ, ∀ p ∈ tube, ‖P 0 p - p.2‖ ≤ B) :
    ∀ a b : ℕ, ∃ C : ℝ, ∀ t ∈ Ioo (-τ) τ, ∀ x : Point,
      (1 + ‖x‖)^a * ‖iteratedFDeriv ℝ b (pull P f τ t) x‖ ≤ C := by
  intro a b
  obtain ⟨A, hA⟩ := pull_tube_bounds hf hs hdis a b
  refine ⟨(b.factorial : ℝ) * A, fun t ht x => ?_⟩
  have hL : ContDiff ℝ ∞ (fun y : Point => (t/τ,y)) := by fun_prop
  have hr : range (fun y : Point => (t/τ,y)) ⊆ tube := by
    rintro _ ⟨y, rfl⟩
    exact pull_mem_tube hτ ht y
  have hcomp : ‖iteratedFDeriv ℝ b (pull P f τ t) x‖ ≤
      (b.factorial : ℝ) * (A / (1 + ‖x‖)^a) * (1 : ℝ)^b := by
    apply norm_iteratedFDeriv_comp_le' hr tube_open.uniqueDiffOn
      (hf.1.comp_contDiffOn (hs.2.1 0 zero_mem)) hL (by simp) x
    · intro i hi
      rw [iteratedFDerivWithin_of_isOpen _ tube_open (pull_mem_tube hτ ht x),
        le_div_iff₀ (by positivity), mul_comm]
      exact hA i hi _ (pull_mem_tube hτ ht x)
    · exact fun i hi _ => slice_bound _ x i hi
  calc
    _ ≤ (1 + ‖x‖)^a * ((b.factorial : ℝ) * (A / (1 + ‖x‖)^a) * (1 : ℝ)^b) :=
      mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ = _ := by rw [one_pow]; field_simp

/-- Each time slice belongs to the exact initial data class. -/
theorem pull_rapid_at (hτ : 0 < τ) (hf : Rapid f) (hs : Smooth P)
    (hdis : ∃ B : ℝ, ∀ p ∈ tube, ‖P 0 p - p.2‖ ≤ B)
    {t : ℝ} (ht : t ∈ Ioo (-τ) τ) : Rapid (pull P f τ t) := by
  have hL : ContDiff ℝ ∞ (fun y : Point => (t/τ,y)) := by fun_prop
  refine ⟨(hf.1.comp_contDiffOn (hs.2.1 0 zero_mem)).comp_contDiff hL
    (pull_mem_tube hτ ht), fun a b => ?_⟩
  obtain ⟨C, hC⟩ := pull_rapid hτ hf hs hdis a b
  exact ⟨C, hC t ht⟩

theorem pull_rapid_of_abs_lt (hτ : 0 < τ) (hf : Rapid f) (hs : Smooth P)
    (hdis : ∃ B : ℝ, ∀ p ∈ tube, ‖P 0 p - p.2‖ ≤ B)
    {t : ℝ} (ht : |t| < τ) : Rapid (pull P f τ t) :=
  pull_rapid_at hτ hf hs hdis (abs_lt.mp ht)

end LogEuler.Plane.Picard
