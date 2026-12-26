/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Steady.Slab
public import LogEuler.Stability.Full

/-! Quantitative targets with small temporal oscillation, including both endpoints. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Steady

/-- Uniform temporal oscillation of the scalar and of the velocity
in the bounded Lipschitz norm, measured in physical coordinates. -/
def Quiet (ε S : ℝ) (θ : History) (u : ℝ → Point → Point) : Prop :=
  ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
    (∀ x, |θ s x - θ t x| ≤ ε) ∧ (∀ x, ‖u s x - u t x‖ ≤ ε) ∧
      ∀ x y, ‖(u s x - u t x) - (u s y - u t y)‖ ≤ ε * ‖x-y‖

/-- The initial amplitude is exactly one. The target initial slope is prescribed
up to an absolute factor. Neither the slope range nor the rates depend on ε or S. -/
def FullSlabs : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ S B ε : ℝ, 0 < S → exp 1 ≤ B → 0 < ε →
    ∃ f θ u, Datum f ∧ B < slope f ∧ slope f ≤ C * B ∧
      Closed single f S θ u ∧ Quiet ε S θ u ∧
      ∀ t ∈ Icc 0 S,
        c * log (slope f) ^ 2 ≤ -(fderiv ℝ (u t) 0 (1, 0)).1 ∧
        slope f / C * exp (c * log (slope f) ^ 2 * t) ≤ slope (θ t)

def Sequence : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ S ε : ℝ, 0 < S → 0 < ε →
    ∃ f θ u, Datum f ∧ Fine.base n ≤ slope f ∧ slope f ≤ C * Fine.base n ∧
      Closed single f S θ u ∧ Quiet ε S θ u ∧
      ∀ t ∈ Icc 0 S,
        gain / 8 * (n:ℝ)^2 ≤ -(fderiv ℝ (u t) 0 (1, 0)).1 ∧
        Fine.base n * exp (gain / 8 * (n:ℝ)^2 * t) ≤ slope (θ t)

theorem arbitrary_of_full (h : FullSlabs) : ArbitrarySlabs := by
  obtain ⟨c,C,hc,hC,h⟩ := h
  refine ⟨c,C,hc,hC,fun S hS B => ?_⟩
  obtain ⟨f,θ,u,hf,hB,_,hθ,_,hg⟩ := h S _ 1 hS (le_max_right B _) zero_lt_one
  exact ⟨f,θ,u,hf,hB,hθ,fun t ht => (hg t ht).2⟩

private theorem choose_scale {B : ℝ} (hB : exp 1 ≤ B) :
    ∃ n : ℕ, 1 ≤ n ∧ B < Fine.base n ∧ Fine.base n ≤ 128 * B := by
  obtain ⟨m,hm,hm'⟩ := ((Fine.base_tendsto.eventually (eventually_gt_atTop B)).and
    (eventually_ge_atTop 1)).exists
  have hex : ∃ n : ℕ, 1 ≤ n ∧ B < Fine.base n := ⟨m,hm',hm⟩
  have hmin {k : ℕ} (hk : k < Nat.find hex) := Nat.find_min hex hk
  obtain ⟨hn,hlt⟩ := Nat.find_spec hex
  refine ⟨_,hn,hlt,?_⟩
  have hB' := (one_le_exp zero_le_one).trans hB
  generalize Nat.find hex = n at *
  cases n with
  | zero => omega
  | succ n =>
    by_cases hn' : n = 0
    · subst n
      norm_num [Fine.base,Fine.outer]
      linarith
    have hp : Fine.base n ≤ B := le_of_not_gt fun h => hmin (Nat.lt_succ_self n) ⟨by omega,h⟩
    rw [show Fine.base (n+1) = 16 * Fine.base n by
      unfold Fine.base Fine.outer
      rw [show 4 * (n+1) + 3 = 4 + (4*n+3) by omega,pow_add]
      norm_num]
    linarith

theorem full_of_sequence (h : Sequence) : FullSlabs := by
  obtain ⟨C,hC,hs⟩ := h
  let A := log C + 7
  have hA : 0 < A := by unfold A; linarith [log_nonneg hC]
  have hC' : 1 ≤ C * 128 := by linarith
  have hC₀ := zero_lt_one.trans_le hC
  have hgp := gain_pos
  refine ⟨gain / 8 / A^2,C * 128,by positivity,hC',?_⟩
  intro S B ε hS hB he
  obtain ⟨n,hn,hbn,hnb⟩ := choose_scale hB
  obtain ⟨f,θ,u,hf,hl,hu,hθ,hq,hg⟩ := hs n hn S ε hS he
  have hlow := (Fine.base_ge n).trans hl
  have hlog : log (slope f) ^ 2 ≤ (A * n)^2 :=
    pow_le_pow_left₀ (log_nonneg hlow) (Fine.log_slope_bound hn hC hl hu) _
  have hr : gain / 8 / A^2 * log (slope f) ^ 2 ≤ gain / 8 * (n:ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ gain / 8 / A^2)).trans_eq ?_
    field_simp
  refine ⟨f,θ,u,hf,hbn.trans_le hl,hu.trans ?_,hθ,hq,fun t ht =>
    ⟨hr.trans (hg t ht).1,?_⟩⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hnb hC₀.le
  have hb := zero_le_one.trans (Fine.base_ge n)
  have hpre : slope f / (C * 128) ≤ Fine.base n := by
    rw [div_le_iff₀ (by positivity : 0 < C * 128),mul_comm (Fine.base _)]
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ C * 128) hb)
  exact (mul_le_mul hpre (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr ht.1))
    (exp_pos _).le hb).trans (hg t ht).2

end LogEuler.Plane.Steady
