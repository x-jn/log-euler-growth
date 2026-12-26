/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Growth

/-! Convert the scale construction to a statement purely about true solutions.
The data vary. No assertion is made about a common terminal flow. -/
@[expose] public section
noncomputable section
open Set Real
namespace LogEuler.Plane

private def timeFactor (K : ℕ) : ℝ := log 2 / (49 * logConst * (K:ℝ)^2)
private def baseRate (K : ℕ) : ℝ := 4 * K * log 2

private theorem timeFactor_pos {K : ℕ} (hK : 1 ≤ K) : 0 < timeFactor K := by
  have h := logConst_pos
  exact div_pos (log_pos (by norm_num)) (by positivity)

private theorem baseRate_pos {K : ℕ} (hK : 1 ≤ K) : 0 < baseRate K := by
  exact mul_pos (by positivity) (log_pos (by norm_num))

private theorem timeFactor_eq {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) :
    growthTime (K*n) n * n = timeFactor K := by
  have h := logConst_pos
  unfold growthTime growthL timeFactor
  push_cast
  field_simp
  ring

private theorem baseRate_eq (K n : ℕ) :
    log ((2:ℝ)^(4*(K*n))) = baseRate K * n := by
  rw [log_pow]
  unfold baseRate
  push_cast
  ring

private theorem choose_block :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, 56 * strainConst * n ≤ gain * (↑(K*n) : ℝ) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max 1 (56 * strainConst / gain))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hK
  refine ⟨K,by exact_mod_cast h1.le,fun n => ?_⟩
  have hl := (div_lt_iff₀ gain_pos).mp h2
  push_cast
  rw [← mul_assoc gain]
  exact mul_le_mul_of_nonneg_right (hl.le.trans_eq (mul_comm _ _)) (Nat.cast_nonneg _)

private theorem choose_scales {K : ℕ} (hK : 1 ≤ K) (B : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧
      slope (plateauField (4*(K*n))) ≤ 2^(4*(K*n)+n) ∧
      B < slope (plateauField (4*(K*n))) ∧
      baseRate K * n ≤ log (slope (plateauField (4*(K*n)))) ∧
      log (slope (plateauField (4*(K*n)))) ≤ (baseRate K + 1) * n ∧
      log (slope (plateauField (4*(K*n)))) ≤ baseRate K * n + exponentGain/2 * n := by
  obtain ⟨C,hC,hb⟩ := plateau_gradient_bounds
  obtain ⟨n,h⟩ := exists_nat_gt (max 1 (max (log C / log 2)
    (max (B / baseRate K) (log C / (exponentGain/2)))))
  simp only [max_lt_iff] at h
  obtain ⟨hn,hc,hd,he⟩ := h
  have ht := log_pos (by norm_num : (1 : ℝ) < 2)
  have hgn := exponentGain_pos
  have hC' : C ≤ 2^n := by
    rw [← log_le_log_iff hC (by positivity), log_pow]
    exact ((div_lt_iff₀ ht).mp hc).le
  let N := 4*(K*n)
  let M := slope (plateauField N)
  have hM : (2:ℝ)^N ≤ M := (hb _).1
  have hr : M ≤ C * 2^N := (hb _).2
  have h1 : M ≤ (2:ℝ)^(N+n) := by
    rw [pow_add, mul_comm]
    exact hr.trans (mul_le_mul_of_nonneg_right hC' (by positivity))
  have h2 : baseRate K * n ≤ log M := (baseRate_eq K n).symm.trans_le
    (log_le_log (by positivity) hM)
  have h3 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have h4 : log M ≤ log C + baseRate K * n := by
    refine (log_le_log h3 hr).trans_eq ?_
    rw [log_mul hC.ne' (by positivity), baseRate_eq]
  refine ⟨n,by exact_mod_cast hn.le,h1,?_,h2,?_,?_⟩
  · change B < M
    linarith only [h2, (div_lt_iff₀ (baseRate_pos hK)).mp hd, log_le_sub_one_of_pos h3]
  · change log M ≤ _
    have h5 : log 2 ≤ (1:ℝ) := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h4, (div_lt_iff₀ ht).mp hc,
      mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg n)]
  · change log M ≤ _
    linarith only [h4, (div_lt_iff₀ (half_pos hgn)).mp he]

private theorem power_bound {K n : ℕ} (hK : 1 ≤ K) {M : ℝ} (hM : 0 < M)
    (hb : log M ≤ (baseRate K + 1) * n)
    (he : log M ≤ baseRate K * n + exponentGain/2 * n) :
    M ^ (1 + exponentGain / (2*(baseRate K + 1))) ≤
      2^(4*(K*n)) * exp (exponentGain * n) := by
  have hp := baseRate_pos hK
  have hg := exponentGain_pos
  rw [rpow_def_of_pos hM, ← exp_log (show (0:ℝ) < 2^(4*(K*n)) by positivity),
    ← exp_add, baseRate_eq, exp_le_exp]
  have hm : log M * (exponentGain / (2 * (baseRate K + 1))) ≤ exponentGain/2*n := by
    refine (mul_le_mul_of_nonneg_right hb (by positivity :
      0 ≤ exponentGain / (2*(baseRate K + 1)))).trans_eq ?_
    field_simp
  linarith only [he, hm]

/-- For arbitrarily large initial slopes M the original plane equation
has a classical solution whose final slope is at least M^p for some fixed
p>1. Its duration is comparable to 1/log M, with absolute constants. -/
theorem power_amplification :
    ∃ p c C : ℝ, 1 < p ∧ 0 < c ∧ c ≤ C ∧
      ∀ B : ℝ, ∃ f T θ u, Rapid f ∧ HasCompactSupport f ∧
        Function.support f ⊆ Icc (-2) 2 ×ˢ Icc (-2) 2 ∧
        OddOdd f ∧ agrees f ∧ (∀ z, |f z| ≤ 1) ∧ f (1,1) = 1 ∧
        B < slope f ∧ Closed single f T θ u ∧
        c ≤ T * log (slope f) ∧ T * log (slope f) ≤ C ∧
        slope f ^ p ≤ slope (θ T) := by
  obtain ⟨K,hK,hgap⟩ := choose_block
  have hb := baseRate_pos hK
  have ht := timeFactor_pos hK
  have hg := exponentGain_pos
  refine ⟨1 + exponentGain/(2*(baseRate K+1)), timeFactor K * baseRate K,
    timeFactor K * (baseRate K + 1), lt_add_of_pos_right _ (by positivity),
    mul_pos ht hb, mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le, ?_⟩
  intro B
  obtain ⟨n,hn,h₁,h₂,h₃,h₄,h₅⟩ := choose_scales hK B
  have hm : n ≤ K*n := Nat.le_mul_of_pos_left _ hK
  obtain ⟨θ,u,h,_,_,he⟩ := dyadic_growth hn hm (hgap n) h₁
  let N := 4*(K*n)
  have hpos := (growthTime_pos hn hm).le
  refine ⟨plateauField N, growthTime (K*n) n, θ,u,plateau_rapid N,plateau_compact N,
    plateau_support N,plateau_odd N,plateau_agrees N,plateau_abs N,plateau_one N,
    h₂,h,?_,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ hpos)
    rw [← timeFactor_eq hK hn]
    exact le_of_eq (by ring)
  · refine le_trans (mul_le_mul_of_nonneg_left h₄ hpos) ?_
    rw [← timeFactor_eq hK hn]
    exact le_of_eq (by ring)
  · have hm' : 0 < slope (plateauField N) := by
      obtain ⟨_,_,hb'⟩ := plateau_gradient_bounds
      exact lt_of_lt_of_le (by positivity : 0 < (2:ℝ)^N) (hb' N).1
    rw [growth_identity (hn.trans hm) n] at he
    exact (power_bound hK hm' h₄ h₅).trans he

end LogEuler.Plane
