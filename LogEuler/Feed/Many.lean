/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Pulse

/-! Selecting separated heat scales and summing their covering windows. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Feed

/-- As long as one can escape all the previous radius windows, insert
a new scale and retain separation in both possible orders. -/
theorem many {P : ℝ → Prop} (hp : ∀ h, P h → 0 < h) (n : ℕ)
    (hnext : ∀ S : Finset ℝ, S.card < n → Separated S → (∀ h ∈ S, P h) →
      ∃ h, P h ∧ ∀ r ∈ S, ¬(√r / 2 ≤ √h ∧ √h ≤ 2 * √r)) :
    ∃ S : Finset ℝ, S.card = n ∧ Separated S ∧ ∀ h ∈ S, P h := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp, by simp [Separated], by simp⟩
  | succ n ih =>
    obtain ⟨S, hcard, hsep, hgood⟩ := ih (fun s hs => hnext s (Nat.lt_succ_of_lt hs))
    obtain ⟨t, ht, hfar⟩ := hnext S (by rw [hcard]; exact Nat.lt_succ_self _) hsep hgood
    have ht' := sqrt_pos.mpr (hp t ht)
    have hnew : t ∉ S := fun h => hfar t h ⟨by linarith, by linarith⟩
    refine ⟨insert t S, by rw [Finset.card_insert_of_notMem hnew, hcard], ?_, ?_⟩
    · intro r hr h hh hrh
      simp only [Nat.cast_ofNat]
      have hle := sqrt_le_sqrt hrh.le
      rcases Finset.mem_insert.mp hr with rfl | hrold <;>
        rcases Finset.mem_insert.mp hh with rfl | hhold
      · exact (lt_irrefl _ hrh).elim
      · by_contra! hn
        exact hfar h hhold ⟨by linarith, by linarith⟩
      · by_contra! hn
        exact hfar r hrold ⟨by linarith, by linarith⟩
      · exact hsep r hrold h hhold hrh
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact ht
      · exact hgood r hr

/-- Twice the heat window dominates the full logarithmic weight on a
factor-two radius interval. Summing the windows permits arbitrary overlap. -/
theorem scale_union {S : Finset ℝ} {H : ℝ} (hH : 1 ≤ H)
    (hb : ∀ h ∈ S, 0 < h ∧ √h ≤ 1 ∧ 1 - log (√h) ≤ H) :
    ∃ F : Point → ℝ, IntegrableOn F mixDomain ∧ (∀ p ∈ mixDomain, 0 ≤ F p) ∧
      (∫ p in mixDomain, F p) ≤ (S.card:ℝ) * (64 * exp 1 * H) ∧
      ∀ p ∈ mixDomain, ∀ r ∈ S, √r / 2 ≤ √(p.1*p.2) → √(p.1*p.2) ≤ 2 * √r →
        exp (-p.2) / (p.1*p.2) ≤ F p := by
  let W (r : ℝ) (p : Point) := 2 * heatWindow (√r)⁻¹ (√r) p
  have hi (r : ℝ) (hr : r ∈ S) : IntegrableOn (W r) mixDomain := by
    have hs := sqrt_pos.mpr (hb r hr).1
    exact (heatWindow_integrable (inv_pos.mpr hs) hs).integrable.const_mul 2
  have hn (p : Point) (hp : p ∈ mixDomain) (r : ℝ) (_ : r ∈ S) : 0 ≤ W r p := by
    have ht := mul_pos hp.1.1 hp.2
    unfold W heatWindow
    positivity
  have hu (r : ℝ) (hr : r ∈ S) : (∫ p in mixDomain, W r p) ≤ 64 * exp 1 * H := by
    obtain ⟨h₀, h₁, h₂⟩ := hb r hr
    have hs := sqrt_pos.mpr h₀
    have he := heat_window_bound ((one_le_inv₀ hs).mpr h₁) hs (inv_mul_cancel₀ hs.ne').ge
    rw [inv_mul_cancel₀ hs.ne', log_one, add_zero, mul_one] at he
    have hl : 1 + log (√r)⁻¹ ≤ H := by
      rw [log_inv, ← sub_eq_add_neg]
      exact (le_max_right _ _).trans (max_le hH h₂)
    unfold W
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc, ← mul_assoc, show (2:ℝ) * 32 = 64 by norm_num]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  refine ⟨fun p => ∑ r ∈ S, W r p, integrable_finsetSum S hi,
    fun p hp => Finset.sum_nonneg (hn p hp), ?_, ?_⟩
  · rw [integral_finsetSum S hi, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hu
  intro p hp r hr hlo hhi
  have hs := sqrt_pos.mpr (hb r hr).1
  have ht := mul_pos hp.1.1 hp.2
  have hmin : 1/2 ≤ min ((√r)⁻¹ * √(p.1*p.2)) (min 1 (√r / √(p.1*p.2))) := by
    refine le_min ((le_inv_mul_iff₀ hs).mpr (by linarith)) (le_min (by norm_num) ?_)
    rw [le_div_iff₀ (sqrt_pos.mpr ht)]
    linarith
  refine le_trans ?_ (Finset.single_le_sum (hn p hp) hr)
  unfold W heatWindow
  rw [mul_left_comm (2:ℝ)]
  exact le_mul_of_one_le_right (by positivity) (by linarith)

end LogEuler.Plane.Feed
