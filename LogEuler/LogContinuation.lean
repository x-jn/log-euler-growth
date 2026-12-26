/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.LogEstimate

/-! Quantitative existence and the necessary rate of a failure of extension. -/
@[expose] public section
noncomputable section
open Set Real
namespace LogEuler.Plane

variable {f : Field} {T A : ℝ} {θ : History} {u : ℝ → Point → Point}

/-- A nonextendible half-open solution must start at a sufficiently large level. -/
theorem initial_rate (hA : 0 < A) (hb : ∀ x, |f x| ≤ A) (hT : 0 < T)
    (hs : ∀ S ∈ Ioo 0 T, Closed single f S θ u)
    (hn : ¬ ∃ η v, Closed single f T η v) :
    (level A f)⁻¹ ≤ logConst * A * T := by
  by_contra! hlt
  let b := (level A f)⁻¹ - logConst * A * T
  have hp : 0 < b := sub_pos.mpr hlt
  have hu (t : ℝ) (ht : t ∈ Ico 0 T) (x : Point) :
      ‖fderiv ℝ (θ t) x‖ ≤ A * exp (b⁻¹ - 1) := by
    obtain ⟨S,hs₁,hs₂⟩ := exists_between ht.2
    have h := hs S ⟨ht.1.trans_lt hs₁,hs₂⟩
    have ht' : t ∈ Icc 0 S := ⟨ht.1,hs₁.le⟩
    have hc : b ≤ (level A (θ t))⁻¹ :=
      (sub_le_sub_left
        (mul_le_mul_of_nonneg_left ht.2.le (mul_nonneg logConst_pos.le hA.le)) _).trans
        (h.log_reciprocal hA hb ht')
    have hlev : level A (θ t) ≤ b⁻¹ := by
      simpa only [inv_inv] using inv_anti₀ hp hc
    exact ((h.rapid_at ht').le_slope x).trans ((level_slope hA _).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub_right hlev _)) hA.le))
  obtain ⟨S,hS,η,v,he,_⟩ := continuation_single hT hs hu
  exact hn ⟨η,v,he.restrict hT hS.le⟩

/-- The lifespan lower bound is of order the reciprocal of the initial
logarithmic slope at fixed amplitude. -/
theorem exist_single_log (hf : Rapid f) (hA : 0 < A) (hb : ∀ x, |f x| ≤ A)
    (hT : 0 < T) (ht : logConst * A * T < (level A f)⁻¹) :
    ∃ θ u, Closed single f T θ u := by
  by_contra hn
  have hng : ¬ ∃ η v, ∀ S : ℝ, 0 < S → Closed single f S η v := by
    rintro ⟨η,v,h⟩
    exact hn ⟨η,v,h T hT⟩
  obtain ⟨S,hS,θ,u,hs,he,_⟩ := lifespan_single.maximal unique_single hf hng
  have hst : S ≤ T := le_of_not_gt fun h => hn ⟨θ,u,hs T ⟨hT,h⟩⟩
  exact ht.not_ge ((initial_rate hA hb hS hs he).trans
    (mul_le_mul_of_nonneg_left hst (mul_nonneg logConst_pos.le hA.le)))

/-- At every preterminal time, the level is at least a constant divided by
the remaining time. Equivalently the gradient has an exponential lower bound. -/
theorem necessary_rate_single (hA : 0 < A) (hb : ∀ x, |f x| ≤ A)
    (hs : ∀ S ∈ Ioo 0 T, Closed single f S θ u)
    (hn : ¬ ∃ η v, Closed single f T η v) {t : ℝ} (ht : t ∈ Ico 0 T) :
    (logConst * A * (T-t))⁻¹ ≤ level A (θ t) := by
  obtain ⟨S,h₁,h₂⟩ := exists_between ht.2
  have h := hs S ⟨ht.1.trans_lt h₁,h₂⟩
  have ht' : t ∈ Icc 0 S := ⟨ht.1,h₁.le⟩
  have hlt : (level A (θ t))⁻¹ ≤ logConst * A * (T-t) := by
    by_contra! hlt
    obtain ⟨η,v,he⟩ := exist_single_log (h.rapid_at ht') hA ((h.bound_iff ht' hA.le).mpr hb)
      (sub_pos.mpr ht.2) hlt
    obtain ⟨ψ,w,hw,_⟩ := h.restart unique_single ht.1 h₁ (by linarith : S ≤ t + (T-t)) he
    rw [add_sub_cancel] at hw
    exact hn ⟨ψ,w,hw⟩
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (level_pos A _)) hlt

end LogEuler.Plane
