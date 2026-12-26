/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Osgood
public import LogEuler.Higher.Core
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Quantitative existence at the scalar clock scale. -/
@[expose] public section
noncomputable section
open Set Real Filter
open scoped Topology
namespace LogEuler.Plane

def TimeScale (m R : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {A T : ℝ}, 0 < A → (∀ x, |f x| ≤ A) → 0 < T →
    (Rapid f → C*A*T < R (level A f) → ∃ θ u, Closed m f T θ u) ∧
    ∀ {θ : History} {u : ℝ → Point → Point}, (∀ S ∈ Ioo 0 T, Closed m f S θ u) →
      (¬ ∃ η v, Closed m f T η v) →
      ∀ t ∈ Ico 0 T, R (level A (θ t)) ≤ C*A*(T-t)

variable {m R : ℝ → ℝ} {p : ℝ}

/-- A finite remaining clock gives both a lifespan and a lower bound on
the gradient at every time preceding a first breakdown. -/
theorem time_of_clock (hl : Local m) (hc : Continues m)
    (he : ClockEstimate m (fun x => -R x)) (hr : Tendsto R atTop (𝓝 0)) : TimeScale m R := by
  obtain ⟨C,hC,h⟩ := he
  have ha {f : Field} {A T : ℝ} (hf : Rapid f) (hA : 0 < A) (hb : ∀ x, |f x| ≤ A)
      (hT : 0 < T) (hlt : C*A*T < R (level A f)) : ∃ θ u, Closed m f T θ u := by
    by_contra hn
    have hng : ¬ ∃ η v, ∀ S : ℝ, 0 < S → Closed m f S η v := by
      rintro ⟨η,v,hw⟩
      exact hn ⟨η,v,hw T hT⟩
    obtain ⟨S,_,θ,u,hs,_,hbad⟩ := hc.maximal hl hf hng
    have hst : S ≤ T := le_of_not_gt fun h => hn ⟨θ,u,hs T ⟨hT,h⟩⟩
    obtain ⟨M,hM⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds (sub_pos.mpr hlt)))
    obtain ⟨t,ht,z,hz⟩ := hbad (A * exp (M-1))
    obtain ⟨U,htU,hUS⟩ := exists_between ht.2
    have hh := hs U ⟨ht.1.trans_lt htU,hUS⟩
    have ht' : t ∈ Icc 0 U := ⟨ht.1,htU.le⟩
    have hp := hz.trans_le (((hh.rapid_at ht').le_slope z).trans (level_slope hA _))
    have hv : M ≤ level A (θ t) := by linarith [exp_lt_exp.mp (lt_of_mul_lt_mul_left hp hA.le)]
    have hw : R (level A (θ t)) < R (level A f) - C*A*T := hM _ hv
    linarith [h hh hA hb t ht', mul_le_mul_of_nonneg_left (ht.2.le.trans hst) (mul_nonneg hC.le hA.le)]
  refine ⟨C,hC,?_⟩
  intro f A T hA hb hT
  refine ⟨fun hf => ha hf hA hb hT,?_⟩
  intro θ u hs hn t ht
  obtain ⟨S,h₁,h₂⟩ := exists_between ht.2
  have hh := hs S ⟨ht.1.trans_lt h₁,h₂⟩
  have ht' : t ∈ Icc 0 S := ⟨ht.1,h₁.le⟩
  by_contra! hlt
  obtain ⟨η,v,he⟩ := ha (hh.rapid_at ht') hA ((hh.bound_iff ht' hA.le).mpr hb)
    (sub_pos.mpr ht.2) hlt
  obtain ⟨ψ,w,hw,_⟩ := hh.restart hl.1 ht.1 h₁ (by linarith : S ≤ t + (T-t)) he
  rw [add_sub_cancel] at hw
  exact hn ⟨ψ,w,hw⟩

theorem LipEstimate.log_clock (he : LipEstimate m (logScale p)) (hp : 0 < p) :
    ClockEstimate m (fun x => -(x^(-p))) := by
  have hp' : 0 < 1+p := by linarith
  refine he.clock ?_ ?_ ?_ hp ?_
  · exact continuousOn_id.rpow_const (fun _ _ => Or.inr hp'.le)
  · exact fun x hx => rpow_pos_of_pos (zero_lt_one.trans_le hx) _
  · intro x hx y _ hxy
    exact rpow_le_rpow (zero_le_one.trans hx) hxy hp'.le
  · intro x hx
    have h := zero_lt_one.trans_le hx
    apply ((hasDerivAt_id' x).rpow_const (p := -p) (Or.inl h.ne')).neg.congr_deriv
    rw [show -p - 1 = -(1+p) by ring, rpow_neg h.le]
    unfold logScale
    ring

theorem LipEstimate.double_clock (he : LipEstimate m (Higher.doubleLevel p)) (hp : 1 < p) :
    ClockEstimate m (fun x => -((1+log x)^(1-p))) := by
  have hp' := zero_lt_one.trans hp
  have hs (x : ℝ) (hx : 1 ≤ x) : 0 < 1 + log x := by linarith [log_nonneg hx]
  refine he.clock ?_ ?_ ?_ (sub_pos.mpr hp) ?_
  · exact continuousOn_id.mul ((continuousOn_const.add
      (continuousOn_id.log (fun _ hx => (zero_lt_one.trans_le hx).ne'))).rpow_const
        fun _ _ => Or.inr hp'.le)
  · exact fun x hx => mul_pos (zero_lt_one.trans_le hx) (rpow_pos_of_pos (hs x hx) _)
  · intro x hx y hy hxy
    exact mul_le_mul hxy (rpow_le_rpow (hs x hx).le
      (add_le_add_right (log_le_log (zero_lt_one.trans_le hx) hxy) _) hp'.le)
        (rpow_nonneg (hs x hx).le _) (zero_le_one.trans hy)
  · intro x hx
    have h := zero_lt_one.trans_le hx
    apply ((((hasDerivAt_id' x).log h.ne').const_add 1).rpow_const
      (p := 1-p) (Or.inl (hs x hx).ne')).neg.congr_deriv
    rw [show 1-p-1 = -p by ring,rpow_neg (hs x hx).le]
    unfold Higher.doubleLevel
    have hb := rpow_pos_of_pos (hs x hx) p
    field_simp
    ring

theorem LipEstimate.log_time (he : LipEstimate m (logScale p)) (hp : 0 < p)
    (hl : Local m) (hc : Continues m) : TimeScale m (fun x => x ^ (-p)) :=
  time_of_clock hl hc (he.log_clock hp) (tendsto_rpow_neg_atTop hp)

theorem LipEstimate.double_time (he : LipEstimate m (Higher.doubleLevel p)) (hp : 1 < p)
    (hl : Local m) (hc : Continues m) : TimeScale m (fun x => (1+log x)^(1-p)) := by
  apply time_of_clock hl hc (he.double_clock hp)
  rw [show 1-p = -(p-1) by ring]
  exact (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
    (tendsto_atTop_add_const_left _ _ tendsto_log_atTop)

end LogEuler.Plane
