/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.LogEstimate
public import LogEuler.PowerLocal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Osgood comparison on the actual seminorm of a classical solution. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace LogEuler.Plane

def ClockEstimate (m F : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point},
    Closed m f T θ u → ∀ {A : ℝ}, 0 < A → (∀ x, |f x| ≤ A) →
      ∀ t ∈ Icc 0 T, F (level A (θ t)) ≤ F (level A f) + C*A*t

variable {m P F : ℝ → ℝ} {k : ℝ}

private theorem primitive_comparison {T C : ℝ} {H D : ℝ → ℝ}
    (hc : ContinuousOn H (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 1 ≤ H t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt H (D t) t)
    (hb : ∀ t ∈ Ioo 0 T, D t ≤ C*P (H t))
    (hP : ∀ x, 1 ≤ x → 0 < P x) (hk : 0 < k)
    (hf : ∀ x, 1 ≤ x → HasDerivAt F (k / P x) x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    F (H t) ≤ F (H 0) + k*C*t := by
  rcases ht.1.eq_or_lt with hz | hz
  · rw [← hz, mul_zero, add_zero]
  let W := fun s => F (H s)
  let G := fun s => k / P (H s) * D s
  have hf' : ContinuousOn F (Ici 1) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hw : ContinuousOn W (Icc 0 t) :=
    (hf'.comp hc (fun _ hs => hp _ hs)).mono (Icc_subset_Icc_right ht.2)
  have hg (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt W (G s) s := by
    have hs' : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le ht.2⟩
    exact (hf _ (hp _ (Ioo_subset_Icc_self hs'))).comp s (hd s hs')
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope W G hz hw hg
  have hs' : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le ht.2⟩
  have hp' := hP _ (hp _ (Ioo_subset_Icc_self hs'))
  have hle : G s ≤ k*C := (mul_le_mul_of_nonneg_left (hb s hs')
    (div_pos hk hp').le).trans_eq (by field_simp)
  have hdiff : W t - W 0 ≤ k*C*t := by
    rw [← (eq_div_iff (sub_ne_zero.mpr hz.ne')).mp he, sub_zero]
    exact mul_le_mul_of_nonneg_right hle hz.le
  unfold W at hdiff
  linarith

theorem Closed.level_clock {f : Field} {T A C : ℝ} {θ : History} {u : ℝ → Point → Point}
    (h : Closed m f T θ u) (hA : 0 < A) (hC : 0 < C)
    (hu : ∀ r ∈ Icc 0 T, ∀ x y, ‖u r x - u r y‖ ≤ C * A * P (level A (θ r)) * ‖x-y‖)
    (hcP : ContinuousOn P (Ici 1))
    (hpP : ∀ x, 1 ≤ x → 0 < P x) (hmP : MonotoneOn P (Ici 1)) (hk : 0 < k)
    (hf : ∀ x, 1 ≤ x → HasDerivAt F (k/P x) x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    F (level A (θ t)) ≤ F (level A f) + k*C*A*t := by
  let D := fun r => C * A * P (level A (θ r))
  have hD : ContinuousOn D (Icc 0 T) := by
    have hl : ContinuousOn (fun r => level A (θ r)) (Icc 0 T) :=
      continuousOn_const.add
        ((show ContinuousOn (fun r => max 1 (slope (θ r) / A)) (Icc 0 T) by
          have := h.continuous_slope
          fun_prop).log
          (fun _ _ => (zero_lt_one.trans_le (le_max_left _ _)).ne'))
    exact continuousOn_const.mul (hcP.comp hl fun _ _ => level_ge A _)
  let H := fun r => level A f + ∫ s in (0:ℝ)..r, D s
  have hc : ContinuousOn H (Icc 0 T) := by
    apply ContinuousOn.add continuousOn_const
    apply (intervalIntegral.continuousOn_primitive (μ := volume) hD.integrableOn_Icc).congr
    exact fun _ hr => intervalIntegral.integral_of_le hr.1
  have hder (r : ℝ) (hr : r ∈ Ioo 0 T) : HasDerivAt H (D r) r := by
    apply HasDerivAt.const_add
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.1.le]
      exact hD.mono (Icc_subset_Icc_right hr.2.le)
    · exact (hD.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr
    · exact hD.continuousAt (Icc_mem_nhds hr.1 hr.2)
  have hupper (r : ℝ) (hr : r ∈ Icc 0 T) : level A (θ r) ≤ H r := by
    have hn : 0 ≤ ∫ s in (0:ℝ)..r, D s := by
      exact intervalIntegral.integral_nonneg hr.1 fun s _ =>
        mul_nonneg (mul_nonneg hC.le hA.le) (hpP _ (level_ge _ _)).le
    have h1 : 1 ≤ H r := (level_ge A f).trans (le_add_of_nonneg_right hn)
    have hfi : Rapid f := by simpa only [h.2.1] using h.rapid_at ⟨le_rfl,h.1.le⟩
    have hgrad := h.gradient_growth_integral
      (M := A * exp (level A f - 1)) (by positivity) hD
      (fun x => (hfi.le_slope x).trans (level_slope hA f))
      (fun _ hs => hu _ (Ioo_subset_Icc_self hs)) r hr
    have hs : slope (θ r) ≤ A * exp (H r - 1) := by
      rw [show H r - 1 = level A f - 1 + ∫ s in (0:ℝ)..r, D s by unfold H; ring,
          exp_add, ← mul_assoc]
      exact slope_le hgrad
    have hlog : log (max 1 (slope (θ r) / A)) ≤ H r - 1 := by
      apply (log_le_iff_le_exp (by positivity)).mpr
      refine max_le (one_le_exp (sub_nonneg.mpr h1)) ((div_le_iff₀ hA).mpr ?_)
      rwa [mul_comm]
    unfold level
    linarith
  have hp (r : ℝ) (hr : r ∈ Icc 0 T) := (level_ge A (θ r)).trans (hupper r hr)
  have hbound (r : ℝ) (hr : r ∈ Ioo 0 T) : D r ≤ C*A*P (H r) :=
    mul_le_mul_of_nonneg_left (hmP (level_ge A _) (hp r (Ioo_subset_Icc_self hr))
      (hupper r (Ioo_subset_Icc_self hr))) (by positivity)
  have hrec := primitive_comparison hc hp hder hbound hpP hk hf ht
  rw [show H 0 = level A f by simp [H], ← mul_assoc k] at hrec
  have hm : MonotoneOn F (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hf x (interior_subset hx)).deriv]
    exact (div_pos hk (hpP x (interior_subset hx))).le
  exact (hm (level_ge A _) (hp t ht) (hupper t ht)).trans hrec

theorem LipEstimate.clock (he : LipEstimate m P) (hcP : ContinuousOn P (Ici 1))
    (hpP : ∀ x, 1 ≤ x → 0 < P x) (hmP : MonotoneOn P (Ici 1)) (hk : 0 < k)
    (hf : ∀ x, 1 ≤ x → HasDerivAt F (k/P x) x) : ClockEstimate m F := by
  obtain ⟨C,hC,hb'⟩ := he
  refine ⟨k*C,by positivity,?_⟩
  intro f T θ u h A hA hb t ht
  have hu (r : ℝ) (hr : r ∈ Icc 0 T) (x y : Point) :
      ‖u r x - u r y‖ ≤ C * A * P (level A (θ r)) * ‖x-y‖ := by
    have hg := h.rapid_at hr
    apply hb' (h.2.2.2.2.2 r hr).2.1 hg A _ hA
      (le_max_left (1:ℝ) (slope (θ r) / A)) ((h.bound_iff hr hA.le).mpr hb)
    intro z
    refine (hg.le_slope z).trans ?_
    rw [mul_comm]
    exact (div_le_iff₀ hA).mp (le_max_right _ _)
  exact h.level_clock hA hC hu hcP hpP hmP hk hf ht

/-- A clock with bounded sublevel sets rules out loss of smoothness. -/
theorem ClockEstimate.no_breakdown (he : ClockEstimate m F)
    (hu : ∀ b : ℝ, ∃ M : ℝ, ∀ x : ℝ, 1 ≤ x → F x ≤ b → x ≤ M) :
    ¬ Breakdown m := by
  rintro ⟨f,hf,T,_,θ,u,hs,_,hbad⟩
  obtain ⟨C,hC,h⟩ := he
  obtain ⟨A,ha,hf'⟩ := Picard.Tail.bound_exists hf
  have hA := zero_lt_one.trans_le ha
  have hb : ∀ z, |f z| ≤ A := fun z => (hf'.1 z).trans
    (mul_le_of_le_one_right hA.le (Picard.Tail.weight_le_one _))
  obtain ⟨M,hM⟩ := hu (F (level A f) + C*A*T)
  obtain ⟨t,ht,x,hx⟩ := hbad (A * exp (M-1))
  obtain ⟨S,htS,hST⟩ := exists_between ht.2
  have hh := hs S ⟨ht.1.trans_lt htS,hST⟩
  have ht' : t ∈ Icc 0 S := ⟨ht.1,htS.le⟩
  have hl := hM _ (level_ge A (θ t)) ((h hh hA hb t ht').trans
    (add_le_add_right (mul_le_mul_of_nonneg_left ht.2.le (mul_nonneg hC.le hA.le)) _))
  exact hx.not_ge (((hh.rapid_at ht').le_slope x).trans ((level_slope hA _).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub_right hl _)) hA.le)))

def criticalClock (x : ℝ) := log (1 + log x)

theorem LipEstimate.critical (he : LipEstimate m doubleScale) :
    ClockEstimate m criticalClock := by
  have hs (x : ℝ) (hx : 1 ≤ x) : 0 < 1 + log x := by
    linarith [log_nonneg hx]
  refine he.clock ?_ ?_ ?_ zero_lt_one ?_
  · exact continuousOn_id.mul (continuousOn_const.add
      (continuousOn_id.log fun _ hx => (zero_lt_one.trans_le hx).ne'))
  · exact fun x hx => mul_pos (zero_lt_one.trans_le hx) (hs x hx)
  · intro x hx y hy hxy
    exact mul_le_mul hxy (add_le_add_right (log_le_log (zero_lt_one.trans_le hx) hxy) _)
      (hs _ hx).le (zero_le_one.trans hy)
  · intro x hx
    have hp := zero_lt_one.trans_le hx
    convert ((((hasDerivAt_id' x).log hp.ne').const_add 1).log (hs x hx).ne') using 1
    · rfl
    · have hp' := hs x hx
      unfold doubleScale
      field_simp

theorem LipEstimate.critical_global (he : LipEstimate m doubleScale) (hl : Local m)
    (hc : Continues m) : Regular m := by
  by_contra hn
  apply he.critical.no_breakdown _ ((hc.alternative hl).mp hn)
  intro b
  refine ⟨exp (exp b - 1), fun x hx h => ?_⟩
  rw [← log_le_iff_le_exp (zero_lt_one.trans_le hx)]
  have hp : 0 < 1 + log x := by linarith [log_nonneg hx]
  exact le_sub_iff_add_le'.mpr ((log_le_iff_le_exp hp).mp h)

/-- Global classical existence for the precise double logarithm, with
arbitrarily small positive powers and no low-frequency modification. -/
theorem global_doublePower {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    Regular (doublePower p) := by
  obtain ⟨hl,hc⟩ := doublePower_local hp hp1
  exact (doublePower_lip hp hp1).critical_global hl hc

end LogEuler.Plane
