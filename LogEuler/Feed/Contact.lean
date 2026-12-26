/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Source
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The full interval of intermediate crossing values forces actual particle contrasts. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

private theorem first_hit {a b B : ℝ} {w d : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn w (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt w (d t) t)
    (haB : w a < B) (hB : B < w b) :
    ∃ t ∈ Ioo a b, w t = B ∧ (∀ s ∈ Ico a t, w s < B) ∧ 0 ≤ d t := by
  have hbB := hB.le
  let A := Icc a b ∩ w ⁻¹' {B}
  have hk : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := B))) inter_subset_left
  obtain ⟨r, hr, hrB⟩ := intermediate_value_Icc hab hc (show B ∈ Icc (w a) (w b) from ⟨haB.le, hbB⟩)
  obtain ⟨t, ht⟩ := hk.exists_isLeast ⟨r, hr, hrB⟩
  have htB : w t = B := ht.1.2
  have hat : a < t := ht.1.1.1.lt_of_ne (fun e => haB.ne ((congrArg w e).trans htB))
  have htb : t < b := ht.1.1.2.lt_of_ne (fun e => hB.ne (htB.symm.trans (congrArg w e)))
  have hl (s : ℝ) (hs : s ∈ Ico a t) : w s < B := by
    by_contra! hbad
    have hsb := hs.2.le.trans ht.1.1.2
    obtain ⟨q, hq, hqB⟩ := intermediate_value_Icc hs.1 (hc.mono (Icc_subset_Icc_right hsb))
      (show B ∈ Icc (w a) (w s) from ⟨haB.le, hbad⟩)
    have htq : t ≤ q := ht.2 (show q ∈ A from ⟨⟨hq.1, hq.2.trans hsb⟩, hqB⟩)
    exact hs.2.not_ge (htq.trans hq.2)
  refine ⟨t,⟨hat,htb⟩,htB,hl,?_⟩
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp (hd t ⟨hat,htb⟩)).1
  filter_upwards [Ioo_mem_nhdsLT hat] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr ((hl s ⟨hs.1.le,hs.2⟩).le.trans_eq htB.symm))
    (sub_nonpos.mpr hs.2.le)

private theorem large {A H D R : ℝ} (hA : 1 ≤ A) (hH : 0 < H)
    (hR : 0 < R) (h₀ : D ≤ cost * A * H * H)
    (he : 0 ≤ -H^2 + R * (2 * H * D) + coefficient A 1 * D) :
    2 * H ≤ 5 * (R * D) ∧ 2 * coefficient A 1 ≤ R * H ∧
      ¬D ≤ cost * A * (coefficient A 1 / R) * H := by
  have ha := zero_lt_one.trans_le hA
  have hh := cost_pos
  have hc := coefficient_pos hA 1
  have hg : (cost*A) * 5 * coefficient A 1 = 1 := by
    have hg' : cost*A*(2*((1:ℕ):ℝ)+3)*coefficient A 1 = 1 :=
      mul_inv_cancel₀ (by positivity)
    norm_num at hg'
    exact hg'
  have e2 := mul_le_mul_of_nonneg_left h₀ hc.le
  have e3 := congrArg (fun v => v * H^2) hg
  have h : 2 * H ≤ 5 * (R * D) := by
    apply le_of_mul_le_mul_left _ hH
    linarith only [e2,e3,he]
  refine ⟨h,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hH
    have he' := mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ hR.le) (by norm_num))) hc.le
    linarith only [he',congrArg (fun v => R * H^2 * v) hg]
  · intro h₁
    have hv : R * D ≤ cost*A*coefficient A 1*H := by
      calc
        R * D ≤ R * (cost*A*(coefficient A 1 / R)*H) := mul_le_mul_of_nonneg_left h₁ hR.le
        _ = _ := by field_simp
    linarith only [hv, h, hH, congrArg (fun v => v * H) hg]

theorem contact {A : ℝ} (hA : 1 ≤ A) {f : Field} {t : ℝ} {θ : History} {u : ℝ → Point → Point}
    (h : Closed single f t θ u) (ho : OddOdd f) (hf : ∀ z, |f z| ≤ A)
    {X : ℝ → Point} (hX : Characteristic u t X)
    (hp : ∀ s ∈ Icc 0 t, 0 < (X s).1 ∧ 0 < (X s).2)
    {a T : ℝ} (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ T) (haT : T-a ≤ coefficient A 1)
    {r : ℝ} (h₁ : budgetValue 0 (coefficient A 1) T a (depth (X a)) < r)
    (h₂ : r < budgetValue 0 (coefficient A 1) T t (depth (X t))) :
    ∃ s ∈ Ioo a t, budgetValue 0 (coefficient A 1) T s (depth (X s)) = r ∧
      (∀ q ∈ Ico a s, budgetValue 0 (coefficient A 1) T q (depth (X q)) < r) ∧
      2 * depth (X s) ≤ 5 * ((T-s) * coordRate (X s) (u s (X s))) ∧
      2 * coefficient A 1 ≤ (T-s) * depth (X s) ∧
      ¬Probe (θ s) (X s) (exp (coefficient A 1 / (T-s))) := by
  let H := fun s => depth (X s)
  let D := fun s => coordRate (X s) (u s (X s))
  let Y := fun s => budgetValue 0 (coefficient A 1) T s (H s)
  let d := fun s => -(H s)^2 + (T-s) * (2 * H s * D s) + coefficient A 1 * D s
  have hsub : Icc a t ⊆ Icc 0 t := Icc_subset_Icc_left ha
  have hsub' : Ioo a t ⊆ Ioo 0 t := Ioo_subset_Ioo_left ha
  have hc : ContinuousOn H (Icc a t) := (depth_continuous hX hp).mono hsub
  have hy : ContinuousOn Y (Icc a t) :=
    ((continuousOn_const.sub continuousOn_id).mul (hc.pow _)).add (continuousOn_const.mul (hc.pow _))
  have hd (s : ℝ) (hs : s ∈ Ioo a t) : HasDerivAt Y (d s) s := by
    obtain ⟨hx,hy⟩ := hp s (hsub (Ioo_subset_Icc_self hs))
    have j : HasDerivAt H (D s) s := depth_deriv hX (hsub' hs) hx hy
    apply ((((hasDerivAt_id' s).const_sub T).mul (j.pow (0+2))).add
      ((j.pow (0+1)).const_mul (coefficient A 1))).congr_deriv
    simp [d, mul_comm]
  obtain ⟨s,hs,he,hl,hs'⟩ := first_hit hat.le hy hd h₁ h₂
  have hi := hsub (Ioo_subset_Icc_self hs)
  obtain ⟨hx,hy⟩ := hp s hi
  have step (G : ℝ) (hg : 1 ≤ G) (hw : Probe (θ s) (X s) (exp G)) :
      D s ≤ cost * A * G * H s :=
    depth_rate (h.2.2.2.2.2 s hi).2.1 (h.rapid_at hi) (h.parity unique_single ho hi).1
      hA ((h.bound_iff hi (zero_le_one.trans hA)).mpr hf) hg hw hx hy
  have hh := (depth_bounds hx hy).1
  have hr := sub_pos.mpr (hs.2.trans_le ht)
  obtain ⟨hd',hh',hbig⟩ := large hA (zero_lt_one.trans_le hh) hr
    (step _ hh (automatic hx hy _)) hs'
  have hle : T-s ≤ coefficient A 1 := by linarith only [hs.1,haT]
  exact ⟨s,hs,he,hl,hd',hh',fun hp' => hbig (step _ ((one_le_div hr).mpr hle) hp')⟩

end LogEuler.Plane.Feed
