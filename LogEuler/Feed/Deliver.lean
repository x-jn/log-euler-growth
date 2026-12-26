/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Contact
public import LogEuler.Feed.Represent
public import LogEuler.Feed.Bound

/-! Recover the labels of all unbounded pressure from one and the same scalar. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed


theorem selected {g : Field} {B : ℝ} {x : Point} (h : deep g B x ≠ 0) :
    g x ≠ 0 ∧ (1 + log (B / |g x|)) ^ 2 < -log ‖x‖ := by
  unfold deep quiet at h
  simp only [Pi.sub_apply,one_mul] at h
  split at h
  · exact (h (sub_self _)).elim
  · rename_i e
    exact ⟨by simpa using h,lt_of_not_ge e⟩

theorem anchor_cost {g : Field} {a T B c : ℝ} {x : Point}
    (hx : 0 < x.1) (hy : 0 < x.2) (hB : 1 ≤ B) (hd : Depleted g B 1)
    (hz : g x ≠ 0) (hc : 0 < c) (h : T-a ≤ c) :
    budgetValue 0 c T a (depth x) ≤ c * (1 + log (B / |g x|)) ^ 2 := by
  have hp := abs_pos.mpr hz
  have h₀ : 0 < B := zero_lt_one.trans_le hB
  have hh := (depth_bounds hx hy).1
  have hi : depth x ≤ log (B / |g x|) := by
    rw [le_log_iff_exp_le (div_pos h₀ hp), le_div_iff₀ hp, mul_comm]
    have he := hd x hx hy
    rw [neg_one_mul,exp_neg,← div_eq_mul_inv] at he
    exact (le_div_iff₀ (exp_pos _)).mp he
  simp only [budgetValue, Nat.zero_add, pow_one]
  calc
    _ ≤ c * (1 + depth x) ^ 2 := by
      have ht := mul_le_mul_of_nonneg_right h (sq_nonneg (depth x))
      linarith only [ht,hc,mul_le_mul_of_nonneg_left hh hc.le]
    _ ≤ _ := by gcongr

theorem final_cost {t T c : ℝ} {x : Point}
    (hx : 0 < x.1) (hy : 0 < x.2) (ht : t ≤ T) (hc : 0 < c) :
    c * (-log ‖x‖) ≤ budgetValue 0 c T t (depth x) := by
  have hi := log_le_log (lt_min hx hy) (short_le hx)
  have hh := (depth_bounds hx hy).2.2
  simp only [budgetValue,Nat.zero_add,pow_one]
  exact le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (by linarith only [hi,hh]) hc.le)

theorem renewal : Renewal := by
  intro A hA
  let c := coefficient A 1
  have hc : 0 < c := coefficient_pos hA 1
  refine ⟨c,hc,?_⟩
  intro f T θ u _ ho hf sol t₀ ht₀
  obtain ⟨a,hl,ha'⟩ := exists_between (max_lt ht₀.2 (sub_lt_self T hc))
  have ⟨hi,hc'⟩ := max_lt_iff.mp hl
  have ha := ht₀.1.trans_lt hi
  have haT : T-a ≤ coefficient A 1 := by change T-a ≤ c; linarith only [hc']
  have sa := sol a ⟨ha,ha'⟩
  have hat : a ∈ Icc 0 a := ⟨ha.le,le_rfl⟩
  obtain ⟨B₀,_,h₀⟩ := initial_one (sa.rapid_at hat) (sa.parity unique_single ho hat).1
  let B := max A B₀
  have hB : 1 ≤ B := hA.trans (le_max_left _ _)
  have hdp : Depleted (θ a) B 1 := fun x hx hy =>
    (h₀ x hx hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  obtain ⟨C,hC,hq⟩ := quiet_bound B hB
  refine ⟨a,⟨hi,ha'⟩,B,C,hB,hC,?_⟩
  intro t ht
  have h := sol t ⟨ha.trans ht.1,ht.2⟩
  have htt : t ∈ Icc 0 t := ⟨h.1.le,le_rfl⟩
  have hb := (h.bound_iff htt (zero_le_one.trans hA)).mpr hf
  obtain ⟨hm,hb'⟩ := hq (h.rapid_at htt) (h.parity unique_single ho htt).1
    (fun z => (hb z).trans (le_max_left _ _))
  refine ⟨represents (h.rapid_at htt) (h.2.2.2.2.2 t htt).2.1 hm hb',?_⟩
  intro x hx hy hd
  obtain ⟨hz,hr⟩ := selected hd
  obtain ⟨X,hX,he,hp⟩ := carrier h ho hx hy hz
  subst x
  have hcons (s : ℝ) (hs : s ∈ Icc 0 t) : θ s (X s) = θ t (X t) := by
    rw [h.conserved hX hs,h.conserved hX htt]
  refine ⟨hr,X,hX,rfl,fun s hs => ⟨(hp s hs).1,(hp s hs).2,hcons s hs⟩,?_⟩
  intro r h₁ h₂
  have ha₀ : a ∈ Icc 0 t := ⟨ha.le,ht.1.le⟩
  have hv := hcons a ha₀
  have hlow := anchor_cost (hp a ha₀).1 (hp a ha₀).2 hB hdp (by rw [hv]; exact hz) hc haT
  rw [hv] at hlow
  have hhigh := final_cost hx hy ht.2.le hc
  obtain ⟨s,hs,he,hl,hd',hh,hw⟩ := contact hA h ho hf hX hp ha.le ht.1 ht.2.le haT
    (hlow.trans_lt h₁) (h₂.trans_le hhigh)
  have hs' : s ∈ Ioo 0 t := ⟨ha.trans hs.1,hs.2⟩
  obtain ⟨hx',hy'⟩ := hp s (Ioo_subset_Icc_self hs')
  have hslope := hasDerivAt_iff_tendsto_slope.mp (depth_deriv hX hs' hx' hy')
  have hlim : Tendsto (fun q => (depth (X q) - depth (X s)) / (q-s)) (𝓝[≠] s)
      (𝓝 (coordRate (X s) (u s (X s)))) := by
    apply hslope.congr'
    filter_upwards with q
    exact slope_def_field _ _ _
  exact ⟨s,hs,he,hl,by simpa using hh,
    ⟨_,hlim,by simpa using hd'⟩,hw⟩

end LogEuler.Plane.Feed
