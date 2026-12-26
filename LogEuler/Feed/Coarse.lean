/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Pulse

/-! A common integrable majorant for all heat scales outside the separated band. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace LogEuler.Plane.Feed

variable {x p : Point} {G M R : ℝ}

private theorem window_nn (hp : p ∈ mixDomain) (hm : 0 < M) (hr : 0 < R) :
    0 ≤ heatWindow M R p := by
  have ht := mul_pos hp.1.1 hp.2
  unfold heatWindow
  positivity

/-- The long window already covers radii above one. Below one use a
unit outer radius for the large heat scales and a separate window at
the distance to the nearest axis for the short ones. -/
private theorem outside (hx : 0 < x.1) (hy : 0 < x.2)
    (hp : p ∈ mixDomain) (hbad : ¬ Band x G (p.1*p.2)) :
    heatWindow (freq x (depth x)) ‖x‖ p ≤
      heatWindow (freq x G) ‖x‖ p +
      heatWindow (exp (√(depth x))) 1 p +
      heatWindow (min 1 (min x.1 x.2))⁻¹ (min 1 (min x.1 x.2)) p := by
  let r := √(p.1*p.2)
  let b := min x.1 x.2
  let s := min 1 b
  have ht := mul_pos hp.1.1 hp.2
  have hr : 0 < r := sqrt_pos.mpr ht
  have hb : 0 < b := lt_min hx hy
  have hs : 0 < s := lt_min one_pos hb
  have hlong := window_nn hp (zero_lt_one.trans_le (freq_one x G)) (long_pos hx)
  have hmid := window_nn hp (exp_pos (√(depth x))) one_pos
  have hshort := window_nn hp (inv_pos.mpr hs) hs
  have hn : 0 ≤ exp (-p.2) / (p.1*p.2) := by positivity
  by_cases hg : 1 ≤ freq x G * r
  · refine le_trans ?_ ((le_add_of_nonneg_right hmid).trans (le_add_of_nonneg_right hshort))
    unfold heatWindow
    apply mul_le_mul_of_nonneg_left _ hn
    exact le_min (((min_le_right _ _).trans (min_le_left _ _)).trans hg) (min_le_right _ _)
  have hr1 : r ≤ 1 :=
    (le_mul_of_one_le_left hr.le (freq_one x G)).trans (not_le.mp hg).le
  by_cases hlarge : exp (-√(depth x)) ≤ r
  · have hsat : 1 ≤ exp (√(depth x)) * r := by
      rw [exp_neg] at hlarge
      exact (mul_inv_cancel₀ (exp_pos _).ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hlarge (exp_pos _).le)
    refine le_trans ?_ ((le_add_of_nonneg_left hlong).trans (le_add_of_nonneg_right hshort))
    unfold heatWindow
    apply mul_le_mul_of_nonneg_left _ hn
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans
      (le_min hsat (le_min le_rfl ((one_le_div hr).mpr hr1)))
  have hsmall : r ≤ b := by
    by_contra! h
    refine hbad ⟨ht, h.le, ?_, (not_le.mp hlarge).le⟩
    by_contra! hfar
    apply hg
    rw [← div_le_iff₀ hr]
    apply le_max_of_le_right
    refine le_min ?_ ?_
    · rw [div_le_div_iff₀ hr (long_pos hx), one_mul, mul_comm]
      exact ((div_lt_iff₀ (exp_pos G)).mp hfar).le
    · simpa only [one_div] using one_div_le_one_div_of_le hb h.le
  have hrs : r ≤ s := le_min hr1 hsmall
  have hf : freq x (depth x) ≤ s⁻¹ := by
    apply max_le ((one_le_inv₀ hs).mpr (min_le_left _ _))
    exact (min_le_right _ _).trans ((inv_le_inv₀ hb hs).mpr (min_le_right _ _))
  have hsat : s⁻¹ * r ≤ 1 := by rw [inv_mul_le_iff₀ hs, mul_one]; exact hrs
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg hlong hmid))
  unfold heatWindow
  apply mul_le_mul_of_nonneg_left _ hn
  exact ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right hf hr.le)).trans
    (le_min le_rfl (hsat.trans (le_min le_rfl ((one_le_div hr).mpr hrs))))

/-- The three window integrals cost at most `64 e G H`, `128 e H` and
`32 e H`, respectively, where `H` is the depth. -/
theorem coarse_224 {x : Point} {G : ℝ} (hx : 0 < x.1) (hy : 0 < x.2) (hg : 1 ≤ G) :
    ∃ F : Point → ℝ, IntegrableOn F mixDomain ∧ (∀ p ∈ mixDomain, 0 ≤ F p) ∧
      (∫ p in mixDomain, F p) ≤ 224 * exp 1 * G * depth x ∧
      ∀ p ∈ mixDomain, ¬ Band x G (p.1 * p.2) →
        heatWindow (freq x (depth x)) ‖x‖ p ≤ F p := by
  let s := min 1 (min x.1 x.2)
  have hs : 0 < s := lt_min one_pos (lt_min hx hy)
  have hsi : 1 ≤ s⁻¹ := (one_le_inv₀ hs).mpr (min_le_left _ _)
  have hm := freq_one x G
  have hr := long_pos hx
  obtain ⟨hh, _, hmin⟩ := depth_bounds hx hy
  have hH := zero_le_one.trans hh
  have hi := heatWindow_integrable (zero_lt_one.trans_le hm) hr
  have hj := heatWindow_integrable (exp_pos (√(depth x))) one_pos
  have hk := heatWindow_integrable (inv_pos.mpr hs) hs
  refine ⟨fun p => heatWindow (freq x G) ‖x‖ p + heatWindow (exp (√(depth x))) 1 p +
    heatWindow s⁻¹ s p, (hi.integrable.add hj.integrable).add hk.integrable,
    fun p hp => add_nonneg (add_nonneg (window_nn hp (zero_lt_one.trans_le hm) hr)
      (window_nn hp (exp_pos _) one_pos)) (window_nn hp (inv_pos.mpr hs) hs),
    ?_, fun _ hp => outside hx hy hp⟩
  have hlong := heat_window_bound hm hr (freq_len hx hy hg)
  rw [mul_assoc (32 * exp 1)] at hlong
  have ha := hlong.trans (mul_le_mul_of_nonneg_left (freq_bound hx hy hg) (by positivity))
  have he : 1 ≤ exp (√(depth x)) := one_le_exp (sqrt_nonneg _)
  have hmid := heat_window_bound he one_pos (by rwa [mul_one])
  rw [mul_one, log_exp, mul_assoc (32 * exp 1), ← pow_two] at hmid
  have hsqrt : (1 + √(depth x))^2 ≤ 4 * depth x := by
    nlinarith [sq_sqrt hH, sq_nonneg (√(depth x) - 1)]
  have hb := hmid.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  have hshort := heat_window_bound hsi hs (inv_mul_cancel₀ hs.ne').ge
  rw [inv_mul_cancel₀ hs.ne', log_one, add_zero, mul_one] at hshort
  have hlog : 1 + log s⁻¹ ≤ depth x := by
    rw [log_inv]
    unfold s
    rcases le_total 1 (min x.1 x.2) with h|h
    · rwa [min_eq_left h, log_one, neg_zero, add_zero]
    · rw [min_eq_right h, ← sub_eq_add_neg]
      exact hmin
  have hc := hshort.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  have hd : exp 1 * depth x ≤ exp 1 * G * depth x :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (exp_pos _).le hg) hH
  refine (integral_add (hi.integrable.add hj.integrable) hk.integrable).trans_le ?_
  refine (add_le_add ((integral_add hi.integrable hj.integrable).trans_le
    (add_le_add ha hb)) hc).trans ?_
  linarith only [hd]

theorem coarse_envelope {x : Point} {G : ℝ} (hx : 0 < x.1) (hy : 0 < x.2) (hg : 1 ≤ G) :
    ∃ F : Point → ℝ, IntegrableOn F mixDomain ∧ (∀ p ∈ mixDomain, 0 ≤ F p) ∧
      (∫ p in mixDomain, F p) ≤ 2048 * exp 1 * G * depth x ∧
      ∀ p ∈ mixDomain, ¬ Band x G (p.1 * p.2) →
        heatWindow (freq x (depth x)) ‖x‖ p ≤ F p := by
  obtain ⟨F, hi, hn, hb, ho⟩ := coarse_224 hx hy hg
  have hh := (depth_bounds hx hy).1
  refine ⟨F, hi, hn, hb.trans ?_, ho⟩
  gcongr
  norm_num

end LogEuler.Plane.Feed
