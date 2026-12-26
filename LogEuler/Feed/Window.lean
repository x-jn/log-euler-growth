/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Values
public import LogEuler.Feed.Tangent
public import LogEuler.Feed.Slice
public import LogEuler.Feed.Scales
public import LogEuler.Feed.Probe

/-! The two mean-value points see the same outer strain and only one short heat window. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

variable {x : Point} {A G h : ℝ} {f : Field}

def ratio (x v : Point) : ℝ := v.1 / x.1 + v.2 / x.2

private theorem first_short (hf : Rapid f) (hA : 1 ≤ A) (h₀ : ∀ z, |f z| ≤ A)
    (hh : 0 < h) (hx : 0 < x.1) (hy : 0 < x.2) :
    |ratio x (sliceV f h x)| ≤ (4 * A / √h) * (min x.1 x.2)⁻¹ := by
  let v := sliceV f h x
  have hv : ‖v‖ ≤ A * (2 / √h) := slice_speed hf hA h₀ hh x
  have ht := lt_min hx hy
  have h1 := ratio_bound hx (min_le_left _ _) ht ((norm_fst_le v).trans hv)
  have h2 := ratio_bound hy (min_le_right _ _) ht ((norm_snd_le v).trans hv)
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private theorem second_short (hf : Rapid f) (hA : 1 ≤ A) (h₀ : ∀ z, |f z| ≤ A)
    (hh : 0 < h) (hg : 1 ≤ G) (hx : 0 < x.1) (hy : 0 < x.2)
    {a b : ℝ} (ha : a ∈ Icc 0 x.1) (hb : b ∈ Icc 0 x.2)
    (hd : (sliceV f h x).1 / x.1 = -physicalSlice (fun z => f ((a,x.2) + z)) h)
    (he : (sliceV f h x).2 / x.2 = physicalSlice (fun z => f ((x.1,b) + z)) h)
    (ht : Probe f x (exp G)) :
    |ratio x (sliceV f h x)| ≤ (128 * A / √h) * (exp G / ‖x‖) := by
  have hpos : 0 < A := by linarith
  have hs := sqrt_pos.mpr hh
  have hp : 1 ≤ exp G := one_le_exp_iff.mpr (by linarith)
  have hv := slice_speed hf hA h₀ hh x
  by_cases hq : ‖x‖ ≤ min x.1 x.2 * exp G
  · have hd := lt_min hx hy
    have hr := long_pos hx
    refine (first_short hf hA h₀ hh hx hy).trans (mul_le_mul
      (div_le_div_of_nonneg_right (by linarith) (by positivity)) ?_ (by positivity) (by positivity))
    rw [le_div_iff₀ hr, inv_mul_le_iff₀ hd]
    exact hq
  have hr : ‖x‖ = max x.1 x.2 := by simp [Prod.norm_def, abs_of_pos hx, abs_of_pos hy]
  have hb' : A * (2 / √h) / ‖x‖ ≤ 64 * A * exp G / (‖x‖ * √h) := by
    have hu := long_pos hx
    field_simp
    linarith
  unfold ratio
  refine (abs_add_le _ _).trans ?_
  rw [show (128 * A / √h) * (exp G / ‖x‖) =
      64 * A * exp G / (‖x‖ * √h) + 64 * A * exp G / (‖x‖ * √h) by ring]
  rcases le_total x.1 x.2 with hl|hl
  · have hn : ‖((a,x.2) : Point)‖ = ‖x‖ := by
      rw [hr, max_eq_right hl]
      simp [Prod.norm_def, abs_of_nonneg ha.1, abs_of_pos hy, max_eq_right (ha.2.trans hl)]
    apply add_le_add
    · rw [hd, abs_neg]
      rw [hr, max_eq_right hl, min_eq_left hl] at hq
      rw [← hn]
      refine slice_subtract hf hp hA h₀ hh (hn.symm ▸ long_pos hx) false
        (fun z => f (a+z.1,x.2))
        (hf.1.continuous.comp ((continuous_const.add continuous_fst).prodMk continuous_const))
        (fun _ => rfl) (fun _ => h₀ _) ?_
      rw [hn,hr,max_eq_right hl]
      exact ht.2 (lt_of_not_ge hq) a ha
    · rw [← show ‖x‖ = x.2 by rw [hr,max_eq_right hl]]
      exact (ratio_bound (long_pos hx) le_rfl (long_pos hx) ((norm_snd_le _).trans hv)).trans hb'
  · have hn : ‖((x.1,b) : Point)‖ = ‖x‖ := by
      rw [hr, max_eq_left hl]
      simp [Prod.norm_def, abs_of_nonneg hb.1, abs_of_pos hx, max_eq_left (hb.2.trans hl)]
    apply add_le_add
    · rw [← show ‖x‖ = x.1 by rw [hr,max_eq_left hl]]
      exact (ratio_bound (long_pos hx) le_rfl (long_pos hx) ((norm_fst_le _).trans hv)).trans hb'
    · rw [he]
      rw [hr, max_eq_left hl, min_eq_right hl] at hq
      rw [← hn]
      refine slice_subtract hf hp hA h₀ hh (hn.symm ▸ long_pos hx) true
        (fun z => f (x.1,b+z.2))
        (hf.1.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_snd)))
        (fun _ => rfl) (fun _ => h₀ _) ?_
      rw [hn,hr,max_eq_left hl]
      exact ht.1 (lt_of_not_ge hq) b hb

theorem one_window (hf : Rapid f) (ho : OddOdd f) (hA : 1 ≤ A) (h₀ : ∀ z, |f z| ≤ A)
    (hh : 0 < h) (hg : 1 ≤ G) (hx : 0 < x.1) (hy : 0 < x.2) (hw : Probe f x (exp G)) :
    |ratio x (sliceV f h x)| ≤
      256 * A / h * min (freq x G * √h) (min 1 (‖x‖ / √h)) := by
  obtain ⟨a,ha,b,hb,hd,he⟩ := slice_ratios hf ho hh hx hy
  have hp : 0 < A := by linarith
  have hs := sqrt_pos.mpr hh
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have ht' : |ratio x (sliceV f h x)| ≤ 256 * A / √h * freq x G := by
      have hr := long_pos hx
      have hm := lt_min hx hy
      unfold freq
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      rw [mul_min_of_nonneg _ _ (by positivity)]
      apply le_min
      · exact (second_short hf hA h₀ hh hg hx hy ha hb hd he hw).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith)
            (by positivity)) (by positivity))
      · exact (first_short hf hA h₀ hh hx hy).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith)
            (by positivity)) (by positivity))
    refine ht'.trans_eq ?_
    field_simp
    rw [sq_sqrt hh.le, mul_comm]
  · have hfz : ‖((x.1,b) : Point) - (a,x.2)‖ ≤ ‖x‖ := by
      simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
        abs_of_pos hx, abs_of_pos hy]
      exact max_le (le_max_of_le_left (abs_le.mpr (by constructor <;> linarith [ha.1,ha.2])))
        (le_max_of_le_right (abs_le.mpr (by constructor <;> linarith [hb.1,hb.2])))
    rw [ratio, hd, he, neg_add_eq_sub]
    exact mixed_outer hf hA h₀ hh hfz

end LogEuler.Plane.Feed

