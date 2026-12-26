/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Pulse

/-! Recover a signed scalar difference at a prescribed heat scale. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Feed

private theorem frozen_zero (h : ℝ) (b : Bool) (g : Field)
    (he : ∀ z, g (axisFlip b z) = g z) : physicalSlice g h = 0 := by
  have hk (z : Point) : mixedHeat h (axisFlip b z) = -mixedHeat h z := by
    cases b <;> simp [mixedHeat, sq, neg_div]
  have ht := (axisFlip_volume b).integral_comp (axisFlip b).toHomeomorph.measurableEmbedding
    (fun z => g z * mixedHeat h z)
  simp only [he, hk, mul_neg, integral_neg] at ht
  exact neg_eq_self.mp ht

/-- Away from either ball, the first moment pays for the full increment. -/
private theorem contrast_bound {A η R D h : ℝ} (hA : 0 < A) (he : 0 ≤ η)
    (hR : 0 < R) (hD : 0 < D) (hh : 0 < h) (P Q : Field)
    (hp : Continuous P) (hq : Continuous Q)
    (hap : ∀ z, |P z| ≤ A) (haq : ∀ z, |Q z| ≤ A)
    (hi : ∀ z, ‖z‖ ≤ R / 2 → ‖z‖ ≤ 1024 * D * √h →
      (P z - Q z) * mixedHeat h z ≤ η * |mixedHeat h z|) :
    h * (physicalSlice P h - physicalSlice Q h) ≤
      100 * η + 400 * A * √h / R + 200 * A / (1024 * D) := by
  let B := 4 * A / R + 2 * A / (1024 * D * √h)
  have hs := sqrt_pos.mpr hh
  have hB : 0 < B := by unfold B; positivity
  have hfar (z : Point) (hz : ¬ (‖z‖ ≤ R / 2 ∧ ‖z‖ ≤ 1024 * D * √h)) :
      2 * A ≤ B * ‖z‖ := by
    unfold B
    rw [add_mul]
    by_cases hr : ‖z‖ ≤ R / 2
    · have hd := le_of_not_ge (fun h => hz ⟨hr,h⟩)
      refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 1024 * D * √h)]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ hR]
      nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hr) hA.le]
  have hpoint (z : Point) :
      (P z - Q z) * mixedHeat h z ≤
        η * |mixedHeat h z| + B * (‖z‖ * |mixedHeat h z|) := by
    by_cases hz : ‖z‖ ≤ R / 2 ∧ ‖z‖ ≤ 1024 * D * √h
    · exact (hi z hz.1 hz.2).trans (le_add_of_nonneg_right (by positivity))
    have hd : |P z - Q z| ≤ 2 * A :=
      (abs_sub _ _).trans ((add_le_add (hap z) (haq z)).trans_eq (two_mul A).symm)
    refine (le_abs_self _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd.trans (hfar z hz)) (abs_nonneg _)
  have hint (g : Field) (hc : Continuous g) (hb : ∀ z, |g z| ≤ A) :
      Integrable (fun z => g z * mixedHeat h z) :=
    (mixedHeat_integrable hh).bdd_smul A hc.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hip := hint P hp hap
  have hiq := hint Q hq haq
  obtain ⟨_,hm,hw,hw'⟩ := mixedHeat_bounds hh
  have h₁ := (mixedHeat_integrable hh).abs.const_mul η
  have h₂ := hw.const_mul B
  have hu : physicalSlice P h - physicalSlice Q h ≤ η * (100 / h) + B * (100 / √h) := by
    calc
      _ = ∫ z, (P z - Q z) * mixedHeat h z := by
        simp_rw [sub_mul]
        rw [integral_sub hip hiq]
        rfl
      _ ≤ ∫ z, η * |mixedHeat h z| + B * (‖z‖ * |mixedHeat h z|) := by
        refine integral_mono ?_ (h₁.add h₂) hpoint
        simp_rw [sub_mul]
        exact hip.sub hiq
      _ ≤ _ := by
        rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hm he) (mul_le_mul_of_nonneg_left hw' hB.le)
  refine (mul_le_mul_of_nonneg_left hu hh.le).trans_eq ?_
  have hscale (s : ℝ) (hs' : 0 < s) :
      s^2 * (η * (100 / s^2) + (4 * A / R + 2 * A / (1024 * D * s)) * (100 / s)) =
        100 * η + 400 * A * s / R + 200 * A / (1024 * D) := by
    field_simp
    ring
  simpa only [B, Real.sq_sqrt hh.le] using hscale _ hs

private theorem long_cost {A R h v : ℝ} (hR : 0 < R) (hh : 0 < h)
    (hv : |v| ≤ A * (2 / √h)) : -(h * (v/R)) ≤ 2 * A * √h / R := by
  have hb := ratio_bound hR le_rfl hR hv
  rw [← mul_neg]
  refine (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hb) hh.le).trans_eq ?_
  have hs := sqrt_pos.mpr hh
  field_simp
  rw [sq_sqrt hh.le]
  ring

/-- A pulse forces an oriented contrast on a short-coordinate line. Both
localization bounds hold for the same displacement and the same heat time. -/
theorem pair_of_pulse {f : Field} {x : Point} {A G h : ℝ} (hf : Rapid f) (ho : OddOdd f)
    (hA : 1 ≤ A) (hf₀ : ∀ z, |f z| ≤ A) (hx : 0 < x.1) (hy : 0 < x.2)
    (hg : 1 ≤ G) (hp : Pulse f x A G h) :
    ∃ p q, Pair f x (A * G / (1024 * depth x)) h p q := by
  have hh := hp.1.1
  have hA' := zero_lt_one.trans_le hA
  have hD := zero_lt_one.trans_le (depth_bounds hx hy).1
  have hR := long_pos hx
  let η := A * G / (1024 * depth x)
  let U := 100 * η + 400 * A * √h / ‖x‖ + 200 * A / (1024 * depth x)
  have hη : 0 < η := by unfold η; positivity
  have hsum : U + 2 * A * √h / ‖x‖ <
      A * G / depth x + 1024 * A * √h / ‖x‖ := by
    have he : A * G / depth x = 1024 * η := by unfold η; ring
    have h₁ : A / (1024 * depth x) ≤ η :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right hA'.le hg) (by positivity)
    have h₂ : 0 < A * √h / ‖x‖ := by positivity
    unfold U
    rw [he]
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [hη,h₁,h₂]
  obtain ⟨a,ha,b,hb,hd,he⟩ := slice_ratios hf ho hh hx hy
  have hv := slice_speed hf hA hf₀ hh x
  have hr : ‖x‖ = max x.1 x.2 := by simp [Prod.norm_def, abs_of_pos hx, abs_of_pos hy]
  by_contra hno
  apply (not_lt_of_ge hp.2)
  refine lt_of_le_of_lt ?_ hsum
  unfold ratio
  rcases le_total x.2 x.1 with h₁ | h₂
  · let P : Field := fun z => f ((x.1,b) + z)
    let Q : Field := fun z => f (x.1,b+z.2)
    have hi (z : Point) (hz : ‖z‖ ≤ ‖x‖ / 2) (hz' : ‖z‖ ≤ 1024 * depth x * √h) :
        (Q z - P z) * mixedHeat h z ≤ η * |mixedHeat h z| := by
      exact le_of_not_gt fun ht => hno
        ⟨_,_,z,hz,hz',Or.inl ⟨h₁,b,hb,rfl,rfl,ht⟩⟩
    have ht := contrast_bound hA' hη.le hR hD hh Q P
      (hf.1.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_snd)))
      (hf.1.continuous.comp (continuous_const.add continuous_id))
      (fun _ => hf₀ _) (fun _ => hf₀ _) hi
    have hs : -(h * ((sliceV f h x).2 / x.2)) ≤ U := by
      rw [frozen_zero h true Q (fun _ => rfl), zero_sub, mul_neg] at ht
      rw [he]
      exact ht
    have hl := long_cost hx hh ((norm_fst_le _).trans hv)
    have hn : ‖x‖ = x.1 := by rw [hr, max_eq_left h₁]
    rw [hn]
    linarith only [hs,hl]
  · let P : Field := fun z => f ((a,x.2) + z)
    let Q : Field := fun z => f (a+z.1,x.2)
    have hi (z : Point) (hz : ‖z‖ ≤ ‖x‖ / 2) (hz' : ‖z‖ ≤ 1024 * depth x * √h) :
        (P z - Q z) * mixedHeat h z ≤ η * |mixedHeat h z| := by
      exact le_of_not_gt fun ht => hno
        ⟨_,_,z,hz,hz',Or.inr ⟨h₂,a,ha,rfl,rfl,ht⟩⟩
    have ht := contrast_bound hA' hη.le hR hD hh P Q
      (hf.1.continuous.comp (continuous_const.add continuous_id))
      (hf.1.continuous.comp ((continuous_const.add continuous_fst).prodMk continuous_const))
      (fun _ => hf₀ _) (fun _ => hf₀ _) hi
    have hs : -(h * ((sliceV f h x).1 / x.1)) ≤ U := by
      rw [frozen_zero h false Q (fun _ => rfl), sub_zero] at ht
      rw [hd, mul_neg, neg_neg]
      exact ht
    have hl := long_cost hy hh ((norm_snd_le _).trans hv)
    have hn : ‖x‖ = x.2 := by rw [hr, max_eq_right h₂]
    rw [hn]
    linarith only [hs,hl]

end LogEuler.Plane.Feed
