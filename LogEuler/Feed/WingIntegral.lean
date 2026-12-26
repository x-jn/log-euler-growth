/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Wings

/-! Quantitative mass of signed endpoint contrasts at a heat scale. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Feed

private theorem wing_meas {g : Field} (hg : Continuous g) (w : Point)
    (b : Bool) (η H R h : ℝ) : MeasurableSet (wing g w b η H R h) := by
  have ht : Continuous (turn b) := (axisFlip b).continuous
  have hm : Measurable (mixedHeat h) := by unfold mixedHeat sq; fun_prop
  have ha : Measurable (fun z => |mixedHeat h z|) := continuous_abs.measurable.comp hm
  have hp : Measurable (fun z : Point => g (w+z)) :=
    (hg.comp (continuous_const.add continuous_id)).measurable
  have hq : Measurable (fun z : Point => g (w+turn b z)) :=
    (hg.comp (continuous_const.add ht)).measurable
  have hn : Measurable (fun z : Point => ‖z‖) := continuous_norm.measurable
  unfold wing
  simp only [ofPred_and]
  exact (measurableSet_le hn measurable_const).inter
    ((measurableSet_le hn measurable_const).inter
      ((measurableSet_lt (measurable_const.mul ha)
        ((measurable_const.mul hp).mul hm)).inter
        (measurableSet_lt (measurable_const.mul ha)
          ((measurable_const.mul (hp.sub hq)).mul hm))))

private theorem reflected_integral {F W : Field} (b : Bool)
    (hi : Integrable F) (hj : Integrable W)
    (hle : ∀ z, F z + F (axisFlip b z) ≤ 2 * W z) :
    (∫ z, F z) ≤ ∫ z, W z := by
  have hr : Integrable (fun z => F (axisFlip b z)) :=
    ((axisFlip_volume b).integrable_comp hi.aestronglyMeasurable).mpr hi
  have ht : (∫ z, F z + F (axisFlip b z)) ≤ ∫ z, 2 * W z :=
    integral_mono (hi.add hr) (hj.const_mul 2) hle
  have he := (axisFlip_volume b).integral_comp (axisFlip b).toHomeomorph.measurableEmbedding F
  rw [integral_add hi hr, he, integral_const_mul] at ht
  linarith

private theorem outside_wing {A H R h : ℝ} (ha : 0 < A) (hH : 0 < H)
    (hr : 0 < R) (hh : 0 < h) (z : Point)
    (hz : ¬ (‖z‖ ≤ R / 2 ∧ ‖z‖ ≤ 1024 * H * √h)) :
    A ≤ (4 * A / R + 2 * A / (1024 * H * √h)) * ‖z‖ := by
  refine (show A ≤ 2 * A by linarith).trans ?_
  rw [add_mul]
  by_cases h₁ : ‖z‖ ≤ R / 2
  · have h₂ := le_of_not_ge (fun h => hz ⟨h₁,h⟩)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 1024 * H * √h)]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h₁) ha.le]

/-- Subtract the exceptional mass before pairing each displacement with
its reflection. If their sum is large, every large endpoint belongs to the wing. -/
theorem wing_integral {A η H R h : ℝ} (ha : 0 < A) (he : 0 ≤ η) (hH : 0 < H)
    (hr : 0 < R) (hh : 0 < h) {g : Field} (hf : Rapid g) (h₀ : ∀ z, |g z| ≤ A)
    (w : Point) (b : Bool) :
    MeasurableSet (wing g w b η H R h) ∧
    h * (orientation b * physicalSlice (fun z => g (w+z)) h) ≤
      100*η + 400*A*√h/R + 200*A/(1024*H) +
        2*A*h*(∫ z, (wing g w b η H R h).indicator (fun v => |mixedHeat h v|) z) := by
  have hm := wing_meas hf.1.continuous w b η H R h
  refine ⟨hm,?_⟩
  let B := 4 * A / R + 2 * A / (1024 * H * √h)
  have hB : 0 < B := by unfold B; positivity
  let I : Field := (wing g w b η H R h).indicator (fun z => |mixedHeat h z|)
  let L : Field := fun z => orientation b * g (w+z) * mixedHeat h z
  let F : Field := fun z => L z - 2 * A * I z
  let W : Field := fun z => η * |mixedHeat h z| + B * (‖z‖ * |mixedHeat h z|)
  have hk (z : Point) : mixedHeat h (axisFlip b z) = -mixedHeat h z := by
    cases b <;> simp [mixedHeat, sq, neg_div]
  have hab (z : Point) : |mixedHeat h (axisFlip b z)| = |mixedHeat h z| := by
    rw [hk,abs_neg]
  have hsum (z : Point) :
      L z + L (axisFlip b z) =
        orientation b * (g (w+z) - g (w+turn b z)) * mixedHeat h z := by
    unfold L
    rw [hk, show axisFlip b z = turn b z from rfl]
    ring
  have hL (z : Point) : L z ≤ A * |mixedHeat h z| := by
    refine (le_abs_self _).trans ?_
    unfold L
    rw [abs_mul, abs_mul, show |orientation b| = 1 by cases b <;> simp [orientation], one_mul]
    exact mul_le_mul_of_nonneg_right (h₀ _) (abs_nonneg _)
  have hF (z : Point) : F z ≤ L z := by
    have hI : 0 ≤ I z := indicator_nonneg (fun _ _ => abs_nonneg _) _
    exact sub_le_self _ (by positivity)
  have hgood (z : Point) (hz : ‖z‖ ≤ R / 2 ∧ ‖z‖ ≤ 1024 * H * √h)
      (hp : η * |mixedHeat h z| < L z + L (axisFlip b z)) :
      F z ≤ η * |mixedHeat h z| := by
    by_cases hq : η * |mixedHeat h z| < L z
    · have hw : z ∈ wing g w b η H R h :=
        ⟨hz.1,hz.2,hq,hp.trans_eq (hsum z)⟩
      have hi : I z = |mixedHeat h z| := indicator_of_mem hw _
      unfold F
      rw [hi]
      linarith only [hL z, mul_nonneg ha.le (abs_nonneg (mixedHeat h z)),
        mul_nonneg he (abs_nonneg (mixedHeat h z))]
    exact (hF z).trans (le_of_not_gt hq)
  have hpair (z : Point) : F z + F (axisFlip b z) ≤ 2 * W z := by
    have h₁ : η * |mixedHeat h z| ≤ W z := le_add_of_nonneg_right (by positivity)
    rw [two_mul]
    by_cases hz : ‖z‖ ≤ R / 2 ∧ ‖z‖ ≤ 1024 * H * √h
    · by_cases hp : η * |mixedHeat h z| < L z + L (axisFlip b z)
      · have ht := hgood (axisFlip b z) (by simpa using hz) (by
          rw [axisFlip_twice, hab, add_comm]
          exact hp)
        rw [hab] at ht
        exact add_le_add ((hgood z hz hp).trans h₁) (ht.trans h₁)
      · have hw : 0 ≤ W z := (mul_nonneg he (abs_nonneg _)).trans h₁
        exact (add_le_add (hF z) (hF _)).trans
          ((le_of_not_gt hp).trans (h₁.trans (le_add_of_nonneg_right hw)))
    · have h₂ : A * |mixedHeat h z| ≤ W z := by
        refine le_add_of_nonneg_of_le (by positivity) ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (outside_wing ha hH hr hh z hz) (abs_nonneg _)
      have ht := hL (axisFlip b z)
      rw [hab] at ht
      exact add_le_add ((hF z).trans ((hL z).trans h₂)) ((hF _).trans (ht.trans h₂))
  have hLi : Integrable L := by
    have hu := (slice_identity (hf.translate w).integrable hh).1
    simpa only [L, mul_assoc] using hu.const_mul (orientation b)
  have hIi : Integrable I := (mixedHeat_integrable hh).abs.indicator hm
  have hFi : Integrable F := hLi.sub (hIi.const_mul (2*A))
  obtain ⟨_,hmass,hw,hw'⟩ := mixedHeat_bounds hh
  have h₁ := (mixedHeat_integrable hh).abs.const_mul η
  have h₂ := hw.const_mul B
  have hu : (∫ z, L z - 2*A*I z) ≤
      ∫ z, η * |mixedHeat h z| + B * (‖z‖ * |mixedHeat h z|) :=
    reflected_integral b hFi (show Integrable W from h₁.add h₂) hpair
  have hL0 : (∫ z, L z) = orientation b * physicalSlice (fun z => g (w+z)) h := by
    simp only [L, mul_assoc, physicalSlice, integral_const_mul]
  rw [integral_sub hLi (hIi.const_mul (2*A)), hL0, integral_add h₁ h₂,
    integral_const_mul, integral_const_mul, integral_const_mul] at hu
  have hbound := hu.trans (add_le_add (mul_le_mul_of_nonneg_left hmass he)
    (mul_le_mul_of_nonneg_left hw' hB.le))
  have hscale (s : ℝ) (hs : 0 < s) :
      s^2 * (η * (100 / s^2) + (4 * A / R + 2 * A / (1024 * H * s)) * (100 / s)) =
        100 * η + 400 * A * s / R + 200 * A / (1024 * H) := by
    field_simp
    ring
  have hc : h * (η * (100 / h) + B * (100 / √h)) =
      100 * η + 400 * A * √h / R + 200 * A / (1024 * H) := by
    simpa only [B, Real.sq_sqrt hh.le] using hscale _ (sqrt_pos.mpr hh)
  have hv := (mul_le_mul_of_nonneg_left hbound hh.le).trans_eq hc
  rw [mul_sub] at hv
  change _ ≤ _ + 2*A*h*(∫ z, I z)
  linarith only [hv]

end LogEuler.Plane.Feed
