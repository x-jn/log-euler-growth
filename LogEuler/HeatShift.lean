/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.VelocityHeat

/-! Translation bounds for the rotated gradient of the heat kernel. -/
@[expose] public section
noncomputable section
open MeasureTheory Real
namespace LogEuler.Plane

private def majorant (h : ℝ) (z : Point) : ℝ := exp (-sq z / (8 * h))

private def profile (h : ℝ) (z : Point) : ℝ := exp (-sq z / (4 * h))

private theorem norm_sq_le_sq (z : Point) : ‖z‖ ^ 2 ≤ sq z := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, sq]
  rcases le_total |z.1| |z.2| with h | h
  · rw [max_eq_right h, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- The estimate for a single coordinate when the shift is at most
the radius in the maximum norm. -/
private theorem square_increment {x y d r : ℝ} (hx : ‖x‖ ≤ r)
    (hd : ‖x - y‖ ≤ d) (hr : d ≤ r) : y ^ 2 - x ^ 2 ≤ 3 * d * r := by
  have hy : ‖y‖ ≤ r + d := (norm_le_norm_add_norm_sub x y).trans (add_le_add hx hd)
  have h : ‖y + x‖ ≤ 3 * r := (norm_add_le _ _).trans (by linarith)
  calc
    _ = (y - x) * (y + x) := by ring
    _ ≤ |(y - x) * (y + x)| := le_abs_self _
    _ = ‖x - y‖ * ‖y + x‖ := by rw [abs_mul, norm_sub_rev x, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ d * (3 * r) := mul_le_mul hd h (norm_nonneg _) ((norm_nonneg _).trans hd)
    _ = _ := by ring

private theorem sq_increment {z w : Point} (hn : ‖z - w‖ ≤ ‖z‖) :
    sq w - sq z ≤ 6 * ‖z - w‖ * ‖z‖ := by
  rw [sq, sq]
  linarith only [square_increment (x := z.1) (y := w.1)
      (norm_fst_le z) (norm_fst_le (z - w)) hn,
    square_increment (x := z.2) (y := w.2)
      (norm_snd_le z) (norm_snd_le (z - w)) hn]

private theorem profile_le_majorant {h : ℝ} (hh : 0 < h) (z : Point) :
    profile h z ≤ majorant h z := by
  apply exp_monotone
  have hz := (sq_nonneg ‖z‖).trans (norm_sq_le_sq z)
  field_simp
  linarith

private theorem profile_decreasing {h : ℝ} (hh : 0 < h) {z w : Point}
    (hs : sq z ≤ sq w) : profile h w ≤ profile h z :=
  exp_monotone (div_le_div_of_nonneg_right (neg_le_neg hs) (by positivity))

private theorem profile_weight {h : ℝ} (hh : 0 < h) (z : Point) :
    ‖z‖ ^ 2 / (8 * h) * profile h z ≤ majorant h z := by
  have h₁ : ‖z‖ ^ 2 / (8 * h) ≤ exp (sq z / (8 * h)) :=
    (div_le_div_of_nonneg_right (norm_sq_le_sq z) (by positivity)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  unfold profile majorant
  refine (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

private theorem profile_drop (h : ℝ) (z w : Point) :
    profile h z - profile h w ≤ (sq w - sq z) / (4 * h) * profile h z := by
  let a := (sq w - sq z) / (4 * h)
  have he : exp (-a) * profile h z = profile h w := by
    unfold profile a
    rw [← exp_add]
    congr 1
    ring
  have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-a))
    (show 0 ≤ profile h z from (exp_pos _).le)
  rw [he] at h₁
  change _ ≤ a * _
  linarith only [h₁]

/-- Absorb the radial factor into a wider Gaussian. -/
private theorem weighted_drop {h : ℝ} (hh : 0 < h) (z w : Point) :
    (profile h z - profile h w) * ‖z‖ ≤ 12 * ‖z - w‖ * majorant h z := by
  rcases le_total ‖z‖ ‖z - w‖ with hfar | hnear
  · have ha : profile h z - profile h w ≤ majorant h z :=
      (sub_le_self _ (exp_pos _).le).trans (profile_le_majorant hh z)
    have hd : ‖z‖ ≤ 12 * ‖z - w‖ :=
      hfar.trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
    exact (mul_le_mul ha hd (norm_nonneg _) (exp_pos _).le).trans_eq (mul_comm _ _)
  · have hp := (profile_drop h z w).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sq_increment hnear) (by positivity))
      (show 0 ≤ profile h z from (exp_pos _).le))
    calc
      _ ≤ 6 * ‖z - w‖ * ‖z‖ / (4 * h) * profile h z * ‖z‖ :=
        mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = 12 * ‖z - w‖ * (‖z‖ ^ 2 / (8 * h) * profile h z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (profile_weight hh z) (by positivity)

private def turn (z : Point) : Point := (z.2, -z.1)

private theorem turn_norm (z : Point) : ‖turn z‖ = ‖z‖ := by
  simp [turn, Prod.norm_def, max_comm]

private theorem turn_sub (z w : Point) : ‖turn z - turn w‖ = ‖z - w‖ := by
  rw [show turn z - turn w = turn (z - w) by ext <;> simp [turn]; ring, turn_norm]

private theorem velocityHeat_factor (h : ℝ) (z : Point) :
    velocityHeat h z = (8 * π * h ^ 2)⁻¹ • (profile h z • turn z) := by
  rw [velocityHeat, div_eq_inv_mul, mul_smul]
  rfl

private theorem pointwise_aux {h : ℝ} (hh : 0 < h) {z w : Point} (hs : sq z ≤ sq w) :
    ‖velocityHeat h z - velocityHeat h w‖ ≤
      (12 * ‖z - w‖ / (8 * π * h ^ 2)) * (majorant h z + majorant h w) := by
  have hw : 0 ≤ profile h w := (exp_pos _).le
  have hz : 0 ≤ profile h z - profile h w := sub_nonneg.mpr (profile_decreasing hh hs)
  have h₀ : ‖profile h z • turn z - profile h w • turn w‖ ≤
      12 * ‖z - w‖ * (majorant h z + majorant h w) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (profile h w • turn z) _).trans ?_
    rw [← sub_smul, ← smul_sub, norm_smul, norm_smul,
      Real.norm_of_nonneg hz, Real.norm_of_nonneg hw, turn_norm, turn_sub, mul_add]
    exact add_le_add (weighted_drop hh z w)
      ((mul_le_mul (profile_le_majorant hh w)
        (le_mul_of_one_le_left (norm_nonneg _) (by norm_num)) (norm_nonneg _)
        (exp_pos _).le).trans_eq (mul_comm _ _))
  rw [velocityHeat_factor, velocityHeat_factor, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (8 * π * h ^ 2)⁻¹)).trans_eq ?_
  ring

private theorem pointwise {h : ℝ} (hh : 0 < h) (z w : Point) :
    ‖velocityHeat h z - velocityHeat h w‖ ≤
      (12 * ‖z - w‖ / (8 * π * h ^ 2)) * (majorant h z + majorant h w) := by
  rcases le_total (sq z) (sq w) with hs | hs
  · exact pointwise_aux hh hs
  · rw [norm_sub_rev, norm_sub_rev z w, add_comm]
    exact pointwise_aux hh hs

private theorem majorant_mass {h : ℝ} (hh : 0 < h) :
    Integrable (majorant h) ∧ ∫ z, majorant h z = 8 * π * h := by
  let q : ℝ := 1 / (8 * h)
  have hq : 0 < q := by unfold q; positivity
  let A := fun x : ℝ => exp (-q * x ^ 2)
  have hi : Integrable A := integrable_exp_neg_mul_sq hq
  have he : majorant h = fun z : Point => A z.1 * A z.2 := by
    funext z
    unfold majorant A q sq
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  refine ⟨hi.mul_prod hi, ?_⟩
  rw [show (volume : Measure Point) = (volume : Measure ℝ).prod volume from rfl,
    integral_prod_mul A A]
  unfold A
  rw [integral_gaussian, Real.mul_self_sqrt (by positivity)]
  unfold q
  field_simp

/-- A translated heat velocity kernel varies in L¹ at rate at most `24/h`.
The two translated Gaussians are integrated separately. -/
theorem velocityHeat_shift_le {h : ℝ} (hh : 0 < h) (x y : Point) :
    (∫ z, ‖velocityHeat h (x - z) - velocityHeat h (y - z)‖) ≤ (24 / h) * ‖x - y‖ := by
  obtain ⟨hm, hm'⟩ := majorant_mass hh
  have hi := (velocityHeat_l1 hh).1
  rw [Measure.volume_eq_prod ℝ ℝ] at hm hm' hi ⊢
  have h₁ := ((hi.comp_sub_left x).sub (hi.comp_sub_left y)).norm
  have h₂ := ((hm.comp_sub_left x).add (hm.comp_sub_left y)).const_mul
    (12 * ‖x - y‖ / (8 * π * h ^ 2))
  simp only [Pi.sub_apply] at h₁
  simp only [Pi.add_apply] at h₂
  refine (integral_mono h₁ h₂ (fun z => ?_)).trans_eq ?_
  · simpa only [sub_sub_sub_cancel_right] using pointwise hh (x - z) (y - z)
  · rw [integral_const_mul, integral_add (hm.comp_sub_left x) (hm.comp_sub_left y),
      integral_sub_left_eq_self, integral_sub_left_eq_self, hm']
    field_simp
    ring

/-- Translation bound with a uniform numerical constant. -/
theorem velocityHeat_shift {h : ℝ} (hh : 0 < h) (x y : Point) :
    (∫ z, ‖velocityHeat h (x - z) - velocityHeat h (y - z)‖) ≤ (100 / h) * ‖x - y‖ :=
  (velocityHeat_shift_le hh x y).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) hh.le) (norm_nonneg _))

/-- Absolute integrability for each shifted difference, with no smallness
assumption on the shift. -/
theorem velocityHeat_shift_integrable {h : ℝ} (hh : 0 < h) (x y : Point) :
    Integrable (fun z => velocityHeat h (x - z) - velocityHeat h (y - z)) := by
  have hi := (velocityHeat_l1 hh).1
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  exact (hi.comp_sub_left x).sub (hi.comp_sub_left y)

/-- A bound suitable for integration across all positive heat times.
The estimate from the kernel mass avoids a nonintegrable time singularity
at zero for fixed spatial displacement. -/
theorem velocityHeat_shift_min {h : ℝ} (hh : 0 < h) (x y : Point) :
    (∫ z, ‖velocityHeat h (x - z) - velocityHeat h (y - z)‖) ≤
      min (4 / √h) (24 / h * ‖x - y‖) := by
  refine le_min ?_ (velocityHeat_shift_le hh x y)
  obtain ⟨hi, hm⟩ := velocityHeat_l1 hh
  have hd := (velocityHeat_shift_integrable hh x y).norm
  rw [Measure.volume_eq_prod ℝ ℝ] at hi hm hd ⊢
  have hsum : Integrable (fun z => ‖velocityHeat h (x - z)‖ + ‖velocityHeat h (y - z)‖)
      ((volume : Measure ℝ).prod volume) :=
    (hi.norm.comp_sub_left x).add (hi.norm.comp_sub_left y)
  refine (integral_mono hd hsum (fun z => norm_sub_le _ _)).trans ?_
  rw [integral_add (hi.norm.comp_sub_left x) (hi.norm.comp_sub_left y),
    integral_sub_left_eq_self (fun z => ‖velocityHeat h z‖),
    integral_sub_left_eq_self (fun z => ‖velocityHeat h z‖)]
  exact (add_le_add hm hm).trans_eq (by ring)

end LogEuler.Plane
