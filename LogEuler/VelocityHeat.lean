/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Gaussian

@[expose] public section
noncomputable section
open Real MeasureTheory Filter
namespace LogEuler.Plane

/-- Rotated gradient of the planar heat kernel for the convention
`J(x,y) = (-y,x)`. The heat parameter is positive in all integral formulas. -/
def velocityHeat (h : ℝ) (z : Point) : Point :=
  (exp (-sq z / (((4:ℕ):ℝ) * h)) / (((8:ℕ):ℝ) * π * h ^ 2)) • (z.2, -z.1)

private theorem heat_factorization (h : ℝ) (k : Point) :
    heatMultiplier h k = exp (-h * k.1 ^ 2) * exp (-h * k.2 ^ 2) := by
  rw [heatMultiplier, sq, mul_add, exp_add]

/-- The first velocity multiplier has finite absolute integral at positive heat time. -/
theorem heat_freq_first_integrable {h : ℝ} (hh : 0 < h) :
    Integrable (fun k : Point => k.2 * heatMultiplier h k) := by
  refine ((integrable_exp_neg_mul_sq hh).mul_prod (integrable_mul_exp_neg_mul_sq hh)).congr ?_
  filter_upwards with k
  rw [heat_factorization]
  ring

/-- The second velocity multiplier has finite absolute integral at positive heat time. -/
theorem heat_freq_second_integrable {h : ℝ} (hh : 0 < h) :
    Integrable (fun k : Point => -k.1 * heatMultiplier h k) := by
  refine ((integrable_mul_exp_neg_mul_sq hh).neg.mul_prod (integrable_exp_neg_mul_sq hh)).congr ?_
  filter_upwards with k
  simp only [heat_factorization, Pi.neg_apply]
  ring

/-- Inverting the first component of the rotated heat gradient. -/
theorem velocityHeat_first {h : ℝ} (hh : 0 < h) (z : Point) :
    ((2 * π) ^ 2)⁻¹ * (∫ k : Point, k.2 * heatMultiplier h k * sin (dot k z)) =
      (velocityHeat h z).1 := by
  let S := fun x : ℝ => exp (-h * x ^ 2) * sin (x * z.1)
  let C := fun x : ℝ => exp (-h * x ^ 2) * cos (x * z.1)
  let XS := fun y : ℝ => y * exp (-h * y ^ 2) * sin (y * z.2)
  let XC := fun y : ℝ => y * exp (-h * y ^ 2) * cos (y * z.2)
  have hS : Integrable S :=
    (integrable_exp_neg_mul_sq hh).mul_bdd (g := fun x => sin (x * z.1)) (c := 1)
      (by fun_prop) (ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs] using abs_sin_le_one (x * z.1))
  have hC : Integrable C :=
    (integrable_exp_neg_mul_sq hh).mul_bdd (g := fun x => cos (x * z.1)) (c := 1)
      (by fun_prop) (ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs] using abs_cos_le_one (x * z.1))
  have hXS : Integrable XS :=
    (integrable_mul_exp_neg_mul_sq hh).mul_bdd (g := fun y => sin (y * z.2)) (c := 1)
      (by fun_prop) (ae_of_all _ fun y => by
        simpa only [Real.norm_eq_abs] using abs_sin_le_one (y * z.2))
  have hXC : Integrable XC := (gaussian_x_cos hh z.2).1
  have hsplit (k : Point) :
      k.2 * heatMultiplier h k * sin (dot k z) =
        S k.1 * XC k.2 + C k.1 * XS k.2 := by
    rw [heat_factorization, dot, sin_add]
    dsimp [S, XC, C, XS]
    ring
  simp_rw [hsplit]
  rw [show (volume : Measure Point) = (volume : Measure ℝ).prod volume from rfl,
    integral_add (hS.mul_prod hXC) (hC.mul_prod hXS),
    integral_prod_mul S XC, integral_prod_mul C XS]
  dsimp [S, XC, C, XS, velocityHeat]
  rw [(gaussian_x_cos hh z.2).2, mul_zero, zero_add, gaussian_cos hh, gaussian_x_sin hh, sq,
      show -(z.1 ^ 2 + z.2 ^ 2) / (4 * h) =
        -z.1 ^ 2 / (4 * h) + -z.2 ^ 2 / (4 * h) by ring, exp_add]
  have hsq := Real.sq_sqrt (show 0 ≤ π / h by positivity)
  field_simp
  ring_nf at hsq ⊢
  rw [hsq]
  field_simp

/-- Interchanging the axes gives the second component with the opposite sign. -/
theorem velocityHeat_second {h : ℝ} (hh : 0 < h) (z : Point) :
    ((2 * π) ^ 2)⁻¹ * (∫ k : Point, -k.1 * heatMultiplier h k * sin (dot k z)) =
      (velocityHeat h z).2 := by
  have hswap (k : Point) : sq k.swap = sq k := by simp [sq, add_comm]
  have hf := velocityHeat_first hh z.swap
  rw [show (volume : Measure Point) = (volume : Measure ℝ).prod volume from rfl,
    ← integral_prod_swap] at hf
  have hs (k : Point) : dot k.swap z.swap = dot k z := by simp [dot, add_comm]
  have he (k : Point) : heatMultiplier h k.swap = heatMultiplier h k := by
    rw [heatMultiplier, hswap, heatMultiplier]
  simp only [hs, he, Prod.snd_swap, velocityHeat, hswap, Prod.smul_fst, smul_eq_mul] at hf
  simp only [neg_mul, integral_neg, mul_neg, velocityHeat, Prod.smul_snd, smul_eq_mul]
  exact congrArg Neg.neg hf

private theorem gaussian_abs_moment {q : ℝ} (hq : 0 < q) :
    (∫ x : ℝ, |x * exp (-q * x ^ 2)|) = q⁻¹ := by
  have hpos : (∫ x : ℝ in Set.Ioi 0, x * exp (-q * x ^ 2)) = (2 * q)⁻¹ := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    push_cast
    exact integral_mul_cexp_neg_mul_sq (b := q) hq
  have ha : (∫ x : ℝ in Set.Ioi 0, |x * exp (-q * x ^ 2)|) = (2 * q)⁻¹ := by
    refine Eq.trans ?_ hpos
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact abs_of_nonneg (mul_nonneg (Set.mem_Ioi.mp hx).le (exp_pos _).le)
  have hr := integral_comp_neg_Ioi 0 (fun x => |x * exp (-q * x ^ 2)|)
  simp only [neg_zero, neg_sq, neg_mul, abs_neg] at hr
  rw [← integral_add_compl (s := Set.Ioi 0) measurableSet_Ioi
    (integrable_mul_exp_neg_mul_sq hq).abs, Set.compl_Ioi]
  simp only [neg_mul] at ha ⊢
  rw [← hr, ha]
  ring

/-- The scalar bound left after integrating the sum of the two absolute components. -/
private theorem velocityHeat_size {h : ℝ} (hh : 0 < h) :
    let q := 1 / (4 * h)
    (√(π / q) * q⁻¹ + q⁻¹ * √(π / q)) / (8 * π * h ^ 2) ≤ 2 / √h := by
  dsimp
  have hπ : 1 ≤ π := by linarith [two_le_pi]
  have hπ' : √π ≤ π := (sqrt_le_left pi_pos.le).mpr (by nlinarith)
  have hhs := Real.sq_sqrt hh.le
  rw [show π / (1 / (4 * h)) = 4 * (π * h) by field_simp,
      sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_mul pi_pos.le]
  rw [show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
  field_simp
  rw [hhs]
  linarith only [mul_le_mul_of_nonneg_right hπ' hh.le]

/-- The velocity heat kernel belongs to L¹. Its norm is bounded by an
integrable power of the heat time at zero. -/
theorem velocityHeat_l1 {h : ℝ} (hh : 0 < h) :
    Integrable (velocityHeat h) ∧ (∫ z, ‖velocityHeat h z‖) ≤ 2 / √h := by
  let q := 1 / (4 * h)
  let A := fun x : ℝ => exp (-q * x ^ 2)
  let B := fun x : ℝ => |x * exp (-q * x ^ 2)|
  let major := fun z : Point => (A z.1 * B z.2 + B z.1 * A z.2) / (8 * π * h ^ 2)
  have hq : 0 < q := by unfold q; positivity
  have hA : Integrable A := integrable_exp_neg_mul_sq hq
  have hB : Integrable B := (integrable_mul_exp_neg_mul_sq hq).abs
  have hm : Integrable major :=
    ((hA.mul_prod hB).add (hB.mul_prod hA)).div_const _
  have hb (z : Point) : ‖velocityHeat h z‖ ≤ major z := by
    have he : exp (-sq z / (4 * h)) = A z.1 * A z.2 := by
      rw [sq, show -(z.1 ^ 2 + z.2 ^ 2) / (4 * h) =
        -q * z.1 ^ 2 + -q * z.2 ^ 2 by unfold q; ring, exp_add]
    have hA0 (x : ℝ) : 0 ≤ A x := (exp_pos _).le
    have hBA (x : ℝ) : B x = |x| * A x := by
      rw [show B x = |x * A x| from rfl, abs_mul, abs_of_nonneg (hA0 x)]
    simp only [velocityHeat, Nat.cast_ofNat]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he, Prod.norm_def]
    simp only [norm_neg, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (abs_nonneg z.1))
      (le_add_of_nonneg_left (abs_nonneg z.2))) (by
        exact div_nonneg (mul_nonneg (hA0 _) (hA0 _)) (by positivity))).trans_eq ?_
    dsimp only [major]
    rw [hBA, hBA]
    ring
  have hv := hm.mono' (f := velocityHeat h) (by unfold velocityHeat sq; fun_prop)
    (ae_of_all _ hb)
  refine ⟨hv, (integral_mono hv.norm hm hb).trans ?_⟩
  dsimp only [major]
  rw [integral_div, show (volume : Measure Point) = (volume : Measure ℝ).prod volume from rfl,
    integral_add (hA.mul_prod hB) (hB.mul_prod hA),
    integral_prod_mul A B, integral_prod_mul B A]
  dsimp only [A, B]
  rw [integral_gaussian, gaussian_abs_moment hq]
  exact velocityHeat_size hh

end LogEuler.Plane
