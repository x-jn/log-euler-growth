/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Geometry

/-! Dyadic accumulation from a signed estimate near the origin and
a bounded kernel away from the origin. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Real Filter
namespace LogEuler.Plane
namespace BlockCells

variable {m : ℝ → ℝ} {f K : Field} {n j : ℕ} {Q B : ℝ}

/-- The signed near-field estimate contributes four times this constant
per square with at least half its reference content. -/
private def coeff : ℝ := 1 / (1024 * π)

private theorem coeff_pos : 0 < coeff := by unfold coeff; positivity

private def compensated (f K : Field) (B : ℝ) (z : Point) : ℝ :=
  f z * K z + B * |f z|

private def Near (m : ℝ → ℝ) (K : Field) (Q : ℝ) : Prop :=
  ∀ (z : Point) (a : ℝ), Q ≤ Higher.scale z → 0 ≤ z.1 * z.2 * a →
    z.1 * z.2 * a * (Higher.scale z) ^ 2 / (32 * π) * m (√(Higher.scale z)) ≤ a * K z

private theorem sign (hs : Higher.Slowly m) (hQ : 0 < Q) (hB : 0 ≤ B)
    (hfar : ∀ z, Higher.scale z < Q → |K z| ≤ B) (hnear : Near m K Q)
    (ha : agrees f) (z : Point) : 0 ≤ compensated f K B z := by
  unfold compensated
  rcases lt_or_ge (Higher.scale z) Q with hz | hz
  · have hneg := neg_le_abs (f z * K z)
    rw [abs_mul] at hneg
    linarith [mul_le_mul_of_nonneg_left (hfar z hz) (abs_nonneg (f z))]
  · have hpos := hs.1 _ (sqrt_pos.mpr (hQ.trans_le hz))
    refine add_nonneg (le_trans ?_ (hnear z (f z) hz (ha z))) (mul_nonneg hB (abs_nonneg _))
    exact mul_nonneg (div_nonneg (mul_nonneg (ha z) (sq_nonneg _)) (by positivity)) hpos.le

/-- The outer corner bounds the squared radius. Both coordinates are at
least the inner width, so no angular factor is lost near the axes. -/
private theorem geometry {z : Point} (hz : z ∈ square j) (hj : n ≤ j) :
    width j ^ 2 ≤ z.1 * z.2 ∧
    (2 ^ n : ℝ) ^ 2 ≤ 1 / (2 * width j ^ 2) ∧
    1 / (2 * width j ^ 2) ≤ Higher.scale z := by
  have hr := width_pos j
  have h₁ := hr.trans hz.1.1
  have h₂ := hr.trans hz.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_two]
    exact mul_le_mul hz.1.1.le hz.2.1.le hr.le h₁.le
  · calc
      (2 ^ n : ℝ) ^ 2 ≤ 2 * (2 ^ n : ℝ) ^ 2 := by linarith [sq_nonneg ((2 : ℝ) ^ n)]
      _ = 1 / (2 * width n ^ 2) := by
        rw [width, Nat.cast_ofNat, one_div_pow, pow_succ]
        field_simp
        ring
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (width_anti hj) 2) (by norm_num))
  · have hsq : 0 < sq z := by unfold sq; positivity
    have hx := pow_le_pow_left₀ h₁.le hz.1.2.le 2
    have hy := pow_le_pow_left₀ h₂.le hz.2.2.le 2
    change z.1 ^ 2 ≤ (2 * width j) ^ 2 at hx
    change z.2 ^ 2 ≤ (2 * width j) ^ 2 at hy
    rw [Higher.scale, div_le_div_iff₀ (by positivity) hsq]
    unfold sq
    linarith

private theorem lower_on_square (hs : Higher.Slowly m) (hB : 0 ≤ B)
    (hnear : Near m K Q) (hQn : Q ≤ (2 ^ n : ℝ) ^ 2) (ha : agrees f)
    (hj : n ≤ j) {z : Point} (hz : z ∈ square j) :
    (8 * coeff * m (2 ^ n) / width j ^ 2) * f z ≤ compensated f K B z := by
  obtain ⟨hxy, hlow, hscale⟩ := geometry hz hj
  have hq := hlow.trans hscale
  have hf := ha.square_nonneg hz
  have hw := width_pos j
  have hn : 0 < (2 : ℝ) ^ n := by positivity
  have hm := hs.1 _ hn
  have hm' := hs.2.1 _ _ hn (le_sqrt_of_sq_le hq)
  have hsc : 0 ≤ 1 / (2 * width j ^ 2) := by positivity
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hxy hf)
    (pow_le_pow_left₀ hsc hscale 2) (sq_nonneg _) (ha z)
  calc
    _ = width j ^ 2 * f z * (1 / (2 * width j ^ 2)) ^ 2 / (32 * π) * m (2 ^ n) := by
      unfold coeff
      field_simp
      ring
    _ ≤ z.1 * z.2 * f z * (Higher.scale z) ^ 2 / (32 * π) * m (√(Higher.scale z)) :=
      mul_le_mul (div_le_div_of_nonneg_right hmul (by positivity)) hm' hm.le
        (div_nonneg (mul_nonneg (ha z) (sq_nonneg _)) (by positivity))
    _ ≤ f z * K z := hnear z (f z) (hQn.trans hq) (ha z)
    _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hB (abs_nonneg _))

private theorem layer (hs : Higher.Slowly m) (hB : 0 ≤ B)
    (hnear : Near m K Q) (hQn : Q ≤ (2 ^ n : ℝ) ^ 2) (hf : Rapid f) (ha : agrees f)
    (hi : Integrable (compensated f K B)) (hj : n ≤ j) (hc : 1 / 2 ≤ content f j) :
    4 * coeff * m (2 ^ n) ≤ ∫ z in square j, compensated f K B z := by
  have hm := hs.1 ((2 : ℝ) ^ n) (by positivity)
  have hw := width_pos j
  calc
    _ = (8 * coeff * m (2 ^ n)) * (1 / 2) := by ring
    _ ≤ (8 * coeff * m (2 ^ n)) * content f j :=
      mul_le_mul_of_nonneg_left hc (by have := coeff_pos; positivity)
    _ = ∫ z in square j, (8 * coeff * m (2 ^ n) / width j ^ 2) * f z := by
      rw [integral_const_mul, content]
      ring
    _ ≤ _ := setIntegral_mono_on (hf.integrable.const_mul _).integrableOn hi.integrableOn
      (box_meas _ _) (fun _ hz => lower_on_square hs hB hnear hQn ha hj hz)

private theorem disjoint (n : ℕ) :
    Pairwise fun i k : ℕ => Disjoint (square (n + i)) (square (n + k)) := by
  intro i k h
  apply Set.disjoint_left.mpr
  intro z hi hk
  rcases lt_or_gt_of_ne h with h | h
  · exact (hi.1.1.trans hk.1.2).not_ge (width_gap (show n + i < n + k by omega))
  · exact (hk.1.1.trans hi.1.2).not_ge (width_gap (show n + k < n + i by omega))

/-- Sum over a disjoint block of exactly n squares. Compensation is
integrated once on the entire plane. -/
theorem integral_lower (hs : Higher.Slowly m) (hQ : 0 < Q) (hB : 0 ≤ B)
    (hfar : ∀ z, Higher.scale z < Q → |K z| ≤ B)
    (hnear : ∀ (z : Point) (a : ℝ), Q ≤ Higher.scale z → 0 ≤ z.1 * z.2 * a →
      z.1 * z.2 * a * (Higher.scale z) ^ 2 / (32 * π) * m (√(Higher.scale z)) ≤ a * K z)
    (hn : 1 ≤ n) (hQn : Q ≤ (2 ^ n : ℝ) ^ 2)
    (hf : Rapid f) (ha : agrees f) (hb : ∀ z, f z ≤ 1)
    (hi : Integrable (fun z => f z * K z))
    (hd : (∫ z in Icc (0 : ℝ) (1/2) ×ˢ Icc (0 : ℝ) (1/2), 1 - f z) ≤ 1 / 2 ^ (4 * n + 1)) :
    (n : ℝ) * m (2 ^ n) / (256 * π) ≤ (∫ z, f z * K z) + B * ∫ z, |f z| := by
  have hint : Integrable (compensated f K B) := hi.add (hf.integrable.abs.const_mul B)
  have hsum := sum_integrals_le n (F := compensated f K B) (U := univ)
    (V := fun i => square (n + i)) (fun _ => box_meas _ _) (disjoint n)
    (fun _ _ => subset_univ _) hint.integrableOn (ae_of_all _ (sign hs hQ hB hfar hnear ha))
  rw [setIntegral_univ] at hsum
  calc
    _ = ∑ _i ∈ Finset.range n, 4 * coeff * m (2 ^ n) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      unfold coeff
      ring
    _ ≤ ∑ i ∈ Finset.range n, ∫ z in square (n + i), compensated f K B z := by
      refine Finset.sum_le_sum fun i hi' => ?_
      have hlt := Finset.mem_range.mp hi'
      have hc := content_of_deficit (n := n) (j := n + i) hf.1.continuous
        hb (by omega) (by omega) hd
      exact layer hs hB hnear hQn hf ha hint (by omega) hc
    _ ≤ ∫ z, compensated f K B z := hsum
    _ = _ := by
      unfold compensated
      rw [integral_add hi (hf.integrable.abs.const_mul B), integral_const_mul]

/-- The discarded region costs at most sixteen times the far-field
bound, independently of the datum and the block index. -/
private theorem large_indices (hs : Higher.Slowly m) (hQ : 0 < Q) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ Q ≤ (2 ^ n : ℝ) ^ 2 ∧
      B * 16 ≤ 2 * coeff * (n : ℝ) * m (2 ^ n) := by
  have hm := hs.1 1 zero_lt_one
  have hc := coeff_pos
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [eventually_ge_atTop 1, hp.eventually (eventually_ge_atTop (√Q)),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (B * 16 / (2 * coeff * m 1)))] with n hn hq hb
  refine ⟨hn, ?_, ?_⟩
  · have he := pow_le_pow_left₀ (sqrt_nonneg Q) hq 2
    rw [sq_sqrt hQ.le] at he
    exact he
  · have hbase := (div_le_iff₀ (by positivity)).mp hb
    have hmono := hs.2.1 _ _ zero_lt_one
      (show (1 : ℝ) ≤ 2 ^ n from one_le_pow₀ (by norm_num))
    exact hbase.trans ((show (n : ℝ) * (2 * coeff * m 1) = 2 * coeff * (n : ℝ) * m 1 by
      ring).trans_le (mul_le_mul_of_nonneg_left hmono (by positivity)))

end BlockCells

/-- A local signed lower estimate and a bounded far field give the
uniform block compression rate. The kernel need not have a fixed sign
outside the small scales. -/
theorem blockRate_of_kernel {m : ℝ → ℝ} {K : Field} (hs : Higher.Slowly m)
    {Q B : ℝ} (hQ : 0 < Q) (hB : 0 ≤ B)
    (hfar : ∀ z, Higher.scale z < Q → |K z| ≤ B)
    (hnear : ∀ (z : Point) (a : ℝ), Q ≤ Higher.scale z → 0 ≤ z.1 * z.2 * a →
      z.1 * z.2 * a * (Higher.scale z) ^ 2 / (32 * π) * m (√(Higher.scale z)) ≤ a * K z)
    (hid : ∀ {f : Field} {u : Point → Point}, Velocity m f u → Rapid f → OddOdd f →
      Integrable (fun z => f z * K z) ∧ -(fderiv ℝ u 0 (1, 0)).1 = ∫ z, f z * K z) :
    BlockRate m := by
  refine ⟨BlockCells.coeff, BlockCells.coeff_pos, ?_⟩
  filter_upwards [BlockCells.large_indices hs hQ B] with n hn
  intro f u hv hf ho ha hb hmass hd
  obtain ⟨hi, he⟩ := hid hv hf ho
  have hd' : (∫ z in Icc (0 : ℝ) (1/2) ×ˢ Icc (0 : ℝ) (1/2), 1 - f z) ≤
      1 / 2 ^ (4 * n + 1) :=
    hd.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  have hsum := BlockCells.integral_lower hs hQ hB hfar hnear hn.1 hn.2.1 hf ha
    (fun z => (abs_le.mp (hb z)).2) hi hd'
  have hl : 4 * BlockCells.coeff * (n : ℝ) * m (2 ^ n) ≤
      (∫ z, f z * K z) + B * ∫ z, |f z| := by
    convert hsum using 1
    unfold BlockCells.coeff
    ring
  have hcost := (mul_le_mul_of_nonneg_left hmass hB).trans hn.2.2
  rw [he]
  linarith

end LogEuler.Plane
