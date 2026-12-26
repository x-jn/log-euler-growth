/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.AxisGrowth
public import LogEuler.Supply

/-!
# Two dyadic scales in a single smooth datum

The coarse plateau carries the unit square up to a thin pair of strips.
Weighting a finer plateau by the ratio of the two scales keeps the initial
derivative bound uniform in its level and puts a marker near the axes.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace LogEuler.Plane

def finePlateau (N J : ℕ) : Field := fun z =>
  let b := ((2 : ℕ) : ℝ)^N / ((2 : ℕ) : ℝ)^J
  (1-b) * plateauField N z + b * plateauField J z

variable {N J : ℕ}

private theorem fine_weight (h : N ≤ J) : (2:ℝ)^N / 2^J ≤ 1 := by
  rw [div_le_iff₀ (by positivity), one_mul]
  exact pow_le_pow_right₀ (by norm_num) h

theorem fine_support (N J : ℕ) :
    Function.support (finePlateau N J) ⊆ Icc (-2) 2 ×ˢ Icc (-2) 2 := by
  intro z hz
  by_contra he
  have hn : plateauField N z = 0 := by
    by_contra hn
    exact he (plateau_support N hn)
  have hj : plateauField J z = 0 := by
    by_contra hj
    exact he (plateau_support J hj)
  exact hz (by simp [finePlateau, hn, hj])

theorem fine_compact (N J : ℕ) : HasCompactSupport (finePlateau N J) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
    (fine_support N J)

theorem fine_rapid (N J : ℕ) : Rapid (finePlateau N J) := by
  refine rapid_of_smooth_compact ?_ (fine_compact N J)
  let b : ℝ := (2:ℝ)^N / 2^J
  have hc (c : ℝ) : ContDiff ℝ ∞ (fun _ : Point => c) := contDiff_const
  exact ((hc (1-b)).mul (plateau_smooth N)).add ((hc b).mul (plateau_smooth J))

theorem fine_odd (N J : ℕ) : OddOdd (finePlateau N J) := by
  intro x y
  constructor
  · simp only [finePlateau, (plateau_odd N x y).1, (plateau_odd J x y).1]
    ring
  · simp only [finePlateau, (plateau_odd N x y).2, (plateau_odd J x y).2]
    ring

theorem fine_agrees (h : N ≤ J) : agrees (finePlateau N J) := by
  intro z
  have hb := sub_nonneg.mpr (fine_weight h)
  have hp : 0 ≤ (2:ℝ)^N / 2^J := by positivity
  dsimp only [finePlateau]
  rw [mul_add, mul_left_comm (z.1 * z.2), mul_left_comm (z.1 * z.2)]
  exact add_nonneg (mul_nonneg hb (plateau_agrees N z)) (mul_nonneg hp (plateau_agrees J z))

theorem fine_abs (h : N ≤ J) (z : Point) : |finePlateau N J z| ≤ 1 := by
  have hb := sub_nonneg.mpr (fine_weight h)
  have hp : 0 ≤ (2:ℝ)^N / 2^J := by positivity
  dsimp only [finePlateau]
  refine (abs_add_le _ _).trans ?_
  rw [Nat.cast_ofNat, abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg hp]
  exact (add_le_add (mul_le_mul_of_nonneg_left (plateau_abs N z) hb)
    (mul_le_mul_of_nonneg_left (plateau_abs J z) hp)).trans_eq (by ring)

theorem fine_one (N J : ℕ) : finePlateau N J (1,1) = 1 := by
  simp only [finePlateau, plateau_one]
  ring

/-- A marker at scale 2⁻ᴶ has amplitude at least 2ᴺ / 2ᴶ. -/
theorem fine_marker (h : N ≤ J) :
    (2:ℝ)^N / 2^J ≤ finePlateau N J (1 / 2^J, 1 / 2^J) := by
  have h0 : 0 ≤ plateauField N (1 / 2^J, 1 / 2^J) :=
    nonneg_of_mul_nonneg_right (plateau_agrees N _) (by dsimp; positivity)
  dsimp only [finePlateau]
  rw [plateau_marker, mul_one]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (fine_weight h)) h0)

theorem fine_slope_lower (h : N ≤ J) : (2:ℝ)^N ≤ slope (finePlateau N J) := by
  have hs := (fine_odd N J).marker_slope (fine_rapid N J) (1 / 2^J, 1 / 2^J)
  dsimp only at hs
  rw [abs_of_pos (by positivity : (0:ℝ) < 1 / 2^J), ← mul_div_assoc, mul_one] at hs
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^J)).mp
    ((fine_marker h).trans ((le_abs_self _).trans hs))

/-- The fine scale contributes at most one more copy of the coarse gradient bound. -/
theorem fine_slope_upper :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N J : ℕ, N ≤ J → slope (finePlateau N J) ≤ C * 2^N := by
  obtain ⟨C,hC,hgrad⟩ := plateau_gradient_upper
  refine ⟨2 * C + 1, by linarith, fun N J h => slope_le fun z => ?_⟩
  let b : ℝ := (2:ℝ)^N / 2^J
  have hp : 0 ≤ b := by unfold b; positivity
  have hb : 0 ≤ 1-b := sub_nonneg.mpr (fine_weight h)
  have hd := (((plateau_smooth N).differentiable (by simp) z).hasFDerivAt.const_mul (1-b)).add
    (((plateau_smooth J).differentiable (by simp) z).hasFDerivAt.const_mul b)
  have he : fderiv ℝ (finePlateau N J) z =
      (1-b) • fderiv ℝ (plateauField N) z + b • fderiv ℝ (plateauField J) z := hd.fderiv
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hb]
  have he' : b * (C * (2:ℝ)^J) = C * (2:ℝ)^N := by
    unfold b
    field_simp
  refine (add_le_add (mul_le_mul_of_nonneg_left (hgrad N z) hb)
    (mul_le_mul_of_nonneg_left (hgrad J z) hp)).trans ?_
  rw [he']
  nlinarith [show 0 < (2:ℝ)^N by positivity, show 0 ≤ b * (C * (2:ℝ)^N) by positivity]

/-- Both components agree on the whole closed coarse square. -/
theorem fine_rectangle (h : N ≤ J) {z : Point}
    (hz : z ∈ Icc ((1/2:ℝ)^N) 1 ×ˢ Icc ((1/2:ℝ)^N) 1) :
    finePlateau N J z = 1 := by
  have hl : (1/2:ℝ)^J ≤ (1/2:ℝ)^N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  simp only [finePlateau, plateauField, oddProfile_plateau hz.1.1 hz.1.2,
    oddProfile_plateau hz.2.1 hz.2.2, oddProfile_plateau (hl.trans hz.1.1) hz.1.2,
    oddProfile_plateau (hl.trans hz.2.1) hz.2.2]
  ring

private theorem square_integral_one {a : ℝ} (ha : a ≤ 1) :
    (∫ _z in Icc a 1 ×ˢ Icc a 1, (1 : ℝ)) = (1-a)^2 := by
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha), pow_two]

/-- The missing mass in the unit square is at most the area of the two
strips adjacent to the axes, independently of the fine level. -/
theorem fine_deficit_area (h : N ≤ J) :
    (∫ z in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, (1 - finePlateau N J z)) ≤
      1 - (1 - (1/2:ℝ)^N)^2 := by
  let a : ℝ := (1/2:ℝ)^N
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let D := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  let A := Icc a 1 ×ˢ Icc a 1
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hi : IntegrableOn (finePlateau N J) D :=
    (fine_rapid N J).integrable.integrableOn
  have hc : IntegrableOn (fun _ : Point => (1:ℝ)) D :=
    integrableOn_const hD.measure_ne_top
  have hsub : A ⊆ D :=
    fun _ hz => ⟨(Icc_subset_Icc ha le_rfl) hz.1, (Icc_subset_Icc ha le_rfl) hz.2⟩
  have hpos : 0 ≤ᵐ[volume.restrict D] finePlateau N J := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    change 0 ≤ finePlateau N J z
    rcases (mul_nonneg hz.1.1 hz.2.1).eq_or_lt with he | ht
    · exact ((fine_odd N J).vanish he.symm).ge
    · exact nonneg_of_mul_nonneg_right (fine_agrees h z) ht
  have hl : (1-a)^2 ≤ ∫ z in D, finePlateau N J z := by
    have hb := setIntegral_mono_set hi hpos
      (show A ≤ᵐ[volume] D from ae_of_all _ fun _ hz => hsub hz)
    have he : EqOn (finePlateau N J) (fun _ => (1:ℝ)) A :=
      fun _ hz => fine_rectangle h hz
    rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) he,
      square_integral_one ha'] at hb
    exact hb
  rw [integral_sub hc hi, square_integral_one zero_le_one]
  rw [sub_zero, one_pow]
  exact sub_le_sub_left hl _

theorem fine_deficit (h : N ≤ J) :
    (∫ z in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, (1 - finePlateau N J z)) ≤ 2 / 2^N := by
  refine (fine_deficit_area h).trans ?_
  rw [show (2:ℝ) / 2^N = 2 * (1/2:ℝ)^N by rw [div_pow, one_pow, ← mul_div_assoc, mul_one]]
  nlinarith [sq_nonneg ((1/2:ℝ)^N)]

/-- A single constant works for arbitrary separation between the levels. -/
theorem fine_data :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N J : ℕ, N ≤ J →
      let f := finePlateau N J
      Rapid f ∧ HasCompactSupport f ∧
        Function.support f ⊆ Icc (-2) 2 ×ˢ Icc (-2) 2 ∧ OddOdd f ∧ agrees f ∧
        (∀ z, |f z| ≤ 1) ∧ f (1,1) = 1 ∧ (2:ℝ)^N ≤ slope f ∧ slope f ≤ C * 2^N ∧
        (2:ℝ)^N / 2^J ≤ f (1 / 2^J, 1 / 2^J) ∧
        (∫ z in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, (1 - f z)) ≤ 2 / 2^N := by
  obtain ⟨C,hC,hbound⟩ := fine_slope_upper
  exact ⟨C,hC,fun N J h =>
    ⟨fine_rapid N J, fine_compact N J, fine_support N J, fine_odd N J, fine_agrees h,
      fine_abs h, fine_one N J, fine_slope_lower h, hbound N J h, fine_marker h, fine_deficit h⟩⟩

end LogEuler.Plane
