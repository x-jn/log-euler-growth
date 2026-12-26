/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Geometry
public import LogEuler.All.Marker
public import LogEuler.All.Window
public import LogEuler.Conservation

/-! A fixed observation horizon for each symbol, and one compactly supported
initial datum for every observation time in that horizon at a given scale. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace LogEuler.Plane

/-- The support square has area sixteen, independently of both dyadic levels. -/
theorem fine_mass {N J : ℕ} (hj : N ≤ J) : (∫ z, |finePlateau N J z|) ≤ 16 := by
  let D := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hz (z : Point) (hz : z ∉ D) : |finePlateau N J z| = 0 := by
    apply abs_eq_zero.mpr
    by_contra hn
    exact hz (fine_support N J hn)
  have hi : IntegrableOn (fun z => |finePlateau N J z|) D :=
    (fine_rapid N J).integrable.abs.integrableOn
  have hc : IntegrableOn (fun _ : Point => (1 : ℝ)) D := integrableOn_const hD.measure_ne_top
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (setIntegral_mono_on hi hc hD.measurableSet (fun z _ => fine_abs hj z)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - -2)]
  norm_num

open Fine

variable {m P : ℝ → ℝ}

/-- A speed bound on the whole slab carries the initial integral deficit into
the half square. Neither the time restriction nor the error depends on `J`. -/
theorem Fine.deficit_at {n J : ℕ} {T U t : ℝ} {θ : History} {u : ℝ → Point → Point}
    (h : Closed m (finePlateau (outer n) J) T θ u) (hm : SymbolBound m) (huq : Unique m)
    (hj : outer n ≤ J) (hU : 0 < U) (hs : ∀ s ∈ Icc 0 T, ∀ x, ‖u s x‖ ≤ U)
    (ht : t ∈ Icc 0 T) (hT : T ≤ 1 / (2 * U)) :
    (∫ z in Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2), 1 - θ t z) ≤ 1 / 2^(4*n+2) := by
  have hsmall : 1/2 + U * t ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2 * U)).mp (ht.2.trans hT)]
  refine (h.deficit_box_of_symbol hm huq hU.le hs (fine_odd _ _) (fine_abs hj) ht
    (by norm_num : (0 : ℝ) < 1/2) hsmall).trans ((fine_deficit hj).trans ?_)
  rw [outer, show 4*n+3 = 4*n+2+1 by omega, pow_succ]
  exact le_of_eq (by field_simp)

/-- The last choice of parameter is the fine level. The high-gradient cap,
the velocity modulus, and the ball on which strain is controlled are fixed
before choosing that level. The observation time is quantified afterwards. -/
theorem BlockRate.growth (hr : BlockRate m) (hm : SymbolBound m) (hs : Higher.Slowly m)
    (hl : Local m) (hc : Continues m) (he : LipEstimate m P) (hw : UniformStrain m)
    (hv : ∃ U : ℝ, 0 < U ∧ ∀ {f : Field} {u : Point → Point}, Velocity m f u →
      Rapid f → (∀ z, |f z| ≤ 1) → (∫ z, |f z|) ≤ 16 → ∀ x, ‖u x‖ ≤ U) :
    BlockGrowth m := by
  obtain ⟨c, hC, hrate⟩ := hr
  obtain ⟨U, hU, hspeed⟩ := hv
  obtain ⟨K, _, hlip⟩ := he
  let τ := 1 / (2 * U)
  have hτ : 0 < τ := by unfold τ; positivity
  refine ⟨c, τ, hC, hτ, ?_⟩
  filter_upwards [hrate, eventually_ge_atTop 1] with n hn hn'
  let d := c * (n : ℝ) * m (2^n)
  have hd : 0 < d := mul_pos (mul_pos hC (by positivity)) (hs.1 _ (by positivity))
  let B := base n * exp (d * τ)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (base_ge n) (one_le_exp (by positivity))
  let L := |K * 1 * P (1 + log B)|
  obtain ⟨R, hR, hwindow⟩ := hw B d hB hd
  obtain ⟨J, hj, hcore⟩ := fine_level (outer n) (L := 3*d) (T := τ) (half_pos hR)
  refine ⟨J, hj, fun T hT => ?_⟩
  have hb : base n * exp (d * T) ≤ B :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT.2 hd.le))
      (zero_le_one.trans (base_ge n))
  apply growth_of_bounded hl hc (fine_rapid _ _) hT.1 hb
  intro θ u h hgrad
  have ha (t : ℝ) (ht : t ∈ Icc 0 T) := (h.bound_iff ht zero_le_one).mpr (fine_abs hj)
  have hm₁ (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ z, |θ t z|) ≤ 16 :=
    (h.mass_of_symbol hm ht).trans_le (fine_mass hj)
  have hv' (t : ℝ) (ht : t ∈ Icc 0 T) :=
    hspeed (h.2.2.2.2.2 t ht).2.1 (h.rapid_at ht) (ha t ht) (hm₁ t ht)
  have hL (t : ℝ) (ht : t ∈ Icc 0 T) (x y : Point) : ‖u t x - u t y‖ ≤ L * ‖x - y‖ := by
    refine (hlip (h.2.2.2.2.2 t ht).2.1 (h.rapid_at ht) 1 B zero_lt_one hB
      (ha t ht) (by rw [one_mul]; exact hgrad t ht) x y).trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have hmark : base n * (1 / (2:ℝ)^J) ≤ finePlateau (outer n) J (1 / 2^J, 1 / 2^J) := by
    rw [← mul_div_assoc, mul_one]
    exact fine_marker hj
  have hstay : exp (3*d*T) * (1 / (2:ℝ)^J) < R :=
    (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT.2 (by positivity : 0 ≤ 3*d)))
      (by positivity : (0 : ℝ) ≤ 1 / 2^J)).trans_lt (hcore.trans_lt (half_lt_self hR))
  refine h.trace_growth_of_symbol hm hl.1 (fine_odd _ _) (by positivity)
    (zero_le_one.trans (base_ge n)) hmark (abs_nonneg _) hL hd hstay ?_ ?_
  · intro t ht
    obtain ⟨ho, hag, -⟩ := h.symmetry hl.1 (fine_odd _ _) (fine_agrees hj) ht
    exact hn (h.2.2.2.2.2 t ht).2.1 (h.rapid_at ht) ho hag (ha t ht) (hm₁ t ht)
      (Fine.deficit_at h hm hl.1 hj hU hv' ht hT.2)
  · exact fun t ht => hwindow (h.2.2.2.2.2 t ht).2.1 (h.rapid_at ht) (hgrad t ht)

end LogEuler.Plane
