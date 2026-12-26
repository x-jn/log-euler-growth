/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Stability.Core

/-! Persistence of horizontal compression on the whole smooth slab of a
reference plateau. The reference scale is fixed before taking the marker
scale to zero. -/
@[expose] public section
noncomputable section
open Set Real MeasureTheory Filter
namespace LogEuler.Plane

variable {m P : ℝ → ℝ}

/-- The amplitude of the correction tends uniformly to zero. No convergence
of the gradients is used. -/
theorem fine_uniform_approximation (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ z, |finePlateau N J z - plateauField N z| ≤ δ := by
  have he := fine_levels (L := 0) (T := 0)
    (by positivity : 0 < δ / (2 * (2:ℝ)^N))
  filter_upwards [he] with J hJ
  rw [zero_mul, exp_zero, one_mul] at hJ
  intro z
  have hdiff : finePlateau N J z - plateauField N z =
      ((2:ℝ)^N / 2^J) * (plateauField J z - plateauField N z) := by
    unfold finePlateau
    ring
  have hb : |plateauField J z - plateauField N z| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (plateau_abs J z) (plateau_abs N z)).trans_eq (by norm_num))
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^N / 2^J)]
  calc
    _ ≤ (2:ℝ)^N / 2^J * 2 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 1 / 2^J * (2 * 2^N) := by ring
    _ ≤ _ := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * 2^N)).mp hJ

/-- A common slope bound for all sufficiently fine perturbations of a fixed
smooth reference solution, including both time endpoints. -/
theorem StableSlab.fine_uniform (hst : StableSlab m) {N : ℕ} {T ε : ℝ}
    {θ : History} {u : ℝ → Point → Point}
    (h : Closed m (plateauField N) T θ u) (hε : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ J : ℕ in atTop, ∃ η v, Closed m (finePlateau N J) T η v ∧
      ∀ t ∈ Icc 0 T, slope (η t) ≤ D ∧ (∀ x, |η t x - θ t x| ≤ ε) ∧
        ∀ x y, ‖(v t x - u t x) - (v t y - u t y)‖ ≤ ε * ‖x - y‖ := by
  have hf : UnitDatum (plateauField N) :=
    ⟨plateau_rapid N, plateau_compact N, plateau_support N, plateau_odd N,
      plateau_agrees N, plateau_abs N, plateau_one N⟩
  obtain ⟨C, hC, hbound⟩ := fine_slope_upper
  have hK : 1 ≤ C * (2:ℝ)^N :=
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))
  obtain ⟨δ, D, hδ, hD, hab⟩ := hst hf h _ ε hK hε
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop N, fine_uniform_approximation N hδ] with J hj hclose
  have hg : UnitDatum (finePlateau N J) :=
    ⟨fine_rapid N J, fine_compact N J, fine_support N J, fine_odd N J,
      fine_agrees hj, fine_abs hj, fine_one N J⟩
  exact hab _ hg (hbound N J hj) hclose

/-- One particle remains in the strain ball for the full slab. The same
particle gives the bound simultaneously at all observation times. -/
theorem Closed.trace_persistence_of_symbol {f : Field} {T L d R b M : ℝ}
    {θ : History} {u : ℝ → Point → Point} (h : Closed m f T θ u)
    (hm : SymbolBound m) (huniq : Unique m) (ho : OddOdd f)
    (hb : 0 < b) (hM : 0 ≤ M) (hi : M * b ≤ |f (b,b)|) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x - y‖)
    (he : exp (L * T) * b ≤ R)
    (hc : ∀ t ∈ Icc 0 T, 2 * d ≤ -(fderiv ℝ (u t) 0 (1, 0)).1)
    (hw : ∀ t ∈ Icc 0 T, ∀ x : Point, ‖x‖ ≤ R →
      |-(fderiv ℝ (u t) x (1, 0)).1 - (-(fderiv ℝ (u t) 0 (1, 0)).1)| ≤ d) :
    ∀ t ∈ Icc 0 T, M * exp (d * t) ≤ slope (θ t) := by
  obtain ⟨X, hx, hx0⟩ := h.path hL hu (t := 0) ⟨le_rfl, h.1.le⟩ (b, b)
  have hstay (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖X s‖ ≤ R ∧ 0 < (X s).1 ∧ 0 < (X s).2 := by
    obtain ⟨h₁, h₂, hf, hg, -⟩ := h.axis_distortion_of_unique huniq ho hL hu hx hs
    simp only [hx0, abs_of_pos hb] at h₁ h₂ hf hg
    have hle : exp (L * s) * b ≤ R :=
      (mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL)) hb.le).trans he
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨max_le (hf.trans hle) (hg.trans hle), h₁.mp hb, h₂.mp hb⟩
  have hrate (s : ℝ) (hs : s ∈ Ioo 0 T) : (u s (X s)).1 + d * (X s).1 ≤ 0 := by
    have hs' := Ioo_subset_Icc_self hs
    obtain ⟨hr, hp, hq⟩ := hstay s hs'
    refine (h.axis_product_rate_of_symbol hm huniq ho hs' hr hp hq (d := d) (B := 2*d) ?_ ?_).1
    · intro z hz
      linarith only [hc s hs', (abs_le.mp (hw s hs' z hz)).1]
    · intro z hz w hw'
      linarith only [(abs_le.mp (hw s hs' z hz)).1, (abs_le.mp (hw s hs' w hw')).2]
  intro t ht
  have hcomp := axis_weighted_comparison hx.1.fst hx.first_derivative hrate ht
  rw [hx0] at hcomp
  have hp := (hstay t ht).2.1
  have hs := (h.parity huniq ho ht).1.marker_slope (h.rapid_at ht) (X t)
  rw [h.conserved hx ht, hx0, abs_of_pos hp] at hs
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hcomp hM).trans (hi.trans hs)

open Fine

/-- The uniform comparison theorem fixes a gradient cap before the marker
level is chosen. This gives a common strain radius and a common Lipschitz
constant for all sufficiently fine markers on the reference interval. -/
theorem BlockRate.persistence (hr : BlockRate m) (hm : SymbolBound m) (hs : Higher.Slowly m)
    (hl : Local m) (hst : StableSlab m) (he : LipEstimate m P) (hw : UniformStrain m)
    (hv : ∃ U : ℝ, 0 < U ∧ ∀ {f : Field} {u : Point → Point}, Velocity m f u →
      Rapid f → (∀ z, |f z| ≤ 1) → (∫ z, |f z|) ≤ 16 → ∀ x, ‖u x‖ ≤ U) :
    BlockPersistence m := by
  obtain ⟨c, hC, hrate⟩ := hr
  obtain ⟨U, hU, hspeed⟩ := hv
  obtain ⟨K, _, hlip⟩ := he
  let τ := 1 / (2 * U)
  have hτ : 0 < τ := by unfold τ; positivity
  refine ⟨c, τ, hC, hτ, ?_⟩
  filter_upwards [hrate, eventually_ge_atTop 1] with n hn hn'
  let d := c * (n : ℝ) * m (2^n)
  have hd : 0 < d := mul_pos (mul_pos hC (by positivity)) (hs.1 _ (by positivity))
  rintro T hT ⟨θ, u, h⟩
  obtain ⟨D, hD, hfine⟩ := hst.fine_uniform h zero_lt_one
  let L := |K * 1 * P (1 + log D)|
  have hL : 0 ≤ L := abs_nonneg _
  obtain ⟨R, hR, hwindow⟩ := hw D d hD hd
  filter_upwards [eventually_ge_atTop (outer n), hfine,
    fine_levels (L := L) (T := τ) hR] with J hj hJ hcore
  obtain ⟨η, v, H, hclose⟩ := hJ
  have hgrad (t : ℝ) (ht : t ∈ Icc 0 T) (z : Point) : ‖fderiv ℝ (η t) z‖ ≤ D :=
    ((H.rapid_at ht).le_slope z).trans (hclose t ht).1
  have ha (t : ℝ) (ht : t ∈ Icc 0 T) := (H.bound_iff ht zero_le_one).mpr (fine_abs hj)
  have hm₁ (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ z, |η t z|) ≤ 16 :=
    (H.mass_of_symbol hm ht).trans_le (fine_mass hj)
  have hv' (t : ℝ) (ht : t ∈ Icc 0 T) :=
    hspeed (H.2.2.2.2.2 t ht).2.1 (H.rapid_at ht) (ha t ht) (hm₁ t ht)
  have hLip (t : ℝ) (ht : t ∈ Icc 0 T) (x y : Point) : ‖v t x - v t y‖ ≤ L * ‖x - y‖ := by
    refine (hlip (H.2.2.2.2.2 t ht).2.1 (H.rapid_at ht) 1 D zero_lt_one hD
      (ha t ht) (by rw [one_mul]; exact hgrad t ht) x y).trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have hmark : base n * (1 / (2:ℝ)^J) ≤ |finePlateau (outer n) J (1 / 2^J, 1 / 2^J)| := by
    rw [← mul_div_assoc, mul_one]
    exact (fine_marker hj).trans (le_abs_self _)
  have hstay : exp (L * T) * (1 / (2:ℝ)^J) ≤ R :=
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT.2 hL))
      (by positivity : (0 : ℝ) ≤ 1 / 2^J)).trans hcore
  refine ⟨η, v, H, H.trace_persistence_of_symbol hm hl.1 (fine_odd _ _) (by positivity)
    (zero_le_one.trans (base_ge n)) hmark hL hLip hstay ?_ ?_⟩
  · intro t ht
    obtain ⟨ho, hag, -⟩ := H.symmetry hl.1 (fine_odd _ _) (fine_agrees hj) ht
    exact hn (H.2.2.2.2.2 t ht).2.1 (H.rapid_at ht) ho hag (ha t ht) (hm₁ t ht)
      (Fine.deficit_at H hm hl.1 hj hU hv' ht hT.2)
  · exact fun t ht => hwindow (H.2.2.2.2.2 t ht).2.1 (H.rapid_at ht) (hgrad t ht)

end LogEuler.Plane
