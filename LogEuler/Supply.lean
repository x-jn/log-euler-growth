/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Axis
public import LogEuler.Gradient

/-!
# Persistence of the finite plateaux under transport

A bound on the distortion loses finitely many levels at each end of the
initial range. All intervening squares still have their full unit average.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace LogEuler.Plane

variable {N n j : ℕ} {T L : ℝ} {θ : History} {u : ℝ → Point → Point}

/-- The one-dimensional profile equals one on the entire closed interval. -/
theorem oddProfile_plateau {x : ℝ} (hl : (1 / 2 : ℝ) ^ N ≤ x) (hu : x ≤ 1) :
    oddProfile N x = 1 := by
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hl
  have hm : 1 ≤ (2 : ℝ) ^ N * x := by
    rw [div_pow, one_pow, div_le_iff₀ (by positivity), mul_comm] at hl
    exact hl
  have hn : (2 : ℝ) ^ N * -x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hp.le)
  unfold oddProfile halfProfile
  rw [Nat.cast_ofNat, smoothTransition.one_of_one_le hm, smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - x),
    smoothTransition.zero_of_nonpos hn, one_mul, zero_mul, sub_zero]

/-- The surviving coordinate interval. It may be empty if the distortion
bound already exceeds half of the initial logarithmic range. -/
def coreInterval (N n : ℕ) : Set ℝ :=
  Icc ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ N) ((1 / 2 : ℝ) ^ n)

private theorem initial_coordinate {x y D : ℝ} (hy : y ∈ coreInterval N n)
    (hs : 0 < x ↔ 0 < y) (hxy : |y| ≤ D * |x|) (hyx : |x| ≤ D * |y|)
    (hD : D ≤ (2 : ℝ) ^ n) : x ∈ Icc ((1 / 2 : ℝ) ^ N) 1 := by
  have hp : 0 < y := lt_of_lt_of_le (by positivity) hy.1
  have hx := hs.mpr hp
  rw [abs_of_pos hp, abs_of_pos hx] at hxy hyx
  have htwo : 0 < (2 : ℝ) ^ n := by positivity
  constructor
  · by_contra! hh
    have hv := hy.1.trans (hxy.trans (mul_le_mul_of_nonneg_right hD hx.le))
    exact (mul_lt_mul_of_pos_left hh htwo).not_ge hv
  · refine hyx.trans ((mul_le_mul hD hy.2 hp.le htwo.le).trans_eq ?_)
    rw [← mul_pow]
    norm_num

theorem coreInterval_contains {y : ℝ} (hy : y ∈ Ioo (width j) (2 * width j))
    (hj : n ≤ j) (hj' : j + n < N) : y ∈ coreInterval N n := by
  have htwo : 0 < (2 : ℝ) ^ n := by positivity
  have hl : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ N ≤ width j := by
    calc
      _ ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (j + 1 + n) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) htwo.le
      _ = width j := by
        rw [pow_add, mul_left_comm, ← mul_pow]
        norm_num [width]
  refine ⟨hl.trans hy.1.le, hy.2.le.trans ?_⟩
  calc
    _ ≤ 2 * width n := mul_le_mul_of_nonneg_left (width_anti hj) (by norm_num)
    _ = _ := by rw [width, pow_succ]; ring

/-- Transport preserves a whole inner rectangle. Its lower and upper sides
respond to the same distortion bound in opposite directions. -/
theorem Closed.plateau_rectangle (h : Closed single (plateauField N) T θ u) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x-y‖)
    (he : Real.exp (L*T) ≤ (2:ℝ)^n) {t : ℝ} (ht : t ∈ Icc 0 T)
    {z : Point} (hz : z ∈ coreInterval N n ×ˢ coreInterval N n) :
    θ t z = 1 := by
  obtain ⟨X, hX, rfl⟩ := h.path hL hu ht z
  obtain ⟨p₁, p₂, a₁, a₂, b₁, b₂⟩ := h.axis_distortion (plateau_odd N) hL hu hX ht
  have hd := (exp_monotone (mul_le_mul_of_nonneg_left ht.2 hL)).trans he
  have hx := initial_coordinate hz.1 p₁ a₁ b₁ hd
  have hy := initial_coordinate hz.2 p₂ a₂ b₂ hd
  rw [h.conserved hX ht, plateauField, oddProfile_plateau hx.1 hx.2,
    oddProfile_plateau hy.1 hy.2, one_mul]

/-- Pointwise persistence on each protected square. The characteristic through
the observation point is recovered without assuming that the scalar is nonzero. -/
theorem Closed.plateau_square (h : Closed single (plateauField N) T θ u) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x-y‖)
    (he : Real.exp (L*T) ≤ (2:ℝ)^n) {t : ℝ} (ht : t ∈ Icc 0 T)
    {j : ℕ} (hj : n ≤ j) (hj' : j+n < N) {z : Point} (hz : z ∈ square j) :
    θ t z = 1 :=
  h.plateau_rectangle hL hu he ht
    ⟨coreInterval_contains hz.1 hj hj', coreInterval_contains hz.2 hj hj'⟩

/-- Unit averages persist when the logarithmic distortion loses at most
`n` dyadic levels at either end of the initial sequence. -/
theorem Closed.plateau_supply (h : Closed single (plateauField N) T θ u) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x-y‖)
    (he : Real.exp (L*T) ≤ (2:ℝ)^n) {t : ℝ} (ht : t ∈ Icc 0 T)
    {j : ℕ} (hj : n ≤ j) (hj' : j+n < N) : content (θ t) j = 1 := by
  have hEq : EqOn (θ t) (fun _ => (1 : ℝ)) (square j) :=
    fun _ hz => h.plateau_square hL hu he ht hj hj' hz
  rw [content, setIntegral_congr_fun (show MeasurableSet (square j) from box_meas _ _) hEq,
    setIntegral_const, smul_eq_mul, mul_one, square, box_area (width_pos _) (width_pos _),
    ← pow_two, div_self (pow_ne_zero _ (width_pos _).ne')]

/-- Summation on any block of `b` consecutive surviving squares. -/
theorem Closed.plateau_block (h : Closed single (plateauField N) T θ u) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x-y‖)
    (he : Real.exp (L*T) ≤ (2:ℝ)^n) {t : ℝ} (ht : t ∈ Icc 0 T)
    (a b : ℕ) (ha : n ≤ a) (hN : a + b + n ≤ N) :
    gain * ((b : ℝ) * (2 * a + b + 1) / 2) ≤ -(fderiv ℝ (u t) 0 (1, 0)).1 := by
  let F (k : ℕ) := ((k : ℝ) + 1) * content (θ t) k
  have hs := (h.symmetry unique_single (plateau_odd N) (plateau_agrees N) ht).2.1
  have hn : 0 ≤ ∑ k ∈ Finset.range a, F k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (hs.content_nonneg k)
  have heq : ∀ p : ℕ, p ≤ b → (∑ k ∈ Finset.range p, F (a + k)) =
      (p : ℝ) * (2 * a + p + 1) / 2 := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      intro hp
      rw [Finset.sum_range_succ, ih (by omega)]
      unfold F
      rw [h.plateau_supply hL hu he ht (j := a + p) (by omega) (by omega)]
      push_cast
      ring
  refine le_trans ?_ (h.odd_multiscale unique_single (plateau_odd N) (plateau_agrees N) ht (a+b))
  apply mul_le_mul_of_nonneg_left _ gain_pos.le
  rw [← heq b le_rfl, Finset.sum_range_add]
  exact le_add_of_nonneg_left hn

/-- A block [m,2m) supplies order m² signed compression at the origin. -/
theorem Closed.plateau_center (h : Closed single (plateauField N) T θ u) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x-y‖)
    (he : Real.exp (L*T) ≤ (2:ℝ)^n) {t : ℝ} (ht : t ∈ Icc 0 T)
    (m : ℕ) (hm : n ≤ m) (hN : 2*m+n ≤ N) :
    gain * (m : ℝ) ^ 2 ≤ -(fderiv ℝ (u t) 0 (1, 0)).1 := by
  refine le_trans ?_ (h.plateau_block hL hu he ht m m hm (by omega))
  apply mul_le_mul_of_nonneg_left _ gain_pos.le
  nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]

/-- Summing the entire surviving range [n,N-n) gives its exact weight. -/
theorem Closed.plateau_all (h : Closed single (plateauField N) T θ u) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x-y‖)
    (he : Real.exp (L*T) ≤ (2:ℝ)^n) {t : ℝ} (ht : t ∈ Icc 0 T) (hN : 2*n ≤ N) :
    gain * (((N : ℝ) - 2 * n) * (N + 1) / 2) ≤ -(fderiv ℝ (u t) 0 (1, 0)).1 := by
  have hw := h.plateau_block hL hu he ht n (N - 2*n) le_rfl (by omega)
  rw [Nat.cast_sub hN] at hw
  push_cast at hw
  convert hw using 1
  ring

end LogEuler.Plane
