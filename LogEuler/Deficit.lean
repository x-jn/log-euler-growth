/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Supply

/-!
# Compression from an integral deficit

The losses on disjoint dyadic squares can be charged to a single integral.
The estimate is instantaneous and does not require pointwise persistence of a plateau.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace LogEuler.Plane

variable {n j : ℕ} {g f : Field} {T t : ℝ} {θ : History} {u : ℝ → Point → Point}

theorem square_sub_half (hj : 1 ≤ j) :
    square j ⊆ Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2) := by
  intro z hz
  have h := (width_gap (show 0 < j from hj)).trans (width_le_half 0)
  exact ⟨⟨(width_pos j).le.trans hz.1.1.le, hz.1.2.le.trans h⟩,
    ⟨(width_pos j).le.trans hz.2.1.le, hz.2.2.le.trans h⟩⟩

private theorem disjoint_shifted_squares :
    Pairwise fun i k : ℕ => Disjoint (square (i+1)) (square (k+1)) := by
  intro i k h
  apply Set.disjoint_left.mpr
  intro p hp hq
  rcases lt_or_gt_of_ne h with h | h
  · exact (hp.1.1.trans hq.1.2).not_ge (width_gap (Nat.succ_lt_succ h))
  · exact (hq.1.1.trans hp.1.2).not_ge (width_gap (Nat.succ_lt_succ h))

theorem square_area_exact (j : ℕ) : volume.real (square j) = 1 / 2^(2*(j+1)) := by
  rw [square, box_area (width_pos _) (width_pos _), ← pow_two, width, ← pow_mul,
    Nat.mul_comm (j+1) 2, one_div_pow, Nat.cast_ofNat]

theorem square_area_lower (hj : j < 2*n) : 1 / 2^(4*n) ≤ volume.real (square j) := by
  rw [square_area_exact]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

private theorem integrable_deficit (hg : Continuous g) :
    IntegrableOn (fun z => 1 - g z) (Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2)) :=
  (continuous_const.sub hg).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- Exact loss of normalized content, with no division by a null area. -/
theorem content_deficit_eq (hg : Continuous g) (hj : 1 ≤ j) :
    1 - content g j = 2^(2*(j+1)) * (∫ z in square j, (1 - g z)) := by
  have hgi : IntegrableOn g (square j) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (square_sub_half hj)
  have hc : IntegrableOn (fun _ => (1 : ℝ)) (square j) := integrableOn_const (box_finite _ _)
  have hw : width j ^ 2 = 1 / 2^(2*(j+1)) := by
    rw [width, ← pow_mul, Nat.mul_comm (j+1) 2, one_div_pow, Nat.cast_ofNat]
  rw [content, integral_sub hc hgi, setIntegral_const, smul_eq_mul, mul_one,
    square_area_exact, hw]
  field_simp

/-- A normalized content lower bound on the entire block below scale `2*n`. -/
theorem content_of_deficit (hg : Continuous g) (hb : ∀ z, g z ≤ 1)
    (hj : 1 ≤ j) (hj' : j < 2*n)
    (hd : (∫ z in Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2), (1 - g z)) ≤
       1 / 2^(4*n+1)) : 1/2 ≤ content g j := by
  have hi := setIntegral_mono_set (integrable_deficit hg)
    (ae_of_all _ fun z => sub_nonneg.mpr (hb z)) (ae_of_all _ (square_sub_half hj))
  have ha : (∫ z in square j, (1 - g z)) ≤ 1 / 2^(2*(j+1)) / 2 := by
    refine (hi.trans hd).trans ?_
    rw [pow_succ, ← div_div]
    exact div_le_div_of_nonneg_right (by rw [← square_area_exact]; exact square_area_lower hj')
      (by norm_num)
  have hk := mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ 2^(2*(j+1)) by positivity)
  rw [← content_deficit_eq hg hj, ← mul_div_assoc,
    mul_one_div_cancel (by positivity : (2:ℝ)^(2*(j+1)) ≠ 0)] at hk
  linarith

/-- Sum of the losses on scales `1,…,N`. Disjointness prevents an extra factor
of `N` in the error term. -/
theorem deficit_sum (hg : Continuous g) (hb : ∀ z, g z ≤ 1) (N : ℕ) :
    (N:ℝ) * (N+3) / 2 - ((N:ℝ)+1) * 2^(2*(N+1)) *
      (∫ z in Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2), (1 - g z)) ≤
      ∑ i ∈ Finset.range N, (((i+1 : ℕ):ℝ) + 1) * content g (i+1) := by
  let w (i : ℕ) := ((i+1 : ℕ):ℝ) + 1
  have hs : ∀ k : ℕ, (∑ i ∈ Finset.range k, w i) = (k:ℝ) * (k+3) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      unfold w
      push_cast
      ring
  have hm := sum_integrals_le N (V := fun i => square (i+1)) (fun _ => box_meas _ _)
    disjoint_shifted_squares (fun _ _ => square_sub_half (by omega)) (integrable_deficit hg)
    (ae_of_all _ fun z => sub_nonneg.mpr (hb z))
  rw [sub_le_comm, ← hs, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i+1 ≤ N := Finset.mem_range.mp hi
  have hw : w i ≤ (N:ℝ)+1 := add_le_add_left (Nat.cast_le.mpr hi') 1
  change w i - w i * content g (i+1) ≤ _
  rw [← mul_one_sub, content_deficit_eq hg (by omega), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hw (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity))
    (integral_nonneg fun z => sub_nonneg.mpr (hb z))

/-- Instantaneous compression estimate at every truncation depth. -/
theorem Closed.deficit_lower (h : Closed single f T θ u) (ho : OddOdd f) (ha : agrees f)
    (hb : ∀ z, |f z| ≤ 1) (ht : t ∈ Icc 0 T) (N : ℕ) :
    gain * ((N:ℝ) * (N+3) / 2 - ((N:ℝ)+1) * 2^(2*(N+1)) *
      (∫ z in Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2), (1 - θ t z))) ≤
      -(fderiv ℝ (u t) 0 (1,0)).1 := by
  have hbound (z : Point) : θ t z ≤ 1 :=
    (le_abs_self _).trans ((h.bound_iff ht zero_le_one).mpr hb z)
  have hs := (h.symmetry unique_single ho ha ht).2.1
  refine le_trans ?_ (h.odd_multiscale unique_single ho ha ht (N+1))
  apply mul_le_mul_of_nonneg_left _ gain_pos.le
  rw [Finset.sum_range_succ']
  exact (deficit_sum (h.2.2.2.2.2 t ht).1.continuous hbound N).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (hs.content_nonneg 0)))

/-- Even a deficit as large as the area of the last square suffices. -/
theorem Closed.deficit_center_strong (h : Closed single f T θ u) (ho : OddOdd f)
    (ha : agrees f) (hb : ∀ z, |f z| ≤ 1) (ht : t ∈ Icc 0 T) (hn : 1 ≤ n)
    (hd : (∫ z in Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2), (1 - θ t z)) ≤ 1 / 2^(4*n+2)) :
    2 * gain * (n:ℝ)^2 ≤ -(fderiv ℝ (u t) 0 (1,0)).1 := by
  refine le_trans ?_ (h.deficit_lower ho ha hb ht (2*n))
  rw [show 2 * (2*n + 1) = 4*n+2 by omega, show 2 * gain * (n:ℝ)^2 =
    gain * (2 * (n:ℝ)^2) by ring]
  apply mul_le_mul_of_nonneg_left _ gain_pos.le
  rw [mul_assoc ((↑(2*n:ℕ):ℝ)+1)]
  have hv := (le_div_iff₀' (by positivity : (0:ℝ) < 2^(4*n+2))).mp hd
  have hE := mul_le_of_le_one_right (show 0 ≤ ((↑(2*n:ℕ):ℝ)+1) by positivity) hv
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hE ⊢
  nlinarith

theorem Closed.deficit_center (h : Closed single f T θ u) (ho : OddOdd f) (ha : agrees f)
    (hb : ∀ z, |f z| ≤ 1) (ht : t ∈ Icc 0 T) (hn : 1 ≤ n)
    (hd : (∫ z in Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2), (1 - θ t z)) ≤ 2 / 2^(8*n)) :
    gain / 2 * (n:ℝ)^2 ≤ -(fderiv ℝ (u t) 0 (1,0)).1 := by
  have hpow : (2:ℝ)^(4*n+2+1) ≤ 2^(8*n) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at hpow
  have hsmall : (2:ℝ) / 2^(8*n) ≤ 1 / 2^(4*n+2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact hpow
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith [gain_pos]) (sq_nonneg _))
    (h.deficit_center_strong ho ha hb ht hn (hd.trans hsmall))

end LogEuler.Plane
