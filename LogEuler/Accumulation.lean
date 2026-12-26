/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Cells
public import LogEuler.Differentiation

/-! A lower bound using actual square averages, with no radial or
pointwise lower bound imposed inside the squares. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace LogEuler.Plane

def agrees (f : Field) : Prop := ∀ z : Point, 0 ≤ z.1 * z.2 * f z

def content (f : Field) (j : ℕ) : ℝ := (∫ z in square j, f z) / width j ^ 2

def gain : ℝ := exp (-1) * (exp (-((2:ℕ):ℝ)) / (((1024:ℕ):ℝ) * π))

theorem gain_pos : 0 < gain := by unfold gain; positivity

theorem agrees.square_nonneg {f : Field} (hf : agrees f) {j : ℕ} {z : Point}
    (hz : z ∈ square j) : 0 ≤ f z := by
  have hp := width_pos j
  exact nonneg_of_mul_nonneg_right (hf z) (mul_pos (hp.trans hz.1.1) (hp.trans hz.2.1))

theorem agrees.content_nonneg {f : Field} (hf : agrees f) (j : ℕ) :
    0 ≤ content f j := by
  refine div_nonneg (integral_nonneg_of_ae ?_) (sq_nonneg _)
  filter_upwards [ae_restrict_mem (show MeasurableSet (square j) from box_meas _ _)]
    with z hz using hf.square_nonneg hz

theorem agrees.slice_nonneg {f : Field} (hf : agrees f) {h : ℝ} (hh : 0 < h) :
    0 ≤ physicalSlice f h := by
  exact integral_nonneg fun z => (mixedHeat_signed hh z (f z)).mpr (hf z)

theorem agrees.mixture_nonneg {f : Field} (hf : agrees f) {p : Point}
    (hp : p ∈ mixDomain) : 0 ≤ mixtureValue f p :=
  mul_nonneg (exp_pos _).le (hf.slice_nonneg (mul_pos hp.1.1 hp.2))

theorem mixedHeat_lower {j : ℕ} {p z : Point} (hp : p ∈ band j) (hz : z ∈ square j) :
    exp (-2) / (1024 * π) / width j ^ 4 ≤ mixedHeat (p.1 * p.2) z := by
  let r := width j
  let h := p.1 * p.2
  have hr : 0 < r := width_pos j
  have h1 : r ^ 2 < h := hp.2.1
  have h2 : h < 4 * r ^ 2 := hp.2.2
  have h0 : 0 < h := (sq_nonneg _).trans_lt h1
  have h3 : r ^ 2 ≤ z.1 * z.2 := by
    rw [pow_two]
    exact mul_le_mul hz.1.1.le hz.2.1.le hr.le (hr.trans hz.1.1).le
  have h4 : sq z ≤ 8 * r ^ 2 := by
    unfold sq
    have h5 := pow_le_pow_left₀ (hr.trans hz.1.1).le hz.1.2.le 2
    have h6 := pow_le_pow_left₀ (hr.trans hz.2.1).le hz.2.2.le 2
    change z.1 ^ 2 ≤ (2*r)^2 at h5
    change z.2 ^ 2 ≤ (2*r)^2 at h6
    linarith
  have h5 : -2 ≤ -sq z / (4*h) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc
    _ = (r ^ 2 / (16 * π * (4 * r ^ 2)^3)) * exp (-2) := by
      change exp (-2) / (1024 * π) / r ^ 4 = _
      field_simp
      ring
    _ ≤ _ := mul_le_mul
      (div_le_div₀ ((sq_nonneg _).trans h3) h3 (by positivity : 0 < 16 * π * h^3)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le h2.le 3) (by positivity)))
      (exp_le_exp.mpr h5) (exp_pos _).le (div_nonneg ((sq_nonneg _).trans h3) (by positivity))

theorem slice_lower {f : Field} (hf : Rapid f) (hs : agrees f) {j : ℕ}
    {p : Point} (hp : p ∈ band j) :
    exp (-2) / (1024 * π) / width j ^ 2 * content f j ≤ physicalSlice f (p.1*p.2) := by
  have hh := mul_pos hp.1.1.1 hp.1.2
  have hi := (slice_identity hf.integrable hh).1
  have hr := width_pos j
  let c := exp (-2) / (1024 * π)
  calc
    _ = ∫ z in square j, f z * (c / width j ^ 4) := by
      rw [integral_mul_const, content]
      unfold c
      field_simp
    _ ≤ ∫ z in square j, f z * mixedHeat (p.1 * p.2) z := by
      apply setIntegral_mono_on (hf.integrable.mul_const _).integrableOn hi.integrableOn
        (box_meas _ _)
      exact fun z hz => mul_le_mul_of_nonneg_left (mixedHeat_lower hp hz) (hs.square_nonneg hz)
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun z => (mixedHeat_signed hh z _).mpr (hs z)) hi

theorem tile_lower {f : Field} (hf : Rapid f) (hs : agrees f)
    {j i : ℕ} (h : i ≤ j) :
    gain * content f j ≤ ∫ p in tile j i, mixtureValue f p := by
  have hi := width_pos i
  have hj := width_pos j
  have h1 : width j ^ 2 / width i ≤ width j := by
    rw [div_le_iff₀ hi, pow_two]
    exact mul_le_mul_of_nonneg_left (width_anti h) hj.le
  have he : ∀ p ∈ tile j i, exp (-1) * (exp (-2) / (1024 * π) /
      width j ^ 2 * content f j) ≤ mixtureValue f p := by
    intro p hp
    have h2 : p.2 ≤ 1 := hp.2.2.le.trans (by linarith [width_le_half j])
    have hm := tile_sub j i hp
    exact mul_le_mul (exp_le_exp.mpr (neg_le_neg h2)) (slice_lower hf hs hm)
      (mul_nonneg (by positivity) (hs.content_nonneg j)) (exp_pos _).le
  have H := setIntegral_ge_of_const_le (box_meas _ _) (box_finite _ _) he
    (hf.compression_eq.1.mono_set ((tile_sub j i).trans inter_subset_left))
  change volume.real (tile j i) • _ ≤ _ at H
  rw [smul_eq_mul, tile_area] at H
  refine le_trans (le_of_eq ?_) H
  simp only [gain, Nat.cast_ofNat]
  field_simp


theorem band_lower {f : Field} (hf : Rapid f) (hs : agrees f) (j : ℕ) :
    ((j : ℝ)+1) * (gain * content f j) ≤ ∫ p in band j, mixtureValue f p := by
  have hh : 0 ≤ᵐ[volume.restrict (band j)] mixtureValue f := by
    filter_upwards [ae_restrict_mem (band_meas j)] with p hp using hs.mixture_nonneg hp.1
  calc
    _ = ∑ _i ∈ Finset.range (j+1), gain * content f j := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rfl
    _ ≤ ∑ i ∈ Finset.range (j+1), ∫ p in tile j i, mixtureValue f p :=
      Finset.sum_le_sum fun _ hi => tile_lower hf hs (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ ≤ _ := sum_integrals_le _ (fun _ => box_meas _ _) (tile_disjoint j)
      (fun i _ => tile_sub j i) (hf.compression_eq.1.mono_set inter_subset_left) hh

/-- No symmetry hypothesis is needed. Contributions from the other
three quadrants need only have the favorable sign. -/
theorem compression_lower {f : Field} (hf : Rapid f) (hs : agrees f) (n : ℕ) :
    gain * (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * content f j) ≤ compression f := by
  have hh : 0 ≤ᵐ[volume.restrict mixDomain] mixtureValue f := by
    filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp using hs.mixture_nonneg hp
  rw [hf.compression_eq.2, Finset.mul_sum]
  refine le_trans ?_ (sum_integrals_le n band_meas band_disjoint
    (fun _ _ => inter_subset_left) hf.compression_eq.1 hh)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact band_lower hf hs i

theorem Velocity.multiscale {f : Field} {u : Point → Point}
    (hv : Velocity single f u) (hf : Rapid f) (hs : agrees f) (n : ℕ) :
    gain * (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * content f j) ≤
      -(fderiv ℝ u 0 (1, 0)).1 := by
  rw [hv.fderiv_horizontal hf.moments, neg_neg]
  exact compression_lower hf hs n

theorem Closed.multiscale {f : Field} {θ : History} {u : ℝ → Point → Point} {T t : ℝ}
    (h : Closed single f T θ u) (ht : t ∈ Icc 0 T) (hs : agrees (θ t)) (n : ℕ) :
    gain * (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * content (θ t) j) ≤
      -(fderiv ℝ (u t) 0 (1, 0)).1 := by
  obtain ⟨_, _, _, _, hdec, he⟩ := h
  apply (he t ht).2.1.multiscale _ hs
  exact ⟨(he t ht).1, fun a b => (hdec a b).imp fun _ hC => hC t ht⟩


theorem consecutive_square_bound {f : Field} {u : Point → Point}
    (hv : Velocity single f u) (hf : Rapid f) (hs : agrees f) (n : ℕ) (a : ℝ)
    (ha : ∀ j < n, a ≤ content f j) :
    gain * (a * n * ((n : ℝ) + 1) / 2) ≤ -(fderiv ℝ u 0 (1, 0)).1 := by
  have hsum : ∀ k : ℕ, (∑ j ∈ Finset.range k, ((j : ℝ) + 1) * a) =
      a * k * ((k : ℝ) + 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [← hsum n]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_)
    gain_pos.le).trans (hv.multiscale hf hs n)
  exact mul_le_mul_of_nonneg_left (ha j (Finset.mem_range.mp hj)) (by positivity)

end LogEuler.Plane
