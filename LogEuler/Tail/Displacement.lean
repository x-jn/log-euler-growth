/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Tail.Core
public import LogEuler.Tail.Scalar
public import LogEuler.Local.Kernel
public import LogEuler.Gradient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Uniform displacement bounds for kernels with linear growth of weighted mass. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
namespace LogEuler.Plane.Picard.Tail

variable {m : ℝ → ℝ} {K : Kernel} {A M L S : ℝ} {f : Field} {θ : History}
  {u : ℝ → Point → Point}

/-- The comparison only differentiates in the open interval. A fixed supporting
functional at the terminal displacement handles the nonsmooth plane norm. -/
private theorem compare_displacement {t : ℝ} (ht : t ∈ Icc 0 S) {X : ℝ → Point}
    (hx : Characteristic u S X) {F D : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt F (D s) s)
    (hv : ∀ s ∈ Ioo 0 t, ‖u s (X s)‖ ≤ D s) :
    ‖X t - X 0‖ ≤ F t - F 0 := by
  rcases ht.1.eq_or_lt with rfl | ht'
  · simp
  obtain ⟨l, hl, he⟩ := exists_dual_vector'' ℝ (X t - X 0)
  have hE : l (X t - X 0) = ‖X t - X 0‖ := by simpa using he
  have hg : ContinuousOn (fun s => F s - l (X s)) (Icc 0 t) :=
    hc.sub (l.continuous.comp_continuousOn (hx.1.mono (Icc_subset_Icc_right ht.2)))
  have hg' (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun r => F r - l (X r)) (D s - l (u s (X s))) s := by
    exact (hd s hs).sub (l.hasFDerivAt.comp_hasDerivAt (l := l) (l' := l) s
      (hx.2 s ⟨hs.1, hs.2.trans_le ht.2⟩))
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope (fun r => F r - l (X r))
    (fun r => D r - l (u r (X r))) ht' hg hg'
  have hpos : 0 ≤ D s - l (u s (X s)) :=
    sub_nonneg.mpr ((Real.le_norm_self _).trans ((l.le_of_opNorm_le hl _).trans (by simpa using hv s hs)))
  have hinc := mul_nonneg hpos (sub_nonneg.mpr ht'.le)
  rw [(eq_div_iff (sub_ne_zero.mpr ht'.ne')).mp hslope] at hinc
  rw [map_sub] at hE
  linarith

/-- A bound on the weighted scalar gives an absolutely convergent convolution
and a uniform velocity bound at the same scale. -/
theorem velocity_from_weight (h : Closed m f S θ u) (hk : KernelBound K M)
    (hr : Represents K m) {t : ℝ} (ht : t ∈ Icc 0 S) {R B : ℝ}
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hb : ∀ x, |θ t x| ≤ B * weightR R x) (x : Point) :
    Integrable (fun z => θ t (x-z) • K z) ∧ ‖u t x‖ ≤ B * M * R := by
  have hd := h.rapid_at ht
  rw [((h.2.2.2.2.2 t ht).2.1).by_kernel hd hr]
  have hm : AEStronglyMeasurable (fun z => θ t (x-z) • K z) volume :=
    (hd.1.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hk.1
  obtain ⟨hi, hmass⟩ := hk.2 R hR x
  have hp : ∀ᵐ z ∂volume, ‖θ t (x-z) • K z‖ ≤ B * (weightR R (x-z) * ‖K z‖) := by
    filter_upwards with z
    rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  refine ⟨(hi.const_mul B).mono' hm hp,
    (norm_integral_le_of_norm_le (hi.const_mul B) hp).trans ?_⟩
  rw [integral_const_mul, mul_assoc B M R]
  exact mul_le_mul_of_nonneg_left hmass hB

/-- The initial coarse bound may depend on a seminorm of the whole solution.
It is used only to show finiteness of a normalized supremum. -/
private theorem coarse_velocity (h : Closed m f S θ u) (hk : KernelBound K M)
    (hM : 1 ≤ M) (hr : Represents K m) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ s ∈ Icc 0 S, ∀ x, ‖u s x‖ ≤ V := by
  obtain ⟨C, hc⟩ := h.2.2.2.2.1 4 0
  refine ⟨|C| * M, mul_nonneg (abs_nonneg _) (zero_le_one.trans hM), fun s hs x => ?_⟩
  have hb (y : Point) : |θ s y| ≤ |C| * weightR 1 y := by
    change |θ s y| ≤ |C| * weight y
    rw [weight_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      (hc s hs y).trans (le_abs_self C)
  exact (velocity_from_weight h hk hr hs le_rfl (abs_nonneg C) hb x).2.trans_eq (mul_one _)

/-- If a common radius controls the displacements, velocity grows at most
linearly in that radius. A global characteristic is needed only at nonzero levels. -/
private theorem speed_of_displacement (h : Closed m f S θ u) (hk : KernelBound K M)
    (hr : Represents K m) (hA : 0 < A) (hf : FieldBound f A)
    {s : ℝ} (hs : s ∈ Icc 0 S)
    (hp : ∀ y, θ s y ≠ 0 → ∃ Y, Characteristic u S Y ∧ Y s = y)
    {R : ℝ} (hR : 1 ≤ R) (hd : ∀ Y, Characteristic u S Y → ‖Y s - Y 0‖ ≤ R)
    (x : Point) : ‖u s x‖ ≤ 16 * A * M * R := by
  have hb (y : Point) : |θ s y| ≤ 16 * A * weightR R y := by
    by_cases hy : θ s y = 0
    · rw [hy, abs_zero, weightR]
      have hR' := zero_lt_one.trans_le hR
      positivity
    obtain ⟨Y, hY, rfl⟩ := hp y hy
    exact bounded_amplitude h hA hf hR hs hY (hd Y hY)
  exact (velocity_from_weight h hk hr hs hR (by positivity) hb x).2

/-- Take one supremum over paths and time, with an exponential discount.
The gain after integrating the exponential is strictly positive uniformly
on a finite slab, even when no path attains the supremum. -/
private theorem bootstrap_displacement {c : ℝ} (hc : 0 ≤ c)
    (hrough : ∃ V : ℝ, 0 ≤ V ∧ ∀ s ∈ Icc 0 S, ∀ x, ‖u s x‖ ≤ V)
    (hstep : ∀ s ∈ Icc 0 S, ∀ R : ℝ, 1 ≤ R →
      (∀ Y, Characteristic u S Y → ‖Y s - Y 0‖ ≤ R) → ∀ x, ‖u s x‖ ≤ c * R)
    {t : ℝ} (ht : t ∈ Icc 0 S) (X : ℝ → Point) (hx : Characteristic u S X) :
    ‖X t - X 0‖ ≤ Real.exp (c * t) - 1 := by
  obtain ⟨V, hV, hv⟩ := hrough
  let D : Set ℝ := {d | ∃ s ∈ Icc 0 S, ∃ Y, Characteristic u S Y ∧
    d = ‖Y s - Y 0‖ / Real.exp (c * s)}
  have hne : D.Nonempty := ⟨_, t, ht, X, hx, rfl⟩
  have hb : BddAbove D := by
    refine ⟨V * S, ?_⟩
    rintro _ ⟨s, hs, Y, hY, rfl⟩
    have hg := compare_displacement hs hY (F := fun r => V * r) (D := fun _ => V)
      (by fun_prop) (fun r _ => by simpa using (hasDerivAt_id' r).const_mul V)
      (fun r hr => hv r ⟨hr.1.le, hr.2.le.trans hs.2⟩ _)
    rw [mul_zero, sub_zero] at hg
    exact (div_le_self (norm_nonneg _) (Real.one_le_exp (mul_nonneg hc hs.1))).trans
      (hg.trans (mul_le_mul_of_nonneg_left hs.2 hV))
  let C := max 1 (sSup D)
  have hC : 1 ≤ C := le_max_left _ _
  have hC' := zero_lt_one.trans_le hC
  have hbound (s : ℝ) (hs : s ∈ Icc 0 S) (Y : ℝ → Point) (hY : Characteristic u S Y) :
      ‖Y s - Y 0‖ ≤ C * Real.exp (c * s) :=
    (div_le_iff₀ (Real.exp_pos _)).mp
      ((le_csSup hb (show ‖Y s - Y 0‖ / Real.exp (c*s) ∈ D from ⟨s, hs, Y, hY, rfl⟩)).trans
        (le_max_right _ _))
  have improve (s : ℝ) (hs : s ∈ Icc 0 S) (Y : ℝ → Point) (hY : Characteristic u S Y) :
      ‖Y s - Y 0‖ ≤ C * Real.exp (c * s) - C := by
    have hg := compare_displacement hs hY (F := fun r => C * Real.exp (c*r))
      (D := fun r => c * (C * Real.exp (c*r))) (by fun_prop)
      (fun r _ => by
        convert (((hasDerivAt_id' r).const_mul c).exp.const_mul C) using 1
        ring)
      (fun r hr => by
        have hsr : r ∈ Icc 0 S := ⟨hr.1.le, hr.2.le.trans hs.2⟩
        exact hstep r hsr _ (one_le_mul_of_one_le_of_one_le hC
          (Real.one_le_exp (mul_nonneg hc hsr.1))) (hbound r hsr) _)
    simpa only [mul_zero, Real.exp_zero, mul_one] using hg
  have hstrict : sSup D < C := by
    have hδ : 0 < C / Real.exp (c*S) := by positivity
    refine lt_of_le_of_lt (csSup_le hne ?_) (sub_lt_self C hδ)
    rintro _ ⟨s, hs, Y, hY, rfl⟩
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    rw [sub_mul]
    apply (improve s hs Y hY).trans
    apply sub_le_sub_left
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hs.2 hc)) hδ.le).trans_eq
        (div_mul_cancel₀ C (Real.exp_pos _).ne')
  have h1 : C = 1 := max_eq_left ((lt_max_iff.mp hstrict).resolve_right (lt_irrefl _)).le
  simpa only [h1, one_mul] using improve t ht X hx

private theorem displacement_of_paths (h : Closed m f S θ u) (hk : KernelBound K M)
    (hM : 1 ≤ M) (hr : Represents K m) (hA : 0 < A) (hf : FieldBound f A)
    (hp : ∀ s ∈ Icc 0 S, ∀ y, θ s y ≠ 0 → ∃ Y, Characteristic u S Y ∧ Y s = y)
    {t : ℝ} (ht : t ∈ Icc 0 S) (X : ℝ → Point) (hx : Characteristic u S X) :
    ‖X t - X 0‖ ≤ Real.exp (16 * A * M * t) - 1 :=
  bootstrap_displacement (by positivity) (coarse_velocity h hk hM hr)
    (fun s hs _ hR hd => speed_of_displacement h hk hr hA hf hs (hp s hs) hR hd) ht X hx

/-- The displacement estimate for existing trajectories needs no global
Lipschitz bound on the velocity. -/
theorem displacement_exp (h : Closed m f S θ u) (hk : KernelBound K M)
    (hM : 1 ≤ M) (hr : Represents K m) (hA : 0 < A) (hf : FieldBound f A)
    {t : ℝ} (ht : t ∈ Icc 0 S) (X : ℝ → Point) (hx : Characteristic u S X) :
    ‖X t - X 0‖ ≤ Real.exp (16 * A * M * t) - 1 :=
  displacement_of_paths h hk hM hr hA hf
    (fun _ hs _ hy => h.characteristic_nonzero hs hy) ht X hx

/-- A pointwise velocity estimate uniform over the entire plane. -/
theorem velocity_exp (h : Closed m f S θ u) (hk : KernelBound K M)
    (hM : 1 ≤ M) (hr : Represents K m) (hA : 0 < A) (hf : FieldBound f A)
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : Point) :
    ‖u t x‖ ≤ 16 * A * M * Real.exp (16 * A * M * t) :=
  speed_of_displacement h hk hr hA hf ht (fun _ hy => h.characteristic_nonzero ht hy)
    (Real.one_le_exp (mul_nonneg (by positivity) ht.1))
    (fun X hx => (displacement_exp h hk hM hr hA hf ht X hx).trans (sub_le_self _ zero_le_one)) x

theorem displacement (h : Closed m f S θ u) (hk : KernelBound K M)
    (hM : 1 ≤ M) (hr : Represents K m) (hA : 0 < A) (hf : FieldBound f A) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 S, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x-y‖)
    {t : ℝ} (ht : t ∈ Icc 0 S) (X : ℝ → Point) (hx : Characteristic u S X) :
    ‖X t - X 0‖ ≤ Real.exp (32 * A * M * t) := by
  have hd := displacement_of_paths h hk hM hr hA hf (fun _ hs y _ => h.path hL hu hs y) ht X hx
  apply (hd.trans (sub_le_self _ zero_le_one)).trans
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hA.le)
      (zero_le_one.trans hM)) ht.1)

end LogEuler.Plane.Picard.Tail
