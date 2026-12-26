/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Single
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
open Set
open scoped ContDiff Topology
namespace LogEuler.Plane

variable {f : Field} {T L t : ℝ} {θ : History}
  {u : ℝ → Point → Point} {X : ℝ → Point}

/-- A scalar comparison on a closed time interval. The derivative hypothesis
is needed only in its interior. -/
theorem axis_weighted_comparison {Y D : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousOn Y (Icc 0 T)) (hd : ∀ s ∈ Ioo 0 T, HasDerivAt Y (D s) s)
    (hb : ∀ s ∈ Ioo 0 T, D s + a * Y s ≤ 0) (ht : t ∈ Icc 0 T) :
    Real.exp (a * t) * Y t ≤ Y 0 := by
  rcases ht.1.eq_or_lt with h | hp
  · rw [← h]
    simp
  let F := fun s => Real.exp (a * s) * Y s
  let G := fun s => Real.exp (a * s) * (D s + a * Y s)
  have hf : ContinuousOn F (Icc 0 t) :=
    ((continuousOn_const.mul continuousOn_id).rexp.mul hc).mono (Icc_subset_Icc_right ht.2)
  have hg (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt F (G s) s := by
    have hd' := (((hasDerivAt_id' s).const_mul a).exp).mul
      (hd s ⟨hs.1, hs.2.trans_le ht.2⟩)
    convert hd' using 1
    dsimp [G]
    ring
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope F G hp hf hg
  have hle : G s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (hb s ⟨hs.1, hs.2.trans_le ht.2⟩)
  have hdiff : F t - F 0 ≤ 0 := by
    rw [← (eq_div_iff (sub_ne_zero.mpr hp.ne')).mp he]
    exact mul_nonpos_of_nonpos_of_nonneg hle (sub_nonneg.mpr hp.le)
  simpa [F] using sub_nonpos.mp hdiff

private theorem scalar_distortion {Y D : ℝ → ℝ}
    (hc : ContinuousOn Y (Icc 0 T)) (hd : ∀ s ∈ Ioo 0 T, HasDerivAt Y (D s) s)
    (hb : ∀ s ∈ Ioo 0 T, |D s| ≤ L * |Y s|) (ht : t ∈ Icc 0 T) :
    (0 < Y 0 ↔ 0 < Y t) ∧ |Y t| ≤ Real.exp (L * t) * |Y 0| ∧
    |Y 0| ≤ Real.exp (L * t) * |Y t| := by
  have hsq (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun r => Y r ^ 2) (2 * Y s * D s) s := by
    simpa using (hd s hs).fun_pow 2
  have hdiff (s : ℝ) (hs : s ∈ Ioo 0 T) : |Y s * D s| ≤ L * Y s ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (hb s hs) (abs_nonneg (Y s))).trans ?_
    rw [← mul_assoc, mul_comm _ L, mul_assoc, ← pow_two, sq_abs]
  have hupper : |Y t| ≤ Real.exp (L * t) * |Y 0| := by
    have he := axis_weighted_comparison (Y := fun r => Y r ^ 2) (a := -2 * L) (hc.pow 2) hsq
      (fun s hs => by linarith [(abs_le.mp (hdiff s hs)).2]) ht
    rw [show -2 * L * t = -(L * t + L * t) by ring, Real.exp_neg, Real.exp_add,
      inv_mul_le_iff₀ (by positivity), ← pow_two, ← mul_pow] at he
    simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using sq_le_sq.mp he
  have hlower (s : ℝ) (hs : s ∈ Icc 0 T) : |Y 0| ≤ Real.exp (L * s) * |Y s| := by
    have he := axis_weighted_comparison (Y := fun r => -(Y r ^ 2)) (D := fun r => -(2 * Y r * D r))
      (a := 2 * L) (hc.pow 2).neg (fun r hr => (hsq r hr).neg)
      (fun r hr => by linarith [(abs_le.mp (hdiff r hr)).1]) hs
    rw [show 2 * L * s = L * s + L * s by ring, Real.exp_add, mul_neg,
      neg_le_neg_iff, ← pow_two, ← mul_pow] at he
    simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using sq_le_sq.mp he
  refine ⟨?_, hupper, hlower _ ht⟩
  have hz : ∀ s ∈ Icc 0 t, Y s = 0 → Y 0 = 0 := by
    intro s hs he
    have hl := hlower s (Icc_subset_Icc_right ht.2 hs)
    rw [he, abs_zero, mul_zero] at hl
    exact abs_nonpos_iff.mp hl
  have hc' := hc.mono (Icc_subset_Icc_right ht.2)
  constructor
  · intro hp
    by_contra! hn
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc' ht.1 hc'
      (show (0 : ℝ) ∈ Icc (Y t) (Y 0) from ⟨hn, hp.le⟩)
    exact hp.ne' (hz s hs he)
  · intro hp
    by_contra! hn
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht.1 hc'
      (show (0 : ℝ) ∈ Icc (Y 0) (Y t) from ⟨hn, hp.le⟩)
    rw [hz s hs he, abs_zero, mul_zero] at hupper
    exact hp.ne' (abs_nonpos_iff.mp hupper)

theorem Characteristic.first_derivative (hx : Characteristic u T X) (s : ℝ) (hs : s ∈ Ioo 0 T) :
    HasDerivAt (fun r => (X r).1) (u s (X s)).1 s :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hx.2 s hs)

theorem Characteristic.second_derivative (hx : Characteristic u T X) (s : ℝ) (hs : s ∈ Ioo 0 T) :
    HasDerivAt (fun r => (X r).2) (u s (X s)).2 s :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hx.2 s hs)

/-- The normal velocities vanish on their axes. A Lipschitz bound therefore
distorts each coordinate distance separately by at most an exponential factor,
even when the scalar vanishes on the trajectory. -/
theorem Closed.axis_distortion_of_unique {m : ℝ → ℝ} (h : Closed m f T θ u)
    (huniq : Unique m) (ho : OddOdd f) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x - y‖)
    (hx : Characteristic u T X) (ht : t ∈ Icc 0 T) :
    (0 < (X 0).1 ↔ 0 < (X t).1) ∧ (0 < (X 0).2 ↔ 0 < (X t).2) ∧
    |(X t).1| ≤ Real.exp (L * t) * |(X 0).1| ∧
    |(X t).2| ≤ Real.exp (L * t) * |(X 0).2| ∧
    |(X 0).1| ≤ Real.exp (L * t) * |(X t).1| ∧
    |(X 0).2| ≤ Real.exp (L * t) * |(X t).2| := by
  have hf (s : ℝ) (hs : s ∈ Ioo 0 T) : |(u s (X s)).1| ≤ L * |(X s).1| := by
    have hi := Ioo_subset_Icc_self hs
    have he := (h.axes huniq ho hi (X s).2).1
    have hl := hu s hi (X s) (0, (X s).2)
    rw [Prod.norm_def] at hl
    have hp := (le_max_left _ _).trans hl
    simp only [Prod.fst_sub, he, sub_zero, Real.norm_eq_abs] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (by simp [Prod.norm_def]) hL)
  have hg (s : ℝ) (hs : s ∈ Ioo 0 T) : |(u s (X s)).2| ≤ L * |(X s).2| := by
    have hi := Ioo_subset_Icc_self hs
    have he := (h.axes huniq ho hi (X s).1).2
    have hl := hu s hi (X s) ((X s).1, 0)
    rw [Prod.norm_def] at hl
    have hp := (le_max_right _ _).trans hl
    simp only [Prod.snd_sub, he, sub_zero, Real.norm_eq_abs] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (by simp [Prod.norm_def]) hL)
  obtain ⟨pf, af, bf⟩ := scalar_distortion hx.1.fst hx.first_derivative hf ht
  obtain ⟨pg, ag, bg⟩ := scalar_distortion hx.1.snd hx.second_derivative hg ht
  exact ⟨pf, pg, af, ag, bf, bg⟩

/-- Specialization to the exact single logarithm. -/
theorem Closed.axis_distortion (h : Closed single f T θ u) (ho : OddOdd f) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x - y‖)
    (hx : Characteristic u T X) (ht : t ∈ Icc 0 T) :
    (0 < (X 0).1 ↔ 0 < (X t).1) ∧ (0 < (X 0).2 ↔ 0 < (X t).2) ∧
    |(X t).1| ≤ Real.exp (L * t) * |(X 0).1| ∧
    |(X t).2| ≤ Real.exp (L * t) * |(X 0).2| ∧
    |(X 0).1| ≤ Real.exp (L * t) * |(X t).1| ∧
    |(X 0).2| ≤ Real.exp (L * t) * |(X t).2| :=
  h.axis_distortion_of_unique unique_single ho hL hu hx ht

/-- The signed strain on the horizontal segment to the vertical axis
suffices to bound horizontal compression. -/
theorem Closed.axis_compress_segment (h : Closed single f T θ u) (ho : OddOdd f)
    (hx : Characteristic u T X) {d : ℝ}
    (hb : ∀ t ∈ Ioo 0 T, 0 < (X t).1)
    (hd : ∀ t ∈ Ioo 0 T, ∀ x ∈ segment ℝ (0, (X t).2) (X t),
      d ≤ -(fderiv ℝ (u t) x (1, 0)).1) :
    Real.exp (d * T) * (X T).1 ≤ (X 0).1 := by
  refine axis_weighted_comparison hx.1.fst hx.first_derivative ?_ ⟨h.1.le, le_rfl⟩
  intro s hs
  have hi := Ioo_subset_Icc_self hs
  have hp := hb s hs
  have hcd : ContDiff ℝ ∞ (u s) := h.2.2.2.1.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨hi, mem_univ _⟩)
  let a : Point := (0, (X s).2)
  obtain ⟨z, hz, he⟩ := domain_mvt
    (fun z _ => ((hcd.differentiable (by simp) z).hasFDerivAt.fst).hasFDerivWithinAt)
    (convex_univ : Convex ℝ (univ : Set Point)) (mem_univ a) (mem_univ (X s))
  have hl := hd s hs z hz
  change (u s (X s)).1 - (u s a).1 = (fderiv ℝ (u s) z (X s - a)).1 at he
  have ha' : (u s a).1 = 0 := (h.axes unique_single ho hi (X s).2).1
  have hdif : X s - a = (X s).1 • ((1, 0) : Point) := by
    ext <;> simp [a]
  rw [ha', sub_zero, hdif, map_smul, Prod.smul_fst, smul_eq_mul] at he
  linarith [mul_le_mul_of_nonneg_left hl hp.le]

/-- Horizontal compression inside a ball on which the signed strain has
a common lower bound. -/
theorem Closed.axis_compress (h : Closed single f T θ u) (ho : OddOdd f)
    (hx : Characteristic u T X) {R d : ℝ}
    (hb : ∀ t ∈ Icc 0 T, ‖X t‖ ≤ R ∧ 0 < (X t).1)
    (hd : ∀ t ∈ Icc 0 T, ∀ x : Point, ‖x‖ ≤ R → d ≤ -(fderiv ℝ (u t) x (1, 0)).1) :
    Real.exp (d * T) * (X T).1 ≤ (X 0).1 := by
  refine h.axis_compress_segment ho hx (fun t ht => (hb t (Ioo_subset_Icc_self ht)).2) ?_
  intro s hs z hz
  have hi := Ioo_subset_Icc_self hs
  have hr := (hb s hi).1
  have ha : ‖((0, (X s).2) : Point)‖ ≤ R := by
    apply le_trans _ hr
    simp [Prod.norm_def]
  exact hd s hi z (mem_closedBall_zero_iff.mp ((convex_closedBall (0 : Point) R).segment_subset
    (mem_closedBall_zero_iff.mpr ha) (mem_closedBall_zero_iff.mpr hr) hz))

end LogEuler.Plane
