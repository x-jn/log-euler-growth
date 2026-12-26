/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Precision.Core
import LogEuler.Axis
import LogEuler.Gradient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Spatial derivative control in two overlapping regions of the label plane. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology NNReal
namespace LogEuler.Plane.Precision
open Steady

variable {M S d a r R L t : ℝ} {A f : Field} {θ : History} {u : ℝ → Point → Point}
  {X Y : ℝ → Point}

/-- A local velocity bound suffices for two paths that remain in the box. -/
theorem LocalLip.separate (hl : LocalLip u S R d) (ht : t ∈ Icc 0 S)
    (hx : Characteristic u S X) (hy : Characteristic u S Y)
    (hX : ∀ s ∈ Icc 0 S, ‖X s‖ ≤ R) (hY : ∀ s ∈ Icc 0 S, ‖Y s‖ ≤ R) :
    ‖X 0 - Y 0‖ ≤ exp (d*t) * ‖X t - Y t‖ := by
  refine hy.separation_of_projected_bound hx (A := fun s => d*s) (D := fun _ => d)
    (by fun_prop) (mul_zero _) (fun s _ => by simpa using (hasDerivAt_id' s).const_mul d)
    ?_ t ht
  intro s hs
  have hi := Ioo_subset_Icc_self hs
  obtain ⟨l, hn, he⟩ := exists_dual_vector'' ℝ (X s - Y s)
  refine ⟨l, hn, by simpa using he, ?_⟩
  have hle : |l (u s (X s) - u s (Y s))| ≤ ‖u s (X s) - u s (Y s)‖ := by
    simpa using l.le_of_opNorm_le hn (u s (X s) - u s (Y s))
  exact (neg_le_neg (hle.trans (hl s hi _ (hX s hi) _ (hY s hi)))).trans (neg_abs_le _)

private theorem inside (h : Closed single f S θ u) (ho : OddOdd f) (hL : 0 ≤ L)
    (hu : GlobalLip u S L) (hx : Characteristic u S X) (hb : exp (L*S)*‖X 0‖ < R)
    (s : ℝ) (hs : s ∈ Icc 0 S) : ‖X s‖ ≤ R := by
  have he : exp (L*s)*‖X 0‖ ≤ R :=
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL))
      (norm_nonneg _)).trans hb.le
  obtain ⟨_, _, h₁, h₂, _⟩ := h.axis_distortion ho hL hu hx hs
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le
    (h₁.trans ((mul_le_mul_of_nonneg_left (norm_fst_le _) (exp_pos _).le).trans he))
    (h₂.trans ((mul_le_mul_of_nonneg_left (norm_snd_le _) (exp_pos _).le).trans he))

private theorem slope_bound (hg : Rapid A) (x y : Point) :
    |A x - A y| ≤ slope A * ‖x-y‖ := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hg.1.differentiable (by simp) z) (fun z _ => hg.le_slope z)
    (mem_univ y) (mem_univ x)

/-- Along two paths the difference of the profile values changes only by
the integrated difference of the forcing. The large global distortion
factor multiplies just this error. -/
theorem Forcing.pullback (hF : Forcing A u S a) (ha : 0 ≤ a) (hA : Rapid A)
    (ht : t ∈ Icc 0 S) (hx : Characteristic u S X) (hy : Characteristic u S Y)
    (hp : ∀ s ∈ Icc 0 S, ‖X s - Y s‖ ≤ exp (L*S)*‖X t - Y t‖) :
    |A (X 0) - A (Y 0)| ≤ (slope A + a*S*exp (L*S)) * ‖X t - Y t‖ := by
  let g := fun s => A (X s) - A (Y s)
  let v := fun s => fderiv ℝ A (X s) (u s (X s)) - fderiv ℝ A (Y s) (u s (Y s))
  have hdiff : |g t - g 0| ≤ a*S*exp (L*S) * ‖X t - Y t‖ := by
    rcases ht.1.eq_or_lt with he | hpos
    · rw [← he, sub_self, abs_zero]
      have hS := ht.1.trans ht.2
      positivity
    have hc : ContinuousOn g (Icc 0 S) :=
      (hA.1.continuous.comp_continuousOn hx.1).sub (hA.1.continuous.comp_continuousOn hy.1)
    have hd (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt g (v s) s := by
      have hi : s ∈ Ioo 0 S := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hD := hA.1.differentiable (by simp)
      exact ((hD _).hasFDerivAt.comp_hasDerivAt s (hx.2 s hi)).sub
        ((hD _).hasFDerivAt.comp_hasDerivAt s (hy.2 s hi))
    obtain ⟨s, hs, hq⟩ := exists_hasDerivAt_eq_slope g v hpos
      (hc.mono (Icc_subset_Icc_right ht.2)) hd
    have hi : s ∈ Icc 0 S := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    rw [← (eq_div_iff (sub_ne_zero.mpr hpos.ne')).mp hq, sub_zero, abs_mul, abs_of_pos hpos]
    have hv : |v s| ≤ a * (exp (L*S) * ‖X t - Y t‖) :=
      (hF s hi _ _).trans (mul_le_mul_of_nonneg_left (hp s hi) ha)
    exact (mul_le_mul hv ht.2 ht.1 (by positivity)).trans_eq (by ring)
  rw [add_mul]
  calc
    _ = |g t - (g t - g 0)| := by rw [sub_sub_cancel]
    _ ≤ |g t| + |g t - g 0| := abs_sub _ _
    _ ≤ _ := add_le_add (slope_bound hA _ _) hdiff

/-- The inner labels are controlled by local distortion. The outer labels
inherit the background up to a forcing error. Strict room in the box
ensures that these two estimates cover a neighborhood of every label. -/
theorem exact_upper (h : Closed single f S θ u) (ho : OddOdd f) (hL : 0 ≤ L)
    (hu : GlobalLip u S L) (hl : LocalLip u S R d) (hd : 0 ≤ d)
    (he : exp (L*S)*r < R) (_hr : 0 < r)
    (hm : 0 < M) (hf : slope f ≤ M) (hA : Rapid A) (hgrad : slope A ≤ M/2)
    (heq : ∀ x, r ≤ ‖x‖ → f x = A x) (ha : 0 ≤ a)
    (hh : a * S * exp (L*S) ≤ M/2) (hF : Forcing A u S a) :
    ∀ t ∈ Icc 0 S, slope (θ t) ≤ M * exp (d*t) := by
  intro t ht
  have h0 : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl, h.1.le⟩
  have hfr : Rapid f := h.2.1 ▸ h.rapid_at h0
  obtain ⟨Φ, hp, _, hbi⟩ := h.bilipschitz_flow hL hu
  let X := Φ t
  have hx (x : Point) : Characteristic u S (X x) ∧ X x t = x := hp t ht x
  have hval (x : Point) : θ t x = f (X x 0) := by
    simpa only [(hx x).2] using h.conserved (hx x).1 ht
  have hpair (x y : Point) (s : ℝ) (hs : s ∈ Icc 0 S) :
      ‖X x s - X y s‖ ≤ exp (L*S) * ‖x-y‖ := by
    have hst : |s-t| ≤ S := abs_le.mpr
      ⟨by linarith [ht.2, hs.1], (sub_le_self _ ht.1).trans hs.2⟩
    exact (hbi t ht s hs x y).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hL)) (norm_nonneg _))
  have hcont : Continuous (fun x => ‖X x 0‖) := by
    have hb : LipschitzWith (⟨exp (L*S), (exp_pos _).le⟩ : ℝ≥0) (fun x => X x 0) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, dist_eq_norm]
      exact hpair x y 0 h0
    exact hb.continuous.norm
  apply slope_le
  intro x
  apply (((h.rapid_at ht).1.differentiable (by simp)) x).hasFDerivAt.le_of_lip'
    (mul_nonneg hm.le (exp_pos _).le)
  by_cases hi : exp (L*S)*‖X x 0‖ < R
  · have hc : Continuous (fun y => exp (L*S)*‖X y 0‖) := continuous_const.mul hcont
    filter_upwards [(hc.tendsto x).eventually (Iio_mem_nhds hi)] with y hy
    have hsep := hl.separate ht (hx y).1 (hx x).1
      (inside h ho hL hu (hx y).1 hy) (inside h ho hL hu (hx x).1 hi)
    rw [(hx y).2, (hx x).2] at hsep
    rw [Real.norm_eq_abs, hval, hval, mul_assoc]
    exact (slope_bound hfr _ _).trans (mul_le_mul hf hsep (norm_nonneg _) hm.le)
  · have hrx : r < ‖X x 0‖ :=
      lt_of_mul_lt_mul_left (he.trans_le (not_lt.mp hi)) (exp_pos _).le
    filter_upwards [(hcont.tendsto x).eventually (Ioi_mem_nhds hrx)] with y hy
    have hpast := hF.pullback (L := L) ha hA ht (hx y).1 (hx x).1 (by
      rw [(hx y).2, (hx x).2]
      exact hpair y x)
    rw [(hx y).2, (hx x).2] at hpast
    rw [Real.norm_eq_abs, hval, hval, heq _ (le_of_lt hy), heq _ hrx.le]
    have hsmall : slope A + a*S*exp (L*S) ≤ M := by linarith
    exact hpast.trans (mul_le_mul_of_nonneg_right (hsmall.trans
      (le_mul_of_one_le_right hm.le (one_le_exp (mul_nonneg hd ht.1)))) (norm_nonneg _))

end LogEuler.Plane.Precision
