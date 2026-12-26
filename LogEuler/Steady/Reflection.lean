/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Steady.Heat
public import LogEuler.Symmetry

/-! Reflection and order for the exact stream function of the single logarithm. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Steady

private def coord (b : Bool) (x : Point) : ℝ := if b then x.1 else x.2

private theorem flip_integrable {F : Field} (hi : Integrable F) (b : Bool) :
    Integrable (F ∘ axisFlip b) :=
  ((axisFlip_volume b).integrable_comp hi.aestronglyMeasurable).mpr hi

/-- Fold a reflection-invariant domain once. Vanishing on the axis makes the
partition exact even there. -/
private theorem fold_pos (b : Bool) {F : Field} (hi : Integrable F)
    (hz : ∀ z, coord b z = 0 → F z = 0) {D : Set Point} (hd : MeasurableSet D)
    (hs : ∀ y, axisFlip b y ∈ D ↔ y ∈ D) :
    (∫ y in D, F y) = ∫ y in D ∩ {z | 0 < coord b z}, F y + F (axisFlip b y) := by
  classical
  let E := D ∩ {z | 0 < coord b z}
  have hc : Measurable (coord b) := by
    cases b
    · exact measurable_snd
    · exact measurable_fst
  have he : MeasurableSet E := hd.inter (measurableSet_lt measurable_const hc)
  have hh (y : Point) : coord b (axisFlip b y) = -coord b y := by cases b <;> rfl
  have hi' := flip_integrable hi b
  have hm : MeasurableEmbedding (axisFlip b) := (axisFlip b).toHomeomorph.measurableEmbedding
  have hid : D.indicator F = fun y =>
      E.indicator F y + E.indicator (F ∘ axisFlip b) (axisFlip b y) := by
    funext y
    simp only [indicator_apply, E, mem_inter_iff, mem_ofPred_eq, hs, hh, Function.comp_apply,
      axisFlip_twice, neg_pos]
    rcases lt_trichotomy (coord b y) 0 with h | h | h
    · simp [h, h.not_gt]
    · simp [h, hz y h]
    · simp [h, h.not_gt]
  have hj : Integrable (fun y => E.indicator (F ∘ axisFlip b) (axisFlip b y)) :=
    flip_integrable (hi'.indicator he) b
  rw [← integral_indicator hd, hid, integral_add (hi.indicator he) hj,
    (axisFlip_volume b).integral_comp hm (E.indicator (F ∘ axisFlip b)),
    integral_indicator he, integral_indicator he]
  exact (integral_add hi.integrableOn hi'.integrableOn).symm

private theorem odd_flip {g : Field} (ho : OddOdd g) (b : Bool) (z : Point) :
    g (axisFlip b z) = -g z := by
  cases b
  · exact (ho z.1 z.2).2
  · exact (ho z.1 z.2).1

private theorem green_flip (b : Bool) (h : ℝ) (x y : Point) :
    green h (x - axisFlip b y) =
      green h (x-y) * exp (-(coord b x * coord b y)/h) := by
  unfold green
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  cases b <;> simp [sq, coord, div_eq_mul_inv] <;> ring

/-- Four reflected heat kernels combine into two real exponential differences.
The identity and integrability hold for every observation point. -/
theorem warm_fold {g : Field} (hg : Bdd g) (ho : OddOdd g) {h : ℝ} (hh : 0 < h) (x : Point) :
    IntegrableOn (fun y => g y * green h (x-y) * (1 - exp (-(x.1*y.1)/h)) *
      (1 - exp (-(x.2*y.2)/h))) quadrant ∧
    warm h g x = ∫ y in quadrant, g y * green h (x-y) * (1 - exp (-(x.1*y.1)/h)) *
      (1 - exp (-(x.2*y.2)/h)) := by
  have hi := warm_integrable hg hh x
  let F := fun y => g y * green h (x-y)
  let A := fun y => F y + F (axisFlip true y)
  have hz (z : Point) (h0 : z.1*z.2 = 0) : F z = 0 := by simp [F, ho.vanish h0]
  have ha : Integrable A := hi.add (flip_integrable hi true)
  have h₁ := fold_pos true (F := F) hi (fun z e => hz z (mul_eq_zero.mpr (.inl e)))
    MeasurableSet.univ (by simp)
  rw [setIntegral_univ, univ_inter] at h₁
  have h₂ : (∫ y in {z | 0 < coord true z}, A y) =
      ∫ y in quadrant, A y + A (axisFlip false y) := by
    apply fold_pos false ha
    · intro z e
      change z.2 = 0 at e
      exact (show F z + F (axisFlip true z) = 0 by
        rw [hz z (by simp [e]), hz (axisFlip true z) (by simp [e]), add_zero])
    · exact measurableSet_lt measurable_const measurable_fst
    · intro y
      rfl
  have hflip (b : Bool) (y : Point) :
      F (axisFlip b y) = -(F y * exp (-(coord b x * coord b y)/h)) := by
    unfold F
    rw [odd_flip ho, green_flip]
    ring
  have heq : (fun y => A y + A (axisFlip false y)) = fun y =>
      g y * green h (x-y) * (1 - exp (-(x.1*y.1)/h)) * (1 - exp (-(x.2*y.2)/h)) := by
    funext y
    dsimp only [A]
    rw [hflip true y, hflip true (axisFlip false y), hflip false y]
    simp only [coord, axisFlip_second, F, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [← heq]
  exact ⟨(ha.add (flip_integrable ha false)).integrableOn, h₁.trans h₂⟩

private theorem warm_odd {g : Field} (ho : OddOdd g) (h : ℝ) (b : Bool) (x : Point) :
    warm h g (axisFlip b x) = -warm h g x := by
  have hm : MeasurableEmbedding (axisFlip b) := (axisFlip b).toHomeomorph.measurableEmbedding
  have hg (y : Point) : green h (axisFlip b y) = green h y := by
    cases b <;> simp [green, sq]
  unfold warm
  rw [← (axisFlip_volume b).integral_comp hm (fun y => g y * green h (axisFlip b x - y)),
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  rw [← map_sub, hg, odd_flip ho, neg_mul]

/-- The heat mixture preserves both odd reflections. -/
theorem stream_odd {g : Field} (hg : Bdd g) (ho : OddOdd g) : OddOdd (stream g) := by
  have he (x : Point) (b : Bool) : stream g (axisFlip b x) = -stream g x := by
    unfold stream
    apply eq_neg_of_add_eq_zero_left
    rw [← integral_add (stream_integrable hg (axisFlip b x)) (stream_integrable hg x)]
    simp only [warm_odd ho, mul_neg, neg_add_cancel, integral_zero]
  exact fun x y => ⟨he (x,y) true, he (x,y) false⟩

/-- On the positive quadrant, every factor multiplying the datum in the folded
formula is nonnegative. This order is preserved by the positive heat mixture. -/
theorem stream_mono {f g : Field} (hf : Bdd f) (hg : Bdd g) (ho : OddOdd f) (hp : OddOdd g)
    (h : ∀ z ∈ quadrant, f z ≤ g z) : ∀ z ∈ quadrant, stream f z ≤ stream g z := by
  intro x hx
  refine setIntegral_mono_on (stream_integrable hf x) (stream_integrable hg x)
    measurableSet_mixDomain (fun p hp' => mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  have ht : 0 < p.1 * p.2 := mul_pos hp'.1.1 hp'.2
  obtain ⟨hi,he⟩ := warm_fold hf ho ht x
  obtain ⟨hi',he'⟩ := warm_fold hg hp ht x
  rw [he, he']
  refine setIntegral_mono_on hi hi' (measurableSet_Ioi.prod measurableSet_Ioi) ?_
  intro y hy
  have hG : 0 ≤ green (p.1 * p.2) (x-y) := by unfold green; positivity
  have hr (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      0 ≤ 1 - exp (-(a*b)/(p.1*p.2)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos ha hb).le) ht.le))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h y hy) hG) (hr _ _ hx.1 hy.1)) (hr _ _ hx.2 hy.2)

end LogEuler.Plane.Steady
